"""Check partial register writes against independent arithmetic on concrete inputs."""

import ast
import json
import operator
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

from test_native_query import program

MASK = (1 << 64) - 1

# In particular, a 32-bit write clears the upper half of the parent,
# a 16-bit write keeps it, and AH never contributes to AL.
CASES = [
    ("4889c8 88d4 c3", lambda a, b, c: a&~0xff00|(b&255)<<8),
    ("53 4889cb 88d7 4889d8 5b c3", lambda a, b, c: a&~0xff00|(b&255)<<8),
    ("4889c8 88d5 4801c8 c3", lambda a, b, c: (a+(a&~0xff00|(b&255)<<8))&(MASK)),
    ("4889d0 88ce 4831d0 c3", lambda a, b, c: b^(b&~0xff00|(a&255)<<8)),
    ("4889c8 88d0 664489c0 c3", lambda a, b, c: a&~65535|(c&65535)),
    ("4889c8 88d4 664489c0 c3", lambda a, b, c: a&~65535|(c&65535)),
    ("88d4 0fb6c4 c3", lambda a, b, c: b&255),
    ("88d4 88c8 0fb7c0 c3", lambda a, b, c: (a&255)|(b&255)<<8),
    ("88c8 88d4 0fb7c0 c3", lambda a, b, c: (a&255)|(b&255)<<8),
    ("b001 b402 0fb7c0 c3", lambda a, b, c: 513),
    ("89c8 88d4 c3", lambda a, b, c: a&0xffff00ff|(b&255)<<8),
    ("31c0 85c9 0f94c4 c3", lambda a, b, c: int((a&0xffffffff)==0)<<8),
    ("4889c8 88d4 0fb6c0 c3", lambda a, b, c: a&255),
    ("4889c8 88d4 0fb6c4 c3", lambda a, b, c: b&255),
    ("4889c8 88cc 4889c8 c3", lambda a, b, c: a),
    ("4889c8 88d4 88e0 c3", lambda a, b, c: a&~65535|(b&255)*257),
    ("b8feffffff 80c402 c3", lambda a, b, c: 0xffff01fe),
    ("4889c8 88d4 6689c0 c3", lambda a, b, c: a&~0xff00|(b&255)<<8),
]


def calculate(node, values):
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.Name):
        return values[node.id]
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
        assert node.func.id in ("u8", "u16", "u32", "u64") and len(node.args) == 1 and not node.keywords
        return calculate(node.args[0], values) & ((1 << int(node.func.id[1:])) - 1)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.Invert):
        return ~calculate(node.operand, values)
    if isinstance(node, ast.Compare) and len(node.ops) == 1 and isinstance(node.ops[0], ast.Eq):
        return int(calculate(node.left, values) == calculate(node.comparators[0], values))
    if isinstance(node, ast.BinOp):
        ops = {ast.Add: operator.add, ast.BitXor: operator.xor, ast.BitAnd: operator.and_,
               ast.BitOr: operator.or_, ast.RShift: operator.rshift, ast.LShift: operator.lshift}
        return ops[type(node.op)](calculate(node.left, values), calculate(node.right, values))
    raise AssertionError(ast.dump(node))


def check(exe, root):
    path = root / "word.dll"
    partial = ["88d4 c3", "88d4 0fb7c0 c3", "88c8 0fb7c0 c3",
               "53 4889c8 88d7 4889d8 5b c3", "39d1 19c0 20d4 c3"]
    reads = ["4889c8 8a02 664489c0 c3", "4889c8 8a22 664489c0 c3"]
    data, pcs = program([b"\xc3"] + [bytes.fromhex(c) for c in [k for k, _ in CASES] + partial + reads])
    path.write_bytes(data)
    queries = "".join(f"{q} 0x{pc:x}\n" for pc in pcs[1:] for q in ("explain detail=full", "explain")).encode()

    def run(*extra):
        raw = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off", *extra],
            input=queries, timeout=30, env=dict(os.environ, DFA_CACHE=str(root/"cache")))
        return [json.loads(x) for x in raw.splitlines()]

    def body(item):
        return "\n".join(r["text"] for r in item["lines"])

    plain, mapped = run(), run("--source-map")
    assert len(plain) == 2 * (len(pcs) - 1)
    assert list(map(body, plain)) == list(map(body, mapped))
    rng = random.Random(1729)
    probes = [0, MASK, 1, 0xff, 0x100, 0xffff, 1 << 32, 0x100010080007f00ff & MASK]
    inputs = [(x, y, (x - y) & MASK) for x in probes for y in probes]
    inputs += [tuple(rng.getrandbits(64) for j in range(3)) for i in range(64)]
    for i, (code, expect) in enumerate(CASES):
        full, brief = map(body, mapped[2*i:2*i+2])
        expr, = re.findall(r"\breturn ([^;\n]+);", full)
        if i < 6:
            assert brief == "return " + expr, (code, full, brief)
        if i in (4, 5):
            pc = pcs[i+1]
            # The instruction at +3 has a pure destination overwritten by AX.
            assert mapped[2*i+1]["lines"][0]["src"] == [[pc, pc+5, pc+9]], mapped[2*i+1]
        tree = ast.parse(expr, mode="eval").body
        for a, b, c in inputs:
            actual = calculate(tree, dict(arg1=a, arg2=b, arg3=c))
            assert actual == expect(a, b, c), (code, expr, a, b, c, actual)
    for i in range(len(CASES), len(CASES)+len(partial)):
        assert "fn_" not in body(mapped[2*i]), mapped[2*i]
    for i in range(len(CASES)+len(partial), len(pcs)-1):
        full = mapped[2*i]
        assert body(full).count("mem8[arg2]") == 1, full
        assert any(pcs[i+1]+3 in s for r in full["lines"] for s in r["src"]), full


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
