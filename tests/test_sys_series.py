"""Evaluate the compact formulas on independent inputs, including wrapped values."""

import ast
from functools import lru_cache
import json
import operator
import os
from pathlib import Path
import random
import re
import struct
import subprocess
import sys
import tempfile

from test_native_query import program

MASK = (1 << 64) - 1
OPERATIONS = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
              ast.BitAnd: operator.and_, ast.BitOr: operator.or_, ast.BitXor: operator.xor,
              ast.LShift: operator.lshift, ast.RShift: operator.rshift, ast.Mod: operator.mod}
REDUCTIONS = {"^": ("xor", operator.xor), "+": ("sum", operator.add), "|": ("or", operator.or_),
              "&": ("and", operator.and_), "*": ("product", operator.mul)}


@lru_cache(maxsize=512)
def parse(text):
    return ast.parse(text, mode="eval").body


def evaluate(text, **kwargs):
    env = dict(v={}, m={}, **kwargs)

    def expr(n):
        if isinstance(n, ast.Name):
            return env[n.id]
        if isinstance(n, ast.Constant) and type(n.value) is int:
            return n.value
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, ast.USub):
            return -expr(n.operand) & MASK
        if isinstance(n, ast.BinOp):
            return OPERATIONS[type(n.op)](expr(n.left), expr(n.right)) & MASK
        if isinstance(n, ast.Subscript):
            return expr(n.value)[expr(n.slice)]
        raise AssertionError(ast.dump(n))

    def assign(row):
        target, rhs = row.split("=", 1)
        op = ""
        if target[-1] in REDUCTIONS:
            target, op = target[:-1], target[-1]
        aggregate = re.fullmatch(r"(\w+)\{ (.+) for i=(\d+)\.\.(\d+) \}", rhs)
        if aggregate:
            label, formula, lo, hi = aggregate.groups()
            key, = [k for k, tup in REDUCTIONS.items() if tup[0] == label]
            fn = REDUCTIONS[key][1]
            value = None
            for i in range(int(lo), int(hi)+1):
                env["i"] = i
                part = expr(parse(formula))
                value = part if value is None else fn(value, part) & MASK
        else:
            value = expr(parse(rhs))
        if op:
            value = REDUCTIONS[op][1](env[target], value) & MASK
        dest = parse(target)
        if isinstance(dest, ast.Subscript):
            place, offset = expr(dest.value), expr(dest.slice)
            assert offset not in place, row
            place[offset] = value
        elif isinstance(dest, ast.Name):
            env[dest.id] = value
        else:
            raise AssertionError(row)

    for row in text.splitlines():
        if row.startswith("stack probe "):
            continue
        if row.startswith("return "):
            return expr(parse(row[7:]))
        loop = re.fullmatch(r"for i=(\d+)\.\.(\d+) \{ (.+) \}", row)
        if not loop:
            for statement in row.split("; "):
                assign(statement)
            continue
        lo, hi, statements = loop.groups()
        for i in range(int(lo), int(hi)+1):
            env["i"] = i
            for instruction in statements.split("; "):
                assign(instruction)
    raise AssertionError(text)

def serial(n, variant=""):
    s = bytearray.fromhex("48 89 c8")  # mov rax, rcx
    for i in range(n):
        if i == n//2:
            if variant == "memory":
                s += bytes.fromhex("48 89 02")
            if variant == "alias":
                s += bytes.fromhex("48 89 04 24")
            if variant == "unknown":
                s += bytes.fromhex("48 8b 44 24 20")
            if variant == "call":
                s += bytes.fromhex("ff d2")
            if variant == "flags":
                s += bytes.fromhex("48 11 d0")
            if variant == "narrow":
                s += bytes.fromhex("66 01 d0")
            if variant == "branch":
                s += bytes.fromhex("85 d2 74 06")
        if variant == "branch" and i == n//2:
            s += bytes.fromhex("48 01 d0 48 31 d0")
        else:
            k = i * 9 + 3 + (int(variant == "perturb" and i == n//2) << 12)
            s += bytes.fromhex("48 05") + struct.pack("<I", k)
            s += bytes.fromhex("48 31 d0")
    return bytes(s) + b"\xc3"


def lane(n, bits):
    return bytes.fromhex("4889c8") + b"".join(
        bytes.fromhex("4801d0") + bytes((0x80, 0xf4 if bits == 8 else 0xf0, (i+19) % 31))
        for i in range(n)) + b"\xc3"


def rotary(n):
    # Independent of the serial and bitwise formats. A cyclic chain has
    # several live values flowing through each unrolled group.
    return bytes.fromhex("4889c8 4989d2") + bytes.fromhex("4c01d0 4c31c0 4d29ca 4901c0 4d31d1") * n + b"\xc3"


def spilled(n, func):
    # Compute shared values, then read them back in a separate reduction.
    size = 8 * (n+1)
    ins = bytearray.fromhex("48 81 ec") + struct.pack("<I", size)
    ins += bytes.fromhex("4889c8")
    for i in range(n):
        ins += bytes.fromhex("48 05") + struct.pack("<I", 13*i+2)
        ins += bytes.fromhex("4831d0 48898424") + struct.pack("<I", 8*i)
    ins += bytes.fromhex("4c89c0")
    for i in range(n):
        ins += bytes.fromhex("488b9424") + struct.pack("<I", 8*i)
        ins += bytes.fromhex("48c1ea") + bytes((i%9+1,))
        ins += bytes.fromhex("48039424") + struct.pack("<I", 8*((i+5)%n))
        ins += bytes.fromhex(func)
    ins += bytes.fromhex("4881c4") + struct.pack("<I", size) + b"\xc3"
    return bytes(ins)


def loaded(n):
    return bytes.fromhex("4889c8") + b"".join(
        bytes.fromhex("4d8b90") + struct.pack("<I", i*8) +
        bytes.fromhex("4c01d0 4831d0") for i in range(n)) + b"\xc3"


def expected(kind, n, a, b, c, d, elements):
    x = a
    if kind == "rotate":
        for _ in range(n):
            x = ((x+b) & MASK) ^ c
            b, c = (b-d) & MASK, (c+x) & MASK
            d ^= b
        return x
    if kind in ("sum", "xor"):
        vals = []
        for i in range(n):
            x = ((x + 13*i+2) & MASK) ^ b
            vals.append(x)
        r = c
        for i, val in enumerate(vals):
            y = ((val >> (i%9+1)) + vals[(i+5)%n]) & MASK
            r = r ^ y if kind == "xor" else (r+y) & MASK
        return r
    for i in range(n):
        if kind in ("high", "low"):
            x = ((x+b) & MASK) ^ (((i+19)%31) << (8 if kind == "high" else 0))
        else:
            k = elements[i] if kind == "loads" else 9*i+3 + (int(kind == "perturb" and i == n//2) << 12)
            x = ((x+k) & MASK) ^ b
    return x


def check(exe, root):
    path = root / "series.dll"
    ok = [("step", 79, serial(79)), ("step", 2119, serial(2119)),
          ("perturb", 113, serial(113, "perturb")),
          ("high", 127, lane(127, 8)), ("low", 127, lane(127, 0)),
          ("rotate", 109, rotary(109)), ("loads", 77, loaded(77)),
          ("xor", 621, spilled(621, "4831d0")), ("sum", 81, spilled(81, "4801d0"))]
    no = [serial(79, k) for k in ("memory", "alias", "unknown", "flags", "call", "narrow", "branch")]
    data, pc = program([b"\xc3"] + [s for _, _, s in ok] + no)
    path.write_bytes(data)
    pc = pc[1:]

    def run(cmd, *flags):
        r = subprocess.check_output([exe, path, "--json=v1", "--session=full", "--gpu=off", *flags],
            input=("\n".join(cmd)+"\n").encode(), env=dict(os.environ, DFA_CACHE=str(root/"cache")), timeout=30)
        result = list(map(json.loads, r.splitlines()))
        assert len(result) == len(cmd)
        return result

    def body(item):
        return "\n".join(v["text"] for v in item["lines"])

    full = [f"explain {a:#x} 256" for a in pc]
    mapped = run(full, "--source-map")
    reversed_plain = run(full[::-1])[::-1]
    rng = random.Random(20261229)
    for i, (kind, n, code) in enumerate(ok):
        out, addr = mapped[i], pc[i]
        text = body(out)
        assert text == body(reversed_plain[i])
        assert not out["limited"] and "u64 wrap" in out["scope"] and "for i=" in text, (kind, text[:500])
        evidence = {x for item in out["lines"] for group in item["src"] for x in group}
        assert {addr, addr+len(code)-1} <= evidence, (kind, evidence)
        assert all(addr <= x < addr+len(code) for x in evidence)
        for j in range(9):
            def value():
                return [0, MASK, 1 << 63][j] if j < 3 else rng.getrandbits(64)
            a, b, c, d = (value() for _ in range(4))
            items = [value() for _ in range(n)] if kind == "loads" else []
            mem = {(c+8*i) & MASK: v for i,v in enumerate(items)}
            actual = evaluate(text, rcx=a, rdx=b, r8=c, r9=d, mem64=mem)
            assert actual == expected(kind, n, a, b, c, d, items), (kind, text, j, actual)
        raw, page, again, rest, asm = run([f"explain detail=full {addr:#x} 1", f"explain {addr:#x} 1",
            full[i], f"explain {addr:#x} 255 1", f"asm func:{addr:#x} 1"], "--source-map")
        assert raw["limited"] and "u64 wrap" not in raw["scope"] and asm["limited"]
        assert again == out and page["limited"] and page["next_skip"] == 1
        assert body(page)+"\n"+body(rest) == text
    for item in mapped[len(ok):]:
        assert "u64 wrap" not in item.get("scope", ""), item


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(sys.argv[1], Path(tmp))
