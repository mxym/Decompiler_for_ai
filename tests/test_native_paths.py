"""Compare observable control flow in both views with generated PE functions.

Each block has a unique store and at most one test. The two outcomes of
each test are checked independently. This catches misplaced else arms and
wrong loop updates without running the sample or comparing to a text snapshot.
"""
from pathlib import Path
import ast
import json
import random
import re
import struct
import subprocess
import sys
import tempfile

from test_native_query import program


def generate(seed):
    rng = random.Random(seed)
    n = rng.randrange(6, 38)
    result = []
    for i in range(n-1):
        dest = rng.randrange(n)
        if i == dest:
            dest = n-1
        kind = rng.randrange(10)
        if kind < 5:
            result.append((bool(kind & 1), dest))
        elif kind == 5:
            result.append(dest)
        elif kind == 6:
            result.append("ret")
        else:
            result.append("next")
    if not any(isinstance(x, tuple) for x in result):
        result[0] = (True, n-1)
    return result + ["ret"]


def encode(graph, omitted):
    data = bytearray()
    address, fixups = [], []
    for i, edge in enumerate(graph):
        address.append(len(data))
        if i not in omitted:
            data += b"\xc7\x01" + struct.pack("<I", 101+i)
        if edge == "ret":
            data.append(0xc3)
        elif edge != "next":
            if isinstance(edge, tuple):
                equal, edge = edge
                data += b"\x41\x81\xf8" + struct.pack("<I", 301+i)
                data += bytes((15, 132 if equal else 133))
            else:
                data.append(0xe9)
            fixups.append((len(data), edge))
            data += bytes(4)
    for pos, dest in fixups:
        struct.pack_into("<i", data, pos, address[dest]-pos-4)
    return data


# Positive event i is the store at block i. Negative event ~i is its
# comparison. Each pair lists the successors for equal and unequal inputs.
def expected(graph, omitted):
    work, reachable = [0], {}
    while work:
        i = work.pop()
        if i in reachable:
            continue
        edge = graph[i if i >= 0 else ~i]
        if i < 0:
            equal, dest = edge
            pair = (dest, ~i+1) if equal else (~i+1, dest)
        elif isinstance(edge, tuple):
            pair = (~i, ~i)
        else:
            dest = None if edge == "ret" else i+1 if edge == "next" else edge
            pair = (dest, dest)
        pair = tuple(~x if x in omitted else x for x in pair)
        reachable[i] = pair
        work.extend(x for x in pair if x is not None)
    return reachable


def reconstruct(text):
    # Parse the small subset used by the generator. Unknown syntax must
    # fail the check instead of silently removing the corresponding path.
    rows, scopes, labels, targets, sites = [], [], {}, {}, {}

    def emit(kind, arg=None):
        rows.append((kind, arg))
        return len(rows)-1

    def predicate(expr):
        atoms = []

        def atom(match):
            atoms.append((~(int(match[2])-301), match[1] == "=="))
            return str(len(atoms))

        # Use the language parser for precedence, never evaluate the text.
        source = re.sub(r"(?:u32\((?:r8d|arg3)\)|r8d|arg3) (==|!=) (\d+)", atom, expr)
        tree = ast.parse(source.replace("&&", "and").replace("||", "or"), mode="eval").body
        key = atoms[0][0]
        assert key not in sites
        sites[key] = len(rows)
        return key, tree, atoms

    def parse(line):
        line = line.strip().removesuffix(";")
        if label := re.fullmatch(r"(L[0-9a-f]+): *(.*)", line):
            assert label[1] not in labels
            labels[label[1]] = len(rows)
            if label[2]:
                parse(label[2])
        elif line == "ret" or line == "ret()":
            emit("ret")
        elif line.startswith("goto "):
            emit("goto", line[5:])
        elif line in ("continue", "break"):
            kind, start, exits = next(x for x in reversed(scopes) if x[0] in ("while", "do"))
            assert kind == "while"
            if line == "continue":
                emit("next", start)
            else:
                exits.append(emit("skip"))
        elif line == "do {":
            scopes.append(("do", len(rows), []))
        elif line.startswith("} while ("):
            kind, start, _ = scopes.pop()
            assert kind == "do"
            targets[emit("repeat", predicate(line[9:-1]))] = start
        elif line.startswith("while ("):
            start = emit("pass") if line == "while (true) {" else emit("if", predicate(line[7:-3]))
            scopes.append(("while", start, []))
        elif line == "}":
            kind, start, exits = scopes.pop()
            assert kind in ("if", "else", "while")
            if kind == "while":
                emit("next", start)
                for end in exits:
                    targets[end] = len(rows)
            targets[start] = len(rows)
            while scopes and scopes[-1][0] == "chain":
                targets[scopes.pop()[1]] = len(rows)
        elif line.startswith("} else if ("):
            kind, start, _ = scopes.pop()
            assert kind == "if"
            scopes.append(("chain", emit("skip"), []))
            targets[start] = len(rows)
            parse(line[7:])
        elif line == "} else {":
            kind, start, _ = scopes.pop()
            assert kind == "if"
            scopes.append(("else", emit("skip"), []))
            targets[start] = len(rows)
        elif match := re.fullmatch(r"if \((.+)\) (.*)", line):
            start = emit("if", predicate(match[1]))
            if match[2] == "{":
                scopes.append(("if", start, []))
            else:
                parse(match[2])
                targets[start] = len(rows)
        else:
            store = re.fullmatch(r"mem32\[(?:rcx|arg1)\] *= *(\d+)", line)
            assert store, line
            key = int(store[1])-101
            assert key not in sites
            sites[key] = emit("store", key)

    def follow(pc):
        for _ in range(len(rows)+1):
            kind, arg = rows[pc]
            if kind == "ret":
                return None
            if kind == "store":
                return arg
            if kind in ("if", "repeat"):
                return arg[0]
            if kind == "goto":
                pc = labels[arg]
            elif kind == "skip":
                pc = targets[pc]
            elif kind == "next":
                pc = arg
            else:
                pc += 1
        raise AssertionError("loop without a store or comparison")

    for line in text.splitlines():
        parse(line)
    assert not scopes and follow(0) == 0
    edges = {}

    def connect(node, atoms, yes, no):
        if isinstance(node, ast.Constant):
            key, equal = atoms[node.value-1]
            assert key not in edges
            edges[key] = (yes, no) if equal else (no, yes)
            return key
        assert isinstance(node, ast.BoolOp)
        for child in reversed(node.values):
            entry = connect(child, atoms, yes, no)
            if isinstance(node.op, ast.And):
                yes = entry
            else:
                no = entry
        return entry

    for key, pc in sites.items():
        kind, value = rows[pc]
        if kind == "store":
            edges[key] = (follow(pc+1),)*2
        else:
            # A true if enters its body. A true latch goes back to the head.
            yes, no = follow(pc+1), follow(targets[pc])
            if kind == "repeat":
                yes, no = no, yes
            assert connect(value[1], value[2], yes, no) == key
    return edges


def check(exe, path):
    graphs = [generate(seed) for seed in range(1024)]
    # Multiple entries, a shared exit and a chain of three comparisons.
    graphs.append([(False, 6), (False, 3), "next", (False, 6), (True, 9), (False, 9),
                   (False, 1), "next", (True, 2), "ret"])
    omit = [set() if seed < 512 else {i for i, edge in enumerate(graph)
            if i and isinstance(edge, tuple) and (31*i+edge[1]) % 7 < 4}
            for seed, graph in enumerate(graphs)]
    image, addresses = program([encode(g, o) for g, o in zip(graphs, omit)])
    path.write_bytes(image)
    commands = [f"{mode} rva:{addr:x} 4096" for addr in addresses for mode in ("explain", "decompile")]
    output = subprocess.check_output([exe, path, "--session", "--gpu=off"],
                                     input=("\n".join(commands)+"\n").encode(), timeout=60)
    replies = output.splitlines()
    assert len(replies) == len(commands)
    for i, line in enumerate(replies):
        seed = i//2
        answer = json.loads(line)
        assert not answer.get("error") and not answer.get("limited"), answer
        text = "\n".join(x["text"] for x in answer["lines"])
        try:
            assert reconstruct(text) == expected(graphs[seed], omit[seed])
        except Exception as error:
            raise AssertionError((seed, commands[i], graphs[seed], text)) from error


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder)/"branches.dll")
