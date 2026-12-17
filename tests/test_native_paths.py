"""Compare observable control flow in both views with generated PE functions.

Each block has a unique store and at most one test. The two outcomes of
each test are checked independently. This catches misplaced else arms and
wrong loop updates without running the sample or comparing to a text snapshot.
"""
import ast
import json
import random
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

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


def encode(graph, omitted, indirect=False, align=()):
    data = bytearray()
    address, fixups = [], []
    for i, edge in enumerate(graph):
        if i in align:
            data += b"\x90" * (-len(data)%16)
        address.append(len(data))
        if i not in omitted:
            data += b"\xc7\x01" + struct.pack("<I", 101+i)
        if edge == "ret":
            data.append(0xc3)
        elif edge != "next":
            if isinstance(edge, tuple):
                equal, edge = edge
                # Distinct memory observations must retain both physical edges.
                cmp = b"\x41\x81\x38" if indirect else b"\x41\x81\xf8"
                data += cmp + struct.pack("<I", 301+i)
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


def reconstruct(text, tags=None):
    # Parse the small subset used by the generator. Unknown syntax must
    # fail the check instead of silently removing the corresponding path.
    rows, scopes, labels, targets, sites = [], [], {}, {}, {}

    def emit(kind, arg=None):
        rows.append((kind, arg))
        return len(rows)-1

    def predicate(expr):
        atoms = []

        def atom(match):
            tag = int(match[2])-301
            key = ~tag
            if tags is not None:
                key = ~len(tags)
                tags[key] = tag
            atoms.append((key, match[1] == "=="))
            return str(len(atoms))

        def membership(match):
            values = []
            for piece in match[2].split(","):
                bounds = [int(v) for v in piece.split("..")]
                assert len(bounds)<=2 and 0<=bounds[-1]-bounds[0]<=128
                values.extend(range(bounds[0], bounds[-1]+1))
            op, join = ("!=", " && ") if match[1] else ("==", " || ")
            return "("+join.join(f"r8d {op} {v}" for v in values)+")"

        # Use the language parser for precedence, never evaluate the text.
        expr = re.sub(r"r8d (not )?in \{([0-9.,]+)\}", membership, expr)
        source = re.sub(r"(?:u32\((?:r8d|arg3)\)|r8d|arg3|mem32\[(?:r8|arg3)\]) (==|!=) (\d+)", atom, expr)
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
            if line == "continue":
                assert kind == "while"
                emit("next", start)
            else:
                exits.append(emit("skip"))
        elif line == "do {":
            scopes.append(("do", len(rows), []))
        elif line.startswith("} while ("):
            kind, start, exits = scopes.pop()
            assert kind == "do"
            targets[emit("repeat", predicate(line[9:-1]))] = start
            for end in exits:
                targets[end] = len(rows)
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
        elif match := re.fullmatch(r"(mem32\[(?:rcx|arg1)\])=\((.+) \? (\d+) : (\d+)\)", line):
            # Keep the selected store as a distinct observable event.
            start = emit("if", predicate(match[2]))
            parse(match[1]+"="+match[3])
            join = emit("skip")
            targets[start] = len(rows)
            parse(match[1]+"="+match[4])
            targets[join] = len(rows)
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


def same_register_paths(actual, wanted):
    # A register is unchanged between stores. For this generator every
    # possible input is either a comparison constant or an unlisted value.
    # Check all such classes after every store, including infinite test loops.
    if actual == wanted:
        return True
    stores = {key for key in wanted if key>=0}
    if stores!={key for key in actual if key>=0} or not actual.keys()<=wanted.keys():
        return False

    def advance(edges, site, value):
        a, b = edges[site]
        assert a==b
        seen = set()
        while a is not None and a<0:
            if a in seen:
                return "loop"
            seen.add(a)
            a = edges[a][a!=value]
        return a

    values = {key for key in wanted if key<0} | {None}
    return all(advance(actual, k, x)==advance(wanted, k, x) for k in stores for x in values)


def duplicate_graph(seed):
    # Each gate follows a unique store. Compilers may copy the same
    # comparison onto several incoming paths, sometimes reversing the Jcc.
    rng = random.Random(seed)
    n = rng.randrange(7, 24)
    graphs = [(0, 1, 2), (1, 3, 4), (1, 3, 4)]
    for i in range(3, n-1):
        if rng.randrange(4):
            yes, no = rng.sample(range(n), 2)
            graphs.append((i, yes, no))
        else:
            tag, yes, no = rng.choice(graphs)
            graphs.append((tag if rng.randrange(3) else i, yes, no))
    return graphs + [None]


def encode_duplicates(graph, seed):
    data, address, jumps = bytearray(), [], []
    for i, edge in enumerate(graph):
        address.append(len(data))
        data += b"\xc7\x01" + struct.pack("<I", 101+i)
        if edge is None:
            data.append(0xc3)
            continue
        tag, yes, no = edge
        invert = (i + seed) % 3 == 1
        data += b"\x41\x81\xf8" + struct.pack("<I", 301+tag)
        data += b"\x0f\x85" if invert else b"\x0f\x84"
        jumps.append((len(data), no if invert else yes))
        data += bytes(4) + b"\xe9"
        jumps.append((len(data), yes if invert else no))
        data += bytes(4)
    for pos, dest in jumps:
        struct.pack_into("<i", data, pos, address[dest]-pos-4)
    return data


def check_duplicates(graph, text):
    tags = {}
    edges = reconstruct(text, tags)
    pending, visited = [0], set()
    while pending:
        site = pending.pop()
        if site in visited:
            continue
        visited.add(site)
        a, b = edges[site]
        assert a == b
        if graph[site] is None:
            assert a is None
        else:
            tag, yes, no = graph[site]
            assert tags[a] == tag and edges[a] == (yes, no)
            pending.extend((yes, no))
    assert visited == {k for k in edges if k >= 0}
    return len(tags)


def check(exe, path):
    graphs = [generate(seed) for seed in range(1024)]
    # Multiple entries, a shared exit and a chain of three comparisons.
    graphs.append([(False, 6), (False, 3), "next", (False, 6), (True, 9), (False, 9),
                   (False, 1), "next", (True, 2), "ret"])
    omit = [set() if seed < 512 else {i for i, edge in enumerate(graph)
            if i and isinstance(edge, tuple) and (31*i+edge[1]) % 7 < 4}
            for seed, graph in enumerate(graphs)]
    # Test 4 has a second entry through the store in block 1.
    graphs.append([(True, 4), (False, 4), "next", "ret", (False, 1), "next", "ret"])
    omit.append({4})
    # The latch follows a private test at +0x27. Its edge to the shared
    # return at +0x20 must not transfer the private label to that return.
    loop = len(graphs)
    graphs.append([(True, 2), (True, 3), "ret", (True, 2), (False, 0), "ret"])
    omit.append({1, 3, 4})
    choice = len(graphs)
    graphs.append([(True, 2), 3, "next", "ret"])
    omit.append(set())
    # An exit in the middle can skip the latch. A continue can also
    # bypass it, so only the first variant admits a post-test.
    post = len(graphs)
    for middle in ("next", (True, 0)):
        graphs.append(["next", (True, 4), middle, (False, 0),
                       (True, 7), (True, 8), (False, 4), "next", "ret"])
        omit.append(set())
    # Private tests can be reached in either address order. In the last
    # case the two inner tests must combine before the first can join them.
    first_chain = len(graphs)
    for graph, hidden in [
        ([(True, 4), (True, 5), "next", "ret", (True, 1), "ret"], {1, 4}),
        ([(True, 2), (False, 5), (True, 4), (False, 5), "next", "ret"], {1, 2, 3}),
        ([(True, 3), "next", "ret", (True, 5), (False, 1), "next", "ret"], {3, 4}),
    ]:
        graphs.append(graph)
        omit.append(hidden)
    copies = [duplicate_graph(seed) for seed in range(128)]
    programs = [encode(g, o) for g, o in zip(graphs, omit)]
    # Keep the original strict edge-by-edge check for every topology.
    # Using memory instead of a constant register prevents set folding.
    repeated = len(programs)
    programs.extend(encode(g, o, True) for g, o in zip(graphs, omit))
    duplicates = len(programs)
    programs.extend(encode_duplicates(g, seed) for seed, g in enumerate(copies))
    image, addresses = program(programs)
    path.write_bytes(image)
    commands = [f"{mode} rva:{addr:x} 4096" for addr in addresses for mode in ("explain", "decompile")]
    output = subprocess.check_output([exe, path, "--session", "--gpu=off"],
                                     input=("\n".join(commands)+"\n").encode(), timeout=60)
    replies = output.splitlines()
    assert len(replies) == len(commands)
    folded = plain = 0
    for i, line in enumerate(replies):
        seed = i//2
        answer = json.loads(line)
        assert not answer.get("error") and not answer.get("limited"), answer
        text = "\n".join(x["text"] for x in answer["lines"])
        if seed >= duplicates:
            graph = copies[seed-duplicates]
            try:
                count = check_duplicates(graph, text)
            except Exception as error:
                raise AssertionError((seed, commands[i], graph, text)) from error
            if i % 2:
                plain += count
            else:
                folded += count
            continue
        indirect = seed>=repeated
        seed %= repeated
        try:
            seen = reconstruct(text)
            want = expected(graphs[seed], omit[seed])
            if indirect or i % 2 or not omit[seed]:
                assert seen==want
            else:
                assert same_register_paths(seen, want)
            if seed == loop and i % 2 == 0:
                assert f"L{addresses[seed]+0x27:x}" not in text
            if seed == choice:
                assert (" ? " in text) == (i % 2 == 0)
            if seed in (post, post+1) and i % 2 == 0:
                assert text.startswith("do {") == (seed == post), text
            if seed >= first_chain and i % 2 == 0 and indirect:
                terms = {str(301+j) for j in omit[seed] | {0}}
                assert any(terms <= set(re.findall(r"\b\d+\b", row)) for row in text.splitlines())
        except Exception as error:
            raise AssertionError((seed, commands[i], graphs[seed], text)) from error
    assert 0 < folded < plain, (folded, plain)


def check_exit_tests(exe, path):
    # The two copies of test 302 lead to a tail call. The two copies
    # of 304 have different predecessors and feed an inner cycle. The
    # best plan can share the latter independently of the former.
    graph = [(0, 1, 2), (1, 7, 5), (1, 7, 5), (3, 2, 6), (3, 2, 6),
             (5, 3, 4), (6, 2, 4), None]
    bodies = []
    for seed in (1, 2):
        data = encode_duplicates(graph, seed)
        data[-1:] = b"\xe9" + struct.pack("<i", (-len(data)-4) % 16)
        bodies.extend((data, bytes.fromhex("03 c1 c3")))
    image, addresses = program(bodies)
    path.write_bytes(image)
    commands = [f"explain {ip:x} 128" for ip in addresses[::2]]
    raw = subprocess.check_output([exe, path, "--session", "--gpu=off"],
                                  input=("\n".join(commands)+"\n").encode(), timeout=30)
    for helper, line in zip(addresses[1::2], raw.splitlines(), strict=True):
        text = "\n".join(x["text"] for x in json.loads(line)["lines"])
        tail = f"jmp +0x{helper:x}"
        assert text.count(tail) == 1 and text.count("goto ") <= 5, text
        assert check_duplicates(graph, text.replace(tail, "ret")) == 6, text


def check_private_exits(exe, path):
    # Entry may bypass the entire loop. Each of the three ways out
    # must write its own value exactly once before reaching the join.
    graph = [(True, 9), (True, 6), (True, 7), (True, 8), "next", 1, 9, 9, 9, "ret"]
    omitted = {1, 2, 3}
    image, _ = program([encode(graph, omitted)])
    path.write_bytes(image)
    raw = subprocess.check_output([exe, path, "--session", "--gpu=off"],
                                  input=b"explain 1000 128\ndecompile 1000 128\n", timeout=30)
    brief, full = ("\n".join(x["text"] for x in json.loads(row)["lines"]) for row in raw.splitlines())
    assert reconstruct(brief) == reconstruct(full) == expected(graph, omitted), brief
    assert "goto " not in brief and brief.count("break") == 3, brief


def check_alignment(exe, path):
    # Three early tests, two loop exits. The first target is aligned.
    graph = [(True, 3), (True, 4), (False, 0), "next", "ret"]
    code = encode(graph, set(), align={3})
    targeted = bytearray(code)
    targeted[15] -= 7  # the first JZ now lands on the first NOP
    image, ips = program([code, targeted])
    path.write_bytes(image)
    commands = [f"explain {i:x} 128" for i in ips]+["function-asm 1000 128", "decompile 1000 128"]
    out = subprocess.check_output([exe, path, "--session", "--gpu=off"],
                                  input=("\n".join(commands)+"\n").encode(), timeout=30)
    clean, anchored, raw, full = ["\n".join(x["text"] for x in json.loads(l)["lines"]) for l in out.splitlines()]
    assert reconstruct(clean)==expected(graph, set()), clean
    assert "goto" not in clean and "NOPs" not in clean and "continue" in clean, clean
    assert "7 NOPs" in full and "7 NOPs" in anchored, (full, anchored)
    assert raw.count("nop")==7 and "jz +0x1040" in raw, raw


def check_grouped_call(exe, path):
    # The transfer note belongs to CALL, several instructions after the
    # display anchor. The second variant branches into the argument setup.
    graph = [(True, 3), (True, 4), (False, 0), "next", "ret"]
    for gate in (b"", bytes.fromhex("85 d2 74 06")):
        args = gate + bytes.fromhex("41 b8 03000000 ba 2a000000 ff d0")
        body = args + encode(graph, set())
        target = (7+len(body)+15) & ~15
        prefix = bytes.fromhex("48 8d 05") + struct.pack("<i", target-7)
        image, (entry, callback) = program([prefix+body, bytes.fromhex("31 c0 c3")])
        path.write_bytes(image)
        page = 3 if gate else 1
        commands = ["explain 1000 128", f"explain 1000 1 {page}", "asm @1 3",
                    "calls 1000", "function-asm 1000 128", "decompile 1000 128"]
        raw = subprocess.check_output([exe, path, "--session", "--gpu=off"],
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        replies = list(map(json.loads, raw.splitlines()))
        view, call, assembly, calls, listing, full = [
            "\n".join(x["text"] for x in r["lines"]) for r in replies]
        note = f" -> +0x{callback:x}"
        assert all(text.count(note)==1 for text in (view, call, calls, listing, full)), replies
        assert "goto " not in view and "continue" in view, view
        assert reconstruct(view.split(call+"\n")[1])==expected(graph, set()), view
        if gate:
            assert "if (edx) r8d=3" in view and call=="call rax [edx=42]"+note, view
        else:
            assert call=="call rax [r8d=3,edx=42]"+note, view
        anchor = entry+len(prefix)+(len(gate)+6 if gate else 0)
        assert replies[1]["lines"][0]["rva"]==replies[2]["lines"][0]["rva"]==anchor
        assert replies[1]["next_skip"]==page+1 and "call rax" in assembly
        assert replies[3]["lines"][0]["rva"]==entry+len(prefix)+len(args)-2


def check_deep_loops(exe, path):
    def nest(count, base=0):
        # Each test can skip its child loop. All latches also have
        # distinct memory tests, including the outer explicit jumps.
        return ([(False, base+2*count-i) for i in range(count)] + ["next"] +
                [(True, base+i) for i in reversed(range(count))])

    tree = nest(9)
    side = tree.copy()
    side[9] = (False, 17)  # leave several loops for the second outer latch
    graphs = [tree+["ret"], side+["ret"], tree+nest(5, len(tree))+["ret"]]
    image, addresses = program([encode(g, set(), True) for g in graphs])
    path.write_bytes(image)
    commands = [f"{mode} {ip:x} 256" for ip in addresses for mode in ("explain", "decompile")]
    raw = subprocess.check_output([exe, path, "--session", "--gpu=off"],
                                  input=("\n".join(commands)+"\n").encode(), timeout=30)
    replies = list(map(json.loads, raw.splitlines()))
    assert len(replies)==len(commands)
    for i, reply in enumerate(replies):
        text = "\n".join(x["text"] for x in reply["lines"])
        assert not reply.get("limited") and reconstruct(text)==expected(graphs[i//2], set()), text
        if not i%2:
            # An independent shallower nest still fits in its entirety.
            assert text.count("while (")>=(9 if i//2==2 else 4), text
            assert max(len(l)-len(l.lstrip()) for l in text.splitlines())<=7, text


def check_shared_calculation(exe, path):
    def duplicated(mult=4,base="4c 01 c8",location=1,enter=False):
        # Both arms compute a scaled address, branch on a field and
        # choose one of two writes. Their physical jump senses differ.
        left = bytes.fromhex("48 89 11 48 c1 e0 04 4c 01 c8 80 78 01 00")
        right = bytes.fromhex(f"4c 89 01 48 c1 e0 {mult:02x} {base} 80 78 {location:02x} 00")
        save = bytes.fromhex("48 89 01 c3")
        a = left+bytes([0x74,len(save)+len(right)+2])
        b = right+bytes([0x75,256-len(right)-2-len(save)])
        body = bytes.fromhex("85 d2 74")+bytes([len(a)+len(save)])+a+save+b+bytes.fromhex("48 89 41 08 c3")
        if enter:
            body = bytes.fromhex("45 85 c9 74")+bytes([4+len(a)+len(save)+7])+body
        return body
    bodies = [duplicated(), duplicated(3), duplicated(base="4c 01 d0"),
              duplicated(location=2), duplicated(enter=True)]
    image, addresses = program(bodies)
    path.write_bytes(image)
    commands = [f"explain {ip:x} 64" for ip in addresses]
    commands += ["decompile 1000 64", "explain 1000 1 1", "asm @1 1", "function-asm 1000 64"]
    raw = subprocess.check_output([exe, path, "--session", "--gpu=off"],
                                  input=("\n".join(commands)+"\n").encode(), timeout=30)
    replies = list(map(json.loads, raw.splitlines()))
    common, shift, base, field, enter, full, single, assembly, original = [
        "\n".join(x["text"] for x in answer["lines"]) for answer in replies]
    assert common.count("rax=(rax<<4)+r9")==1 and common.count("mem8[rax+1]")==1, common
    assert "goto " not in common and "edx ? rdx : r8" in common, common
    assert "<<4" in shift and "<<3" in shift, shift
    assert ")+r10" in base and ")+r9" in base, base
    assert "mem8[rax+1]" in field and "mem8[rax+2]" in field, field
    assert "if (r9d)" in enter and "rax+=r9" in enter and "rax<<=4" in enter, enter
    assert full.count("<< 4")==2 and original.count("shl rax")==2, (full, original)
    assert single=="rax=(rax<<4)+r9" and assembly.startswith("shl rax"), (single, assembly)
    assert replies[-3]["lines"][0]["rva"]==replies[-2]["lines"][0]["rva"]==0x1007


def check_string_move_effects(exe, path):
    # The generated code is never executed. Pin one physical A5 row
    # inside a statically induced loop, including differing address/segment
    # assumptions, and keep the SSE opcode that shares its mnemonic separate.
    cases = [
        ("fc", "a5", "", True),    # CLD
        ("fd", "a5", "fc", True),  # STD, restore DF before RET
        ("", "a5", "", True),      # entry DF not assumed
        ("", "f2 0f 10 06", "", False),  # SSE MOVSD xmm0,[rsi]
        ("", "f3 a5", "", False),        # REP
        ("", "67 a5", "", False),        # addr32
        ("", "64 a5", "", False),        # FS
        ("", "48 a5", "", False),        # qword move
    ]
    bodies, offsets = [], []
    for before, ins, after, _ in cases:
        before, ins, after = map(bytes.fromhex, (before, ins, after))
        loop = ins + b"\x83\xea\x01"  # sub edx,1
        loop += bytes((0x75, (-(len(loop) + 2)) & 255))
        taken = before + loop + after
        bodies.append(b"\x85\xd2\x74" + bytes([len(taken)]) + taken + b"\xb8\x13\x00\x00\x00\xc3")
        offsets.append(4 + len(before))
    image, entries = program(bodies)
    path.write_bytes(image)
    note = " /* mem32[rdi]=mem32[rsi]; rsi,rdi += DF ? -4 : 4 */"

    def query(*args):
        return json.loads(subprocess.check_output(
            [exe, path, *args, "--json", "--gpu=off"], timeout=30))

    def joined(answer):
        return "\n".join(row["text"] for row in answer["lines"])

    for entry, offset, (_, opcode, _, positive) in zip(entries, offsets, cases):
        address = entry + offset
        default = query(f"--explain={entry:x}")
        assert not default["limited"], default
        ordinary = joined(default)
        # The appended effects stay on the one original row, inside the loop.
        if positive:
            assert ordinary.count("movsd" + note) == ordinary.count(note) == 1, default
            rank = next(i for i, line in enumerate(ordinary.splitlines()) if note in line)
            single = query(f"--explain={entry:x}", f"--native-skip={rank}", "--native-limit=1")
            assert single["lines"][0]["rva"] == address and note in joined(single), single
        else:
            assert note not in ordinary, default
        raw = query(f"--asm={address:x}", "--native-limit=1")
        assert raw["lines"][0]["rva"] == address and note not in joined(raw), raw
        if opcode == "a5":
            assert joined(raw) == "movsd", raw
        full = query(f"--decompile={entry:x}")
        assert note not in joined(full), full
        terse = subprocess.check_output([exe, path, "--session-compact", "--gpu=off"],
                                        input=f"explain {entry:x} 32\n".encode(), timeout=30)
        assert note not in joined(json.loads(terse)), terse


def check_implicit_exchange(exe, path):
    # Same opcode 87 for register/register and memory forms. Only the
    # ordinary unprefixed dword/qword memory forms receive an atomic note.
    forms = [
        ("87 07", 32), ("48 87 07", 64), ("87 d8", 0),
        ("0f b1 37", 0), ("f0 87 07", 0), ("66 87 07", 0),
        ("64 87 07", 0), ("67 87 07", 0),
    ]
    from test_native_elf_split import framed

    entries = [0x1000 + 0x10*i for i in range(len(forms))]
    path.write_bytes(framed([(entry, bytes.fromhex("89 f0 " + op + " c3"), "")
                             for entry, (op, _) in zip(entries, forms)]))

    def query(*args):
        return json.loads(subprocess.check_output(
            [exe, path, *args, "--json", "--gpu=off"], timeout=30))

    def joined(answer):
        return "\n".join(row["text"] for row in answer["lines"])

    for entry, (_, width) in zip(entries, forms):
        view = query(f"--explain={entry:x}")
        raw = query(f"--asm={entry+2:x}", "--native-limit=1")
        full = query(f"--decompile={entry:x}")
        terse = subprocess.check_output([exe, path, "--session-compact", "--gpu=off"],
                                        input=f"explain {entry:x} 32\n".encode(), timeout=30)
        original = joined(raw)
        assert raw["lines"][0]["rva"] == entry + 2
        assert all("atomic mem" not in output for output in
                   [original, joined(full), joined(json.loads(terse))]), (raw, full, terse)
        if width:
            assert original == ("xchg [rdi], eax" if width==32 else "xchg [rdi], rax"), raw
            note = f" /* atomic mem{width} exchange */"
            assert not view["limited"] and joined(view).splitlines() == ["eax=esi", original+note, "ret"], view
            single = query(f"--explain={entry:x}", "--native-skip=1", "--native-limit=1")
            assert single["lines"] == [{"rva": entry+2, "text": original+note}], single
        else:
            assert "atomic mem" not in joined(view), view

    # The same supported-sized exchange is outside this ELF-only pilot in PE.
    pe, (entry,) = program([bytes.fromhex("89 d0 87 01 c3")])
    path = path.with_suffix(".dll")
    path.write_bytes(pe)
    view = joined(query(f"--explain={entry:x}"))
    assert "xchg [rcx], eax" in view and "atomic mem" not in view, view


def check_locked_fetch_add(exe, path):
    from test_native_elf_split import framed

    for sysv in (True, False):
        base, delta = ("rdi", "esi") if sysv else ("rcx", "edx")
        copy = "89 f0" if sysv else "89 d0"
        copy64 = "48 89 f0" if sysv else "48 89 d0"
        add = "01 f0" if sysv else "01 d0"
        m, disp = ("07", "47 f8") if sysv else ("01", "41 f8")
        exact = f"f0 0f c1 {m}"
        cases = (
            (copy, exact, "c3", f"eax=atomic_fetch_add32({base},eax)", ""),
            (copy, exact, add+" c3", f"eax=atomic_fetch_add32({base},eax)", "eax+="+delta),
            (copy64, f"f0 48 0f c1 {disp}", "c3", f"rax=atomic_fetch_add64({base}-8,rax)", ""),
            # Preserve raw when its flags are subsequently read.
            (copy, exact, "0f 92 c2 0f b6 c2 c3", "", ""),
            # No atomic claim for no LOCK, 16-bit, unusual address, or alias.
            (copy, f"0f c1 {m}", "c3", "", ""),
            (copy, f"66 f0 0f c1 {m}", "c3", "", ""),
            (copy, f"64 f0 0f c1 {m}", "c3", "", ""),
            (copy, f"67 f0 0f c1 {m}", "c3", "", ""),
            ("48 89 f8" if sysv else "48 89 c8", "f0 0f c1 00", "c3", "", ""),
        )
        for pre, op, post, expected, following in cases:
            code = bytes.fromhex(f"{pre} {op} {post}")
            if sysv:
                entry = 0x1030
                data = framed([(entry,code,"")])
            else:
                data, (_,entry) = program([bytes.fromhex("c3"),code])
            path.write_bytes(data)
            pc = entry+len(bytes.fromhex(pre))
            cmds = f"explain {entry:x}\ndecompile {entry:x}\nfunction-asm {entry:x} 40\n"
            for mode in ("--session", "--session-compact"):
                payload = subprocess.check_output([exe,path,mode,"--gpu=off"],input=cmds.encode(),timeout=30)
                explain, decompile, asm = list(map(json.loads,payload.splitlines()))
                views = ["\n".join(row["text"] for row in r["lines"]) for r in (explain,decompile,asm)]
                assert not explain["limited"], explain
                assert "atomic_fetch_add" not in views[1] and "atomic_fetch_add" not in views[2], views
                assert any(r["rva"]==pc and "xadd " in r["text"] for r in asm["lines"]), asm
                if expected:
                    assert views[0].splitlines().count(expected)==1, views
                    assert "lock xadd" not in views[0], views
                    if following:
                        assert views[0].index(expected)<views[0].index(following), views
                else:
                    assert "atomic_fetch_add" not in views[0] and "xadd " in views[0], views


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        check(Path(sys.argv[1]).resolve(), Path(folder)/"branches.dll")
        check_exit_tests(Path(sys.argv[1]).resolve(), Path(folder)/"exits.dll")
        check_private_exits(Path(sys.argv[1]).resolve(), Path(folder)/"multi-exit.dll")
        check_alignment(Path(sys.argv[1]).resolve(), Path(folder)/"aligned.dll")
        check_grouped_call(Path(sys.argv[1]).resolve(), Path(folder)/"callback.dll")
        check_deep_loops(Path(sys.argv[1]).resolve(), Path(folder)/"deep.dll")
        check_shared_calculation(Path(sys.argv[1]).resolve(), Path(folder)/"pairs.dll")
        check_string_move_effects(Path(sys.argv[1]).resolve(), Path(folder)/"string-moves.dll")
        check_implicit_exchange(Path(sys.argv[1]).resolve(), Path(folder)/"exchanges.elf")
        check_locked_fetch_add(Path(sys.argv[1]).resolve(), Path(folder)/"fetch-add.elf")
