"""A private dispatcher cell, guarded calls and closed scalar case regions."""

from pathlib import Path
import json
import struct
import subprocess
import sys
import tempfile

from test_native_query import program
from test_native_scalar_ssa import caller, callee, call_body, install
from test_native_state_dispatch import machine, listing, query
from cli_views import session_row


def state(outer, helper, escape=False):
    data, _, labels, _ = machine(4, outer, "call")
    data = data.replace(bytes.fromhex("4883ec18"), bytes.fromhex("4883ec28"))
    data = data.replace(bytes.fromhex("4883c418"), bytes.fromhex("4883c428"))
    if escape:
        data[labels["call"]-4:labels["call"]] = bytes.fromhex("488d0c24")
    image, (entry, leaf) = program([data, bytes.fromhex(helper)])
    assert leaf == entry + labels["helper"]
    return image, entry + labels["call"]


def dispatch_tail(issue="", decision="setcc"):
    # A peeled guard, mixed business updates after the state stores,
    # a separate latch and a detached arm beyond RET. All addresses
    # are relative to this generated instruction stream.
    code = bytearray()
    labels, refs, stores = {}, [], []

    def mark(name):
        labels[name] = len(code)

    def emit(hex_bytes):
        code.extend(bytes.fromhex(hex_bytes))

    def branch(op, name):
        emit(op)
        refs.append((len(code), name))
        code.extend(bytes(4))

    def state_value(n):
        stores.append(len(code))
        emit("c744242c")
        code.extend(struct.pack("<I", n))

    rotate = decision == "rotate"
    emit("4883ec38")
    if rotate:
        emit("894c2440")
    if decision == "chain":
        emit("89542440")
    state_value(1)
    emit("8b442440 89442424" if rotate else "8b44242c")
    emit({"escape": "4c8d54242c", "live": "4189c2"}.get(issue, "4189d2"))
    if not rotate:
        emit("85c0")
        branch("0f84", "end")
    emit("4531c9")
    branch("488d15", "table")
    if rotate:
        branch("e9", "latch")
    emit("662e0f1f840000000000")
    mark("head")
    emit("8b44242c 83f804")
    branch("0f87", "default")
    emit("48630482 4801d0 ffe0")
    mark("call")
    branch("e8", "helper")
    state_value(0)
    emit("31c1")
    def latch():
        mark("latch")
        emit("8b44242c 85c0")
        if decision == "boolean":
            emit("0f95c0 84c0")
        branch("0f85", "head")
        mark("end")
        emit("89c8")
        mark("return")
        emit("4883c438 c3")

    if rotate:
        branch("e9", "latch")
    else:
        latch()
    mark("one")
    if decision == "chain":
        emit("448b5c2440 4589da")
    emit("4431d1")
    state_value(2)
    emit("83c103")
    branch("e9", "latch")
    mark("two")
    if decision == "guard":
        emit("4589cb 4539c3")
        state_value(3)
        branch("0f82", "latch")
        if issue == "observe":
            emit("034c242c")
        state_value(4)
    else:
        if decision == "slot":
            emit("443b4c242c" if issue == "observed" else "443b4c2460")
            emit("19c0 83c004")
        else:
            emit("31c0 4539c1 0f93c0 83c003")
        stores.append(len(code))
        emit("8944242c")
    branch("e9", "latch")
    mark("three")
    emit("8d0c89")
    state_value(2)
    if issue == "partial":
        emit("8844242f")
    emit("4181e200800000 4585d2 0fb7c9 410f45ca 4401c9 4183c101")
    branch("e9", "latch")
    mark("default")
    if decision == "copy":
        emit("8b01" if issue == "load" else "89c8")
        branch("e9", "return")
    else:
        state_value(0)
        branch("e9", "latch")
    if rotate:
        latch()
    code.extend(b"\xcc" * (-len(code)%4))
    mark("table")
    for name in ("default", "one", "two", "three", "call"):
        code.extend(struct.pack("<i", labels[name]-labels["table"]))
    labels["helper"] = (len(code)+15) & ~15
    for at, name in refs:
        struct.pack_into("<i", code, at, labels[name]-at-4)
    helper = {"flags":"83d100 89c8 c3", "alias":"8b442434 c3"}.get(issue, "89c8 83f001 c3")
    image, (entry, leaf) = program([code, bytes.fromhex(helper)])
    assert leaf == entry+labels["helper"]
    if issue == "loader":
        struct.pack_into("<II", image, 0x98+112+12*8, leaf, 8)
    return image, {n:entry+p for n,p in labels.items()}, {entry+p for p in stores}


def detached_dispatch(exe, path):
    for decision in ("setcc", "guard", "slot", "boolean", "copy", "rotate", "chain"):
        image, pcs, stores = dispatch_tail(decision=decision)
        path.write_bytes(image)
        point = f"explain call:rva:{pcs['call']:x} 1"
        commands = ["explain entry 4096", "calls entry 4096", point, "asm func:entry 4096"]
        reply = subprocess.check_output(
            [exe, path, "--json=v1", "--session", "--source-map", "--gpu=off"],
            input=("\n".join(commands)+"\n").encode(), timeout=30)
        short, calls, single, raw = map(json.loads, reply.splitlines())
        text = listing(short)
        assert "switch" not in text and "goto" not in text and "[rsp+44]" not in text, text
        assert text.count("while")+text.count("loop") == 1, text
        assert "r10d=edx" in text and "ecx=(r10d ? r10d : ecx)" in text and "ecx+=r9d" in text, text
        assert text.index("r9d=0") < text.index("ecx+=3") < text.index("r9d+=1") < text.index(f"{pcs['helper']:x}"), text
        if decision == "rotate":
            assert "mem32[rsp+36]=[rsp+64]" in text
        assert text.count("mem32[rsp+96]") == int(decision=="slot"), text
        assert len(calls["lines"])==1 and calls["lines"][0]["rva"]==pcs["call"], calls
        assert single["lines"][0]["src"]==[[pcs["call"]]], single
        assert "call" in listing(raw) and "jmp" in listing(raw)
        mapped = {addr for line in short["lines"] for source in line["src"] for addr in source}
        assert stores | {pcs["head"], pcs["call"], pcs["latch"]} <= mapped, (stores, mapped)
        if decision == "chain":
            merged = [set(src) for line in short["lines"]
                      for row, src in zip(line["text"].splitlines(), line["src"])
                      if "r10d=r11d=[rsp+64]" in row]
            assert len(merged)==1 and {min(stores), pcs["one"], pcs["one"]+5} <= merged[0], merged

    for decision, issue in (("setcc","escape"), ("setcc","live"), ("setcc","flags"),
                            ("setcc","alias"), ("setcc","partial"), ("setcc","loader"),
                            ("guard","observe"), ("slot","observed"), ("copy","load")):
        data, _, _ = dispatch_tail(issue, decision)
        path.write_bytes(data)
        text = listing(query(exe, path, ["explain entry 4096"])[0])
        assert "[rsp+44]" in text, (decision, issue, text)


def switch_loop(issue=""):
    # uint32_t init = <closed table on arg3, cases 0 and 2 alias>;
    # for (uint64_t i=0; i<arg2*4; i+=4) init += arg1[i];
    buf = bytearray(b"\xcc" * 0x94)
    def put(pos, instruction):
        chunk = bytes.fromhex(instruction)
        buf[pos:pos+len(chunk)] = chunk

    put(0, "4183f803 773a")  # cmp r8d,3; ja default
    put(6, "4c8d155f000000")  # lea r10,[rip+0x5f]
    put(13, "4b630482 4c01d0 ffe0")
    for pos, value in ((0x18, 11), (0x20, 22), (0x30, 33), (0x40, 44)):
        put(pos, "b8")
        struct.pack_into("<IBB", buf, pos+1, value, 0xeb, 0x48-pos-7)
    if issue == "write":
        put(0x20, "8901 909090")
    if issue == "kill":
        put(0x30, "31c9 909090")
    if issue == "other":
        put(0x30, "41b9 21000000 eb10")
    if issue == "address":
        put(0x18, "4d89d0 9090")
    put(0x48, "4531c9 4885d2 740d 42030489 4983c104 4939d1 72f3 c3")
    if issue == "entry":
        put(0x40, "b8 2c000000 eb08")
    targets = (0x18, 0x20, 0x18, 0x30)
    struct.pack_into("<4i", buf, 0x6c, *(target-0x6c for target in targets))
    return bytes.fromhex("48c1e202 4589c0") + bytes(buf)

def two_selections(issue=""):
    # Two independent bounds and repeated table slots. ECX carries the
    # first result while RAX and R10 are recycled by the second lookup.
    header = bytes.fromhex("4589c0 4589c9")
    arm = switch_loop()[7:7+0x48]
    first, second = len(header), len(header)+len(arm)+2
    buf = bytearray(header+arm+bytes.fromhex("89c1")+arm+bytes.fromhex("0fafc1 01c8 c3"))
    buf[second+2] = 0xf9  # cmp r9d,3
    buf[second+16] = 0x8a  # [r10+r9*4]
    for pos in (0x18, 0x20, 0x30, 0x40):
        buf[second+pos+1] += 5
    if issue == "unused":
        buf[second-2:second] = bytes.fromhex("31c9")
    if issue == "store":
        buf[second+0x18:second+0x1d] = bytes.fromhex("8902 909090")
    if issue == "flags":
        buf[-6:] = bytes.fromhex("0f44c1 01c8 c3")
    buf.extend(b"\xcc" * ((-len(buf))%16))
    for base in (first, second):
        table = len(buf)
        struct.pack_into("<i", buf, base+9, table-base-13)
        targets = [base+p for p in (0x18,0x20,0x18,0x30)]
        if issue == "cross" and base == second:
            targets[1] = first+0x20
        buf.extend(struct.pack("<4i", *(t-table for t in targets)))
    return buf


def updates():
    # Switch with a pass-through alias and per-arm arithmetic on R9D.
    buf = bytearray(switch_loop()[7:])
    for pos, inst in ((0x18, "4183c105"), (0x20, "41f7d1"),
                      (0x30, "41c1c103"), (0x40, "4183f112")):
        code = bytes.fromhex(inst)
        buf[pos:pos+5] = code.ljust(5, b"\x90")
    # Case 2 jumps directly to the common consumer.
    struct.pack_into("<i", buf, 0x6c+8, 0x48-0x6c)
    buf[0x48:0x4d] = bytes.fromhex("428d040a c3")
    return bytes.fromhex("4589c0 4589c9") + buf


def delayed_save(path, issue=""):
    # A nonvolatile temporary is used only by the taken loop. The entry
    # unwind describes the common allocation. Both paths must consume the
    # same set of saves before the common calculation and RET.
    buf = bytearray(switch_loop()[7:])
    tail = bytearray.fromhex(
        "4531c9 83fa02 7217 48893c24 89d7 42030489 4183c101 4139f9 72f3 "
        "488b3c24 4139d1 7304 42030489 83f007 4883c408 c3")
    if issue == "entry":
        tail[7] = 4  # the bypass edge lands after the save
    if issue == "slot":
        tail[8:12] = bytes.fromhex("48891c24")
    if issue == "lost":
        tail[27:31] = b"\x90" * 4
    if issue == "store":
        tail[14:18] = bytes.fromhex("42890489")
    buf[9] = 0x6f
    struct.pack_into("<4i", buf, 0x7c, *(t-0x7c for t in (0x18, 0x20, 0x18, 0x30)))
    buf[0x48:0x48+len(tail)] = tail
    body = bytes.fromhex("4883ec08 4589c0") + buf
    body += b"\xcc" * (-len(body) % 4)
    off = len(body)
    body += bytes.fromhex("01040100 04320000" if issue == "unwind" else "01040100 04020000")
    image, (_, addr) = program([b"\xc3", body])
    struct.pack_into("<I", image, len(image)-4, addr+off)
    path.write_bytes(image)
    return addr


def dispatcher(exe, path):
    for mode, slot, overlap in (("stack", "[rsp+4]", "0c"), ("frame", "[rbp-4]", "2c")):
        cases = [
            ("89c8 83f001 c3", False, True),     # scalar leaf
            ("8b442408 c3", False, True),        # adjacent to, outside the cell
            ("8b4424" + overlap + " c3", False, False),
            ("894424" + overlap + " c3", False, False),
            ("4889e0 c3", False, False),         # publishes frame address
            ("8901 c3", False, False),           # unverified destination
            ("e800000000 c3", False, False),     # further call
            ("89c8 c3", True, False),            # caller escapes frame
        ]
        if mode == "stack":
            cases += [("488b442408 c3", False, False),  # crosses boundary
                      ("8944240e c3", False, False)]     # partial overlap
        for helper, escape, private in cases:
            image, call = state(mode, helper, escape)
            path.write_bytes(image)
            page, body, calls, raw = query(exe, path, [
                session_row(m, "entry 4096") for m in ("explain", "explain detail=full", "calls", "asm func:")])
            text = listing(page)
            assert (slot not in text) == private, (mode, helper, escape, text)
            assert slot in listing(body) and "call" in listing(raw)
            assert len(calls["lines"]) == 1 and calls["lines"][0]["rva"] == call, calls
            target = listing(calls).removeprefix("+0x")
            assert target in text and "while" in text, text
            if private:
                assert "101" in text and "102" in text and "mem32[rcx+4]+=1" in text, text


def guarded(exe, path):
    # Skip the call in one iteration of a counted loop.
    outer = caller.replace("eb 0f 8b", "eb 15 83 7d f8 02 75 0b 8b").replace("72 e9", "72 e3")
    text = call_body(exe, path, outer, callee)
    assert text.count("call(") == text.count("while") == 1 and "goto" not in text, text
    assert text.index("while") < text.index("if (v2 != 2)") < text.index("else") < text.index("call(")
    assert ", ecx=v2).rax" in text, text
    for bad in ("8b 45 30", "44 89 d0"):  # stack argument, undeclared temporary
        text = call_body(exe, path, outer, callee.replace("8b 45 10", bad))
        assert "call" in text and "ecx=v2" not in text and "[rbp-8]" in text, text


def cases(exe, path):
    addr, = install(path, [switch_loop()])
    commands = [f"{m} {addr:x} 4096" for m in ("explain", "explain detail=full", "fields")]
    explanation, body, fields = map(listing, query(exe, path, commands))
    choice = "switch (u32(arg3)) {0:11, 1:22, 2:11, 3:33, default:44}"
    for text in (explanation, body):
        assert text.count(choice) == 1 and text.count("while") == 1 and "goto" not in text, text
        assert text.index(choice) < text.index("mem32[arg1") < text.index("while"), text
    assert "arg1[i*16]+0x0 read32" in fields, fields

    reply = subprocess.check_output(
        [exe, path, "--json=v1", "--session", "--source-map", "--gpu=off"],
        input=(commands[0] + "\n").encode(), timeout=30)
    lines = json.loads(reply)["lines"]
    sources = [src for line in lines for text, src in zip(line["text"].splitlines(), line["src"])
               if choice in text]
    assert len(sources) == 1, lines
    required = (0, 4, 6, 13, 17, 20, 0x18, 0x1d, 0x20, 0x25, 0x30, 0x35, 0x40, 0x45)
    assert {addr + 7 + i for i in required} <= set(sources[0]), sources
    for issue in ("write", "other", "kill", "address", "entry"):
        install(path, [switch_loop(issue)])
        explanation, body, fields = map(listing, query(exe, path, commands))
        assert "switch (u32(arg3))" not in body + explanation, (issue, body, explanation)
        if issue == "kill":
            assert "arg1[i*16]" not in fields, fields
        if issue == "write":
            assert "arg1+0x0 write32" in fields, fields

    install(path, [two_selections()])
    second = "switch (u32(arg4)) {0:16, 1:27, 2:16, 3:38, default:49}"
    for answer in query(exe, path, commands[:2]):
        text = listing(answer)
        assert text.count(choice) == text.count(second) == 1 and "goto" not in text, text
        assert text.index(choice) < text.index(second) and "* v1) + v1" in text, text
    reply = subprocess.check_output(
        [exe, path, "--json=v1", "--session", "--source-map", "--gpu=off"],
        input=(commands[0] + "\n").encode(), timeout=30)
    parts = [set(row) for line in json.loads(reply)["lines"] for row in line["src"]]
    assert len(parts)==2 and parts[0].isdisjoint(parts[1]), parts
    for offset, group in zip((6, 80), parts):
        assert {addr + offset + i for i in required} <= group, group
    for issue in ("unused", "store", "flags", "cross"):
        install(path, [two_selections(issue)])
        for answer in query(exe, path, commands[:2]):
            text = listing(answer)
            assert choice not in text and second not in text, (issue, text)

    install(path, [updates()])
    text = listing(query(exe, path, commands[:1])[0])
    for part in ("0:u32(u32(arg4) + 5)", "1:u32(~u32(arg4))", "2:u32(arg4)",
                 "3:rotl32(u32(arg4), 3)", "default:u32(u32(arg4) ^ 18)", "u32(arg2 + "):
        assert part in text, (part, text)

    for issue in ("", "entry", "slot", "lost", "store", "unwind"):
        assert delayed_save(path, issue) == addr
        text = listing(query(exe, path, commands[:1])[0])
        if issue:
            assert choice not in text and "rsp" in text, (issue, text)
        else:
            assert choice in text and text.count("mem32[arg1") == 2 and "rsp" not in text, text
            assert text.index("if (u32(arg2) < 2)") < text.index("else") < text.index("do {")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        binary = Path(directory) / "flow.dll"
        dispatcher(sys.argv[1], binary)
        detached_dispatch(sys.argv[1], binary)
        guarded(sys.argv[1], binary)
        cases(sys.argv[1], binary)
