"""Demand SSA over long diamonds, irreducible loops and alternative entries."""
import struct
import sys
import tempfile
from pathlib import Path

from test_sys_core_dataflow import session, text, write_fixture


def fixture(path, code):
    body = bytes.fromhex(code + " c3")
    write_fixture(path, body)
    if path.suffix == ".so" and len(body) >= 4096:
        # Place the read-only segment after the enlarged text segment.
        data = bytearray(path.read_bytes())
        address = (len(body) + 8191) & -4096
        struct.pack_into("<QQ", data, 64 + 2*56 + 16, address, address)
        struct.pack_into("<Q", data, 0x700 + 2*64 + 16, address)
        path.write_bytes(data)
    return 0x1000 + len(body) - 1


def check(exe, path):
    pe = path.suffix == ".dll"
    first = "Win64 arg1" if pe else "SysV integer arg4"
    second = "Win64 arg2" if pe else "SysV integer arg3"
    start = "4889c8 "
    one = f"mov rax, rcx ; entry rcx ({first})"
    two = f"mov rax, rdx ; entry rdx ({second})"
    diamond = "85d2 7401 90 "
    # More than 5,000 blocks. All phis after the two physical writes
    # must be trivial. Decoding unrelated registers must not spend the
    # next query's budget. Check pagination across a warm cache too.
    end = fixture(path, start + "85d2 7403 4889d0 " + diamond*2500)
    query = f"origin {end:x},rax"
    for compact in (False, True):
        cold, _, _, page, last, warm = session(
            exe, path, query, f"origin {end:x},ah", f"origin {end:x},al",
            query + " 1", "next", query, compact=compact)
        assert text(cold) == [one, two] and cold["lines"] == warm["lines"], (cold, warm)
        assert [row["rva"] for row in cold["lines"]] == [0x1000, 0x1007]
        assert cold["scope"] == "reaching definitions at control-flow join", cold
        assert page["lines"] + last["lines"] == cold["lines"] and not last["limited"]
    # Two entries to the strongly connected component, each also able
    # to exit. All external operands refer to the same physical write.
    end = fixture(path, start + "85d2 7404 85c9 7404 85f6 75f8")
    value, = session(exe, path, f"origin {end:x},rax")
    assert text(value) == [one] and "unresolved" not in value["scope"], value
    # The same cycle with an AL definition. AH is independent, AL has
    # two definitions, and RAX must expose the unresolved retained bits.
    end = fixture(path, start + "85d2 7404 b007 7404 85f6 75f8")
    full, high, low = session(exe, path, *(f"origin {end:x},{reg}" for reg in ("rax", "ah", "al")))
    assert text(high) == [f"mov rax, rcx ; entry ch ({first})"], high
    assert text(low) == [f"mov rax, rcx ; entry cl ({first})", "mov al, 0x07"], low
    assert "unresolved" not in high["scope"] + low["scope"]
    assert "unresolved" in full["scope"] and text(full)[0] == one, full
    # A block that is also a local CALL target has a second entry state.
    end = fixture(path, start + "85d2 7406 e801000000 c3 " + diamond)
    alt, = session(exe, path, f"origin {end:x},rax")
    assert text(alt) == [one] and "additional sources unresolved" in alt["scope"], alt
    # The same R12 use was answered directly and lost inside the vector
    # expression when that nested reader had a smaller, fixed walk.
    for length in (0, 550):
        code = "4154 85d2 7405 4c8b20 eb05 4c8b642420 " + "448bc1 " * length
        code += "85c9 7401 90"
        at = 0x1000 + len(bytes.fromhex(code))
        code += " f3410f58442408"
        use = 0x1000 + len(bytes.fromhex(code))
        end = fixture(path, code + " 66480f7ec1 415c")
        direct, lane, copy = session(exe, path, f"origin {at:x},r12",
                                     f"origin {use:x},xmm0.f32", f"origin {end:x},rcx")
        writes = [(0x1006, "mov r12, [rax]"), (0x100b, "mov r12, [rsp+0x20]")]
        assert [(r["rva"], r["text"].split(" ;")[0]) for r in direct["lines"]] == writes, direct
        for source in (lane, copy):
            evidence = [(r["rva"], r["text"]) for r in source["lines"] if r["text"].startswith("base")]
            assert evidence == [(ip, "base(2): " + op) for ip, op in writes], source
    # Both writers are separated from a low lane conversion by thousands
    # of joins. Reusing XMM0 after conversion must not alter its operand.
    for padding in ("", "0f57c0"):
        branches = "85d2 7406 660f6ec1 eb04 660f6ec2 " + diamond*1450
        conversion = 0x1000 + len(bytes.fromhex(branches))
        end = fixture(path, branches + "f30f2cc0 " + padding)
        result, lane = session(exe, path, f"origin {end:x},eax", f"origin {conversion:x},xmm0.f32")
        for answer in (result, lane):
            assert [r["rva"] for r in answer["lines"] if "movd xmm0" in r["text"]] == [0x1004, 0x100a], answer
            assert "xorps" not in str(answer) and "budget" not in answer["scope"], answer
        assert result["lines"][0]["rva"] == conversion, result
    # A definition at the very end of the straight-line budget is
    # visible. A single extra instruction must never imply a fresh input.
    for count in (65535, 65536):
        end = fixture(path, "4889c8 " + "90 " * count)
        query = f"origin {end:x},rax"
        first_answer, _, again = session(exe, path, query, f"origin {end:x},rdx", query)
        assert first_answer == again
        if count == 65535:
            assert text(again) == [one] and "unresolved" not in again["scope"], again
        else:
            assert not text(again) and "partial: local history budget" in again["scope"], again
    # Exceed even the extended work budget. Cache hits cannot silently
    # extend the search on a second request.
    end = fixture(path, start + diamond*11200)
    query = f"origin {end:x},rax"
    a, _, b = session(exe, path, query, f"origin {end:x},al", query)
    assert a == b and not a["lines"] and "partial: predecessor search budget" in a["scope"], (a, b)

    # A loop update must be unique on every completed lap. Long preheaders,
    # diamonds and multiple latches do not prevent an induction proof.
    def lap(prefix, body, *, step=True, extra_latch=False):
        pre = bytes.fromhex(prefix)
        m = bytearray.fromhex(body)
        jump = lambda n: b"\x0f\x85" + struct.pack("<i", -n-6)
        if extra_latch:
            m += jump(len(m))
        m += bytes.fromhex("ff cb")
        m += jump(len(m))
        fixture(path, (pre + m).hex())
        at = 0x1000 + len(pre)
        cmd = f"origin {at:x},rcx"
        full, _, hot = session(exe, path, cmd, f"origin {at:x},ch", cmd)
        assert full == hot, (full, hot)
        assert ("each iteration:" in str(full)) == step, full
        if step:
            assert text(full)[-1] == "each iteration: rcx += 16", full
            if pre:
                assert text(full)[0].startswith("initial: mov rcx, rdx"), full
            page, end = session(exe, path, cmd + " 1", "next")
            assert page["lines"] + end["lines"] == full["lines"], full

    stride = "48 83 c1 10 "
    lap("4889d1 " + "90 "*330, diamond*90 + stride + diamond*90)
    lap("4889d1", diamond + stride + "85 c0 ", extra_latch=True)
    lap("", diamond + stride)
    for ins, delta in (("48ffc1", "+= 1"), ("48ffc9", "-= 1")):
        fixture(path, "4889d1 " + ins + " 75fb")
        update, = session(exe, path, "origin 1003,rcx")
        assert text(update)[-1] == "each iteration: rcx " + delta, update
        assert "entry rdx" in text(update)[0], update
    lap("", "85 c0 74 04 " + stride, step=False)
    lap("", "85 c0 74 02 b5 7f " + stride, step=False)
    lap("", "90 " + stride + "85 c0 75 f8 ", step=False)
    lap("", stride + "0f 45 ca ", step=False)
    lap("", stride + "48 83 e9 08 ", step=False)

    if pe:
        # A conditional helper may preserve the initial induction input on
        # both return paths. Mutating either the whole or low byte cancels it.
        from test_native_query import program
        head = bytes.fromhex("4883ec28 4989c9 e800000000 85d2 7401 90 4983c101 85c9 75f3 4883c428 c3")
        for effect, preserved in (("31d2", True), ("4531c9", False), ("41b100", False)):
            helper = bytes.fromhex("85c9 7402 31c0 " + effect + " c3")
            data, starts = program([head, helper])
            struct.pack_into("<i", data, 512 + 8, starts[1] - 0x100c)
            path.write_bytes(data)
            loop, other, repeated = session(exe, path, "origin 100c,r9", "origin 1011,r9", "origin 100c,r9")
            assert loop == repeated, loop
            for value in (loop, other):
                assert ("entry rcx" in str(value)) == preserved, value
                assert ("initial source unresolved" in value["scope"]) != preserved, value
                assert text(value)[-1] == "each iteration: r9 += 1", value


def kept_registers(exe, path):
    from test_sys_core_abi import framed_elf
    from test_sys_core_dataflow import program

    # Query the same unchanged register at the call and as an operand
    # of a later copy. Both views require all normal returns to agree.
    win = path.suffix == ".dll"
    for vector in (False, True):
        move = bytes.fromhex("0f57c9" if vector else "4989ca" if win else "4989fa")
        copy = bytes.fromhex("0f28c1 c3" if vector else "4c89d0 c3")
        caller = move + bytes.fromhex("e8 38000000") + copy
        reg, result = ("xmm1.f32", "xmm0.f32") if vector else ("r10", "rax")

        def verify(body, keep, assume=False, handler=False):
            if win:
                data, starts = program([caller.ljust(64, b"\xcc"), body])
                assert starts == [0x1000, 0x1040]
                if handler:
                    # EHANDLER names an independent entry. A local graph
                    # without the exception edges cannot prove this helper.
                    struct.pack_into("<I", data, len(data)-4, 0x1020)
                    struct.pack_into("<III", data, 0x220, 9, 0x1030, 0)
                    data[0x230] = 0xc3
            else:
                data = framed_elf({0x1000: caller, 0x1040: body})
            path.write_bytes(data)
            query = f"origin 1008,{reg}"
            direct, via, _, again = session(exe, path, query, f"origin 100b,{result}",
                                             "function-asm 1040 16", query, compact=vector)
            assert direct == again, (direct, again)
            expected = [0x1000] if keep else [0x1003] if vector else []
            assert [row["rva"] for row in direct["lines"]] == expected, direct
            assert [row["rva"] for row in via["lines"]] == [0x1008] + expected, via
            assert ("unresolved" in direct["scope"]) != keep, direct
            assert ("assuming normal return" in direct["scope"]) == assume, direct

        # The slow arm extends beyond the old 192-op helper walk.
        split = bytes.fromhex("85d2 7401 c3")
        head = split + b"\x90"*208
        verify(head + bytes.fromhex("31c0 c3"), True)
        verify(head + bytes.fromhex("ebfe"), True)  # No return on the other arm.
        verify(head + bytes.fromhex("8901 c3"), True, assume=True)
        verify(head + bytes.fromhex("0f57c9 c3" if vector else "41b201 c3"), False)
        verify(head + b"\xe8" + struct.pack("<i", -len(head)-5) + b"\xc3", False)
        for tail in ("488d542408 48010a c3",  # Exposed stack and unknown store.
                     "85c9 7401 50 c3",        # Incompatible stack depths at RET.
                     "85c9 7401 b831c0c300 c3",  # Edge inside an immediate.
                     "e800000000 c3", "ffe0"):
            verify(head + bytes.fromhex(tail), False)
        if win:
            verify(split + bytes.fromhex("31c0 c3"), False, handler=True)
            for count in (4091, 4092):
                verify(split + b"\x90"*count + bytes.fromhex("31c0 c3"), count == 4091)


def returned_values(exe, path):
    from test_sys_core_abi import framed_elf
    from test_sys_core_dataflow import program

    def install(helper):
        caller = bytes.fromhex("e8 00000000 85c0 c3")
        if path.suffix == ".dll":
            data, (base, entry) = program([caller, helper])
            struct.pack_into("<i", data, 0x201, entry - base - 5)
        else:
            base, entry = 0x1000, 0x1040
            data = framed_elf({base: b"\xe8" + struct.pack("<i", entry - base - 5) + caller[5:],
                               entry: helper})
        path.write_bytes(data)
        return entry

    # Independent exits, each reached through a unique guard prefix.
    # The last owns all taken decisions. This is not a chain of diamonds.
    cases = 32
    helper = b"\x90"*65 + b"".join(bytes((0x83, 0xf9, i, 0x75, 6, 0xb8)) +
                                   struct.pack("<I", i+2) + b"\xc3" for i in range(cases))
    entry = install(helper + bytes.fromhex("31c0 c3"))
    cmps = [entry+65+11*i for i in range(cases)]
    guards = [ip+3 for ip in cmps]
    writers = [ip+5 for ip in cmps] + [entry+len(helper)]
    query = "origin 1005,eax 512"
    for compact in (False, True):
        full, branch, first, second, last, _, warm = session(
            exe, path, query, "branch @2", "origin 1005,eax 24", "next", "next",
            f"function-asm {entry:x} 4", query, compact=compact)
        assert full == warm and "conditional return candidates" in full["scope"], full
        assert not full["limited"] and not last["limited"]
        assert full["lines"] == first["lines"] + second["lines"] + last["lines"]
        assert [row["rva"] for row in full["lines"]] == [0x1000] + guards + writers
        assert [row["rva"] for row in branch["lines"]] == [guards[0], cmps[0]]
        for i, line in enumerate(text(full)[1+cases:]):
            assert line.count(" taken") == i and line.count(" fall-through") == (i < cases), line
        assert text(full)[-1].endswith("taken: xor eax, eax")

    # The same guard writer can reach a join through both arms. A
    # second physical flag writer or an uninitialized result byte
    # invalidates the proof. Extra joins cannot generate unlimited paths.
    for body, count in (("31c0 85c9 7402 89d0 7402 89c8 c3", 4),
                        ("31c0 85c9 7402 85d2 7402 89c8 c3", 0),
                        ("31c0 85c9 7402 89d0 7402 89c8 7402 89d0 c3", 0),
                        ("85c9 7403 88d0 c3 89c8 c3", 0),
                        ("31c0 85c9 74fc c3", 0)):
        entry = install(bytes.fromhex(body))
        a, _, b = session(exe, path, query, "origin 1005,al", query)
        assert a == b and not a["limited"], a
        assert sum(line.startswith("return if ") for line in text(a)) == count, a
        if count:
            assert all(f"; +0x{entry+2:x} test ecx, ecx" in line for line in text(a)[1:3]), a
        else:
            assert "callee result unresolved" in a["scope"] and len(a["lines"]) == 1, a

    if path.suffix == ".dll":
        # Discovery can freeze exactly 4096 instructions. A partially
        # decoded cold exit, a jump into another operand, or a clipped
        # owner never supplies a result, even after warming both views.
        pair = bytes.fromhex("85c9 7406 b801000000 c3 31c0 c3")
        for helper, valid in ((b"\x90"*4090 + pair, True), (b"\x90"*4091 + pair, False),
                              (bytes.fromhex("0f1f8000000000")*2350 + pair, False),
                              (bytes.fromhex("31c0 85c9 7401 b831c0c300 c3"), False)):
            entry = install(helper)
            cold, _, _, warm = session(exe, path, query, f"function-asm {entry:x} 16",
                                       f"origin {entry+len(helper)-1:x},eax", query)
            assert cold == warm and ("conditional return candidates" in cold["scope"]) == valid, cold
            if not valid:
                assert "callee result unresolved" in cold["scope"] and len(cold["lines"]) == 1, cold


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        for ext in (".dll", ".so"):
            check(Path(sys.argv[1]).resolve(), Path(temp) / ("demand" + ext))
            returned_values(Path(sys.argv[1]).resolve(), Path(temp) / ("returns" + ext))
            kept_registers(Path(sys.argv[1]).resolve(), Path(temp) / ("kept" + ext))
    print("[PASS] pruned register SSA, cyclic joins, alternative entries and query budgets")
