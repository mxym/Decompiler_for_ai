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


def shared_definitions(exe, path):
    # A conditional initial value prevents a closed induction formula.
    # The same physical update reaches the use and the next iteration.
    pc = fixture(path, "89c8 410f42c1 01c0 85d2 75fa")
    query = f"origin {pc:x},eax"
    full, head, tail = session(exe, path, query, query + " 1", "next")
    assert [row["rva"] for row in full["lines"]] == [0x1006, 0x1002], full
    assert text(full)[0] == "add eax, eax [loop-carried]" and "unresolved" in full["scope"], full
    assert head["lines"] + tail["lines"] == full["lines"], full

    # Two reads reach the same ordered stores. An optional bypass makes
    # the second set a proper suffix. A different byte lane stays distinct.
    init = bytes.fromhex("c7442420 00000000")
    for i in range(1, 11):
        init += bytes.fromhex("f7c2") + struct.pack("<I", 1 << i)
        init += bytes.fromhex("7408 c7442420") + struct.pack("<I", i)
    for bypass, byte in ((False, False), (True, False), (False, True)):
        code = bytes.fromhex("4883ec28")
        if bypass:
            code += bytes.fromhex("4585c0 750d c7442420 ffffffff e9") + struct.pack("<i", len(init)+4)
        code += init + bytes.fromhex("85c9 7406")
        first = 0x1000 + len(code)
        code += bytes.fromhex("8b442420 eb05 0fb6442421" if byte else "8b442420 eb04 8b442420")
        pc = fixture(path, code.hex() + "4883c428") - 4
        query = f"origin {pc:x},eax"
        for compact in (False, True):
            full, page, rest, warm = session(
                exe, path, query+" 128", query+" 12", "next", query+" 128", compact=compact)
            assert full["lines"] == page["lines"] + rest["lines"] == warm["lines"], full
            assert not rest["limited"] and not full["limited"], rest
            other = text(full)[1]
            if byte:
                assert "11 possible stores" in other and len(full["lines"]) == 24, full
            else:
                label = "last 11 stores of" if bypass else "same stores as"
                assert other.endswith(f"{label} +0x{first:x}"), full
                assert len(full["lines"]) == (14 if bypass else 13), full
                writers = [r["rva"] for r in full["lines"][2:]]
                assert writers == sorted(set(writers)), full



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


def caller_save_bounds(exe, path):
    from test_sys_core_abi import append_unwind
    from test_sys_core_dataflow import program

    # The physical caller RSP is the same for a direct prefix and a
    # join reached through a verified unwind row. A qword can straddle
    # a save, a return address or either edge of the incoming home area.
    def verify(prologue, release, unwind, offsets, allowed):
        bodies, expected = [], []
        tail = bytes.fromhex(release)
        for branch in ("", "85c0 7402 9090"):
            for disp in offsets:
                prefix = bytes.fromhex(prologue + " " + branch + " 488d4c24") + struct.pack("b", disp)
                bodies.append(prefix + bytes.fromhex("41b823000000 e800000000") + tail)
                expected.append((disp, disp in allowed))
        data, starts = program([*bodies, bytes.fromhex("488911 c3")])
        append_unwind(data, [unwind]*len(bodies) + ["01000000"])
        commands = []
        for caller, start in zip(bodies, starts):
            pc = start + len(caller) - len(tail)
            struct.pack_into("<i", data, 0x200 + pc - 0x1000 - 4, starts[-1] - pc)
            commands.append(f"origin {pc:x},r8 128 0 {start:x}")
        path.write_bytes(data)
        answers = session(exe, path, *commands, *reversed(commands))
        assert answers[:len(commands)] == answers[len(commands):][::-1], answers
        for (disp, ok), answer in zip(expected, answers):
            assert ("unresolved" not in answer["scope"]) == ok, (disp, answer)
            if ok:
                assert "0x23" in str(answer), (disp, answer)

    verify("53 56 4883ec28", "4883c428 5e 5b c3", "01060300 0642 0260 01300000",
           (32, 33, 40, 48, 56, 60, 63, 64, 72, 88, 89), {32, 64, 72, 88})
    verify("53 4883ec20", "4883c420 5b c3", "01050200 0532 0130",
           (24, 25, 32, 40, 47, 48, 72, 73), {24, 48, 72})
    # The lowest save is in the fixed allocation. A second, unaligned
    # SAVE_NONVOL_FAR also occupies bytes in two different home slots.
    verify("4883ec48 48895c2430 488974245b", "488b74245b 488b5c2430 4883c448 c3",
           "010e0600 0e65 5b000000 0934 0600 0482",
           (40, 41, 48, 72, 80, 83, 84, 91, 98, 99, 104, 105), {40, 80, 83, 99, 104})
    # An omitted home save remains visible in the prologue itself.
    verify("48895c240c 4883ec38", "4883c438 488b5c240c c3",
           "01090100 09620000", (48, 56, 64, 68, 75, 76, 88), {48, 76, 88})


def caller_array_domains(exe, path):
    from test_sys_core_abi import append_unwind
    from test_sys_core_dataflow import program

    # RCX points at three caller qwords. A pointer copy below the
    # array may coexist with a numeric read. A one-byte overlap cannot.
    # A runtime count is qualified only for the explicit origin.
    bodies, expected = [], []
    def case(status, *, caller="", helper="", init="31c0", advance="48ffc0",
             check="4839d0", jump=0x72, before="", dest=0x30):
        prefix = bytes.fromhex("4883ec48 488d4c24") + bytes([dest]) + bytes.fromhex(caller + " 0f57c9")
        loop = bytes.fromhex(before + " 4c8b14c1 4c8914c1 " + advance + check)
        body = bytes.fromhex("4883ec18 48890c24 " + helper + init) + loop
        body += struct.pack("Bb", jump, -len(loop)-2) + bytes.fromhex("4883c418 c3")
        expected.append((len(prefix), status))
        bodies.extend([prefix + bytes.fromhex("e800000000 4883c448 c3"), body])

    case("conditional")
    case("conditional", caller="48894c2420")
    # The two arrays share the same depth and latch. A spill reloaded
    # after an R8 store has not been isolated through RCX or vice versa.
    for base in ("c6040100", "41c6040000"):
        for early in (False, True):
            read = "4c8b5c2408"
            before = "4889542408 " + (read + base if early else base + read)
            case("conditional" if early or base == "c6040100" else "unknown",
                 caller="4c8d442428", before=before, check="4c39d8")
    case("conditional", helper="48635208 85d2 7e12", jump=0x75)
    # Align a known positive signed length down to whole pairs. A
    # narrower literal mask or a missing positivity check is different.
    pair = dict(advance="4883c002", jump=0x75)
    case("conditional", helper="48635208 83fa02 7c19 81e2feffff7f", **pair)
    case("unknown", helper="48635208 83fa02 7c19 81e2fe7f0000", **pair)
    case("unknown", helper="48635208 81e2feffff7f", **pair)
    case("conditional", init="31c0 4889442408 488b442408")
    case("safe", caller="ba02000000")
    case("safe", helper="8b542440", caller="c744242002000000")
    case("safe", check="4883f803")
    for caller in ("48894c2430", "48894c2429", "ba04000000", "48c7c2ffffffff",
                   "48ba0000000001000000", "48b8ffffffffffffffff 4889c2"):
        case("unknown", caller=caller)
    for helper, caller in (("8b542440", "c744242004000000"),
                           ("8b542440", "c744242002000000 c644242101"),
                           ("488b542440", "48c744242004000000"),
                           ("4c8b4c2440 4c89ca", "48c744242004000000"),
                           ("4c89ca", "49c7c1ffffffff")):
        case("unknown", helper=helper, caller=caller)
    case("unknown", dest=0x48)
    case("unknown", check="4883f864")
    case("unknown", helper="83e27f")
    case("unknown", helper="0fb6d2")
    case("unknown", helper="ba02000000 85ff 7405 ba64000000")
    case("unknown", check="4839c0", jump=0x74)
    case("unknown", helper="ba64000000", check="4883ea01", jump=0x75)
    case("unknown", advance="48ffc8")
    case("unknown", init="89f8")
    case("unknown", init="31c0 4889442408 c644240901 488b442408")
    # Each addend fits alone. The first observed address is already
    # the return slot, including after a reload of the initializer.
    case("unknown", init="b802000000 4889442408 488b442408", before="48ffc0", advance="")
    case("unknown", before="4883c002 48ffc0", advance="")

    data, starts = program(bodies)
    append_unwind(data, ["01040100 04820000", "01040100 04220000"]*len(expected))
    queries = []
    for start, leaf, (length, _) in zip(starts[::2], starts[1::2], expected):
        pc = start + length + 5
        struct.pack_into("<i", data, 0x200 + pc - 0x1004, leaf-pc)
        queries.extend([f"origin {pc:x},xmm1.f32", f"explain {start:x}"])
    path.write_bytes(data)
    rows = session(exe, path, *queries, *reversed(queries))
    assert rows[:len(queries)] == rows[len(queries):][::-1], rows
    for i, (_, status) in enumerate(expected):
        direct, brief = rows[2*i:2*i+2]
        assert ("unresolved" in direct["scope"]) == (status == "unknown"), (i, direct)
        assert ("assumes local array bounds" in direct["scope"]) == (status == "conditional"), (i, direct)
        assert ("[if in bounds]" in str(direct["lines"])) == (status == "conditional"), (i, direct)
        assert "assumes local array bounds" not in brief["scope"], (i, brief)
        if status != "unknown":
            assert [line["rva"] for line in direct["lines"]] == [starts[2*i] + expected[i][0]-3], direct


def saved_origin_cases(exe, path, bodies, expected, unwind):
    from test_sys_core_abi import append_unwind
    from test_sys_core_dataflow import program

    data, starts = program(bodies)
    append_unwind(data, unwind*len(expected))
    queries = []
    for start, leaf, (length, _, _) in zip(starts[::2], starts[1::2], expected):
        pc = start + length + 5
        struct.pack_into("<i", data, 0x200 + pc - 0x1004, leaf-pc)
        queries.extend([f"origin {pc:x},rbx", f"explain {start:x}"])
    path.write_bytes(data)
    rows = session(exe, path, *queries, *reversed(queries))
    assert rows[:len(queries)] == rows[len(queries):][::-1], rows
    for i, (length, safe, array) in enumerate(expected):
        direct, brief = rows[2*i:2*i+2]
        if safe == "split":
            call = starts[2*i]+length
            assert "unresolved" in direct["scope"], direct
            assert [line["rva"] for line in direct["lines"]] == [call-5, call], direct
            assert "assumes local array bounds" not in str((direct, brief)), (i, direct)
            continue
        assert ("unresolved" not in direct["scope"]) == safe, (i, direct)
        assert ("assumes local array bounds" in direct["scope"]) == array, (i, direct)
        assert ("[if in bounds]" in str(direct["lines"])) == array, (i, direct)
        assert "assumes local array bounds" not in brief["scope"], (i, brief)
        assert direct["lines"][0]["rva"] == starts[2*i]+length-(5 if safe else 0), (i, direct)


def pointer_callers(exe, path):
    # Both frames push two nonvolatile registers. MOV captures the
    # earlier RSP, so the second PUSH contributes to the final bias.
    for head, info, bias in (
            ("55 4889e5 53 4883ec28", "01090405 0942 0530 0403 0150", 48),
            ("55 53 4883ec28 488d6c2420", "010b0425 0b03 0642 0230 0150", 32)):
        bodies, expected = [], []
        def case(dest, safe, before=""):
            prefix = bytes.fromhex(head + before + " 85d2 7402 9090 488d4d")
            prefix += struct.pack("b", dest-bias) + bytes.fromhex("bb17000000")
            expected.append((len(prefix), safe, False))
            bodies.extend([prefix + bytes.fromhex("e800000000 4883c428 5b 5d c3"),
                           bytes.fromhex("53 4883ec20 31db 48894c2430 488901 4883c420 5b c3")])

        for disp in (32, 33, 40, 48, 56, 63, 64, 88, 89):
            case(disp, disp in (32, 64, 88))
        # One-byte clobber, definite return-slot address, or unknown RSP.
        for update in ("40b501", f"488d6c24{bias+24:02x}", "4829cc"):
            case(32, False, update)
        saved_origin_cases(exe, path, bodies, expected, [info, "01050200 0532 0130"])


def joined_caller_fields(exe, path):
    from test_sys_core_abi import append_unwind
    from test_sys_core_dataflow import program

    bodies, expected = [], []
    def case(op, valid, *, dest=0x30, caller="", array=False, spill="48890c24"):
        prefix = bytes.fromhex("4883ec48 488d4c24") + bytes([dest]) + bytes.fromhex(caller + " bb15000000")
        helper = bytes.fromhex("53 4883ec20 31db " + spill + op + " 4883c420 5b c3")
        expected.append((len(prefix), valid, array))
        bodies.extend([prefix + bytes.fromhex("e800000000 4883c448 c3"), helper])

    # The same argument supplies a runtime-counted array and the
    # helper saves a nonvolatile. A pointer spill overlapping either
    # edge of the read domain must block the conditional result.
    array = "31c0 4c8b14c1 4c8914c1 48ffc0 4839d0 72f0"
    case(array, True, array=True)
    case(array, True, caller="48894c2428", array=True)
    case(array, False, caller="48894c2429")
    case(array, False, caller="ba04000000")
    case(array, True, caller="ba03000000")

    # On each arm R10 points at a different numeric field. An exact
    # pointer or just one byte of a pointer on either arm isn't numeric.
    join = "4c8d5108 85d2 7403 4989ca 458b12 43890491"
    case(join, True)
    for at in (0x29, 0x30, 0x31, 0x38, 0x3b):
        case(join, False, caller=f"48894c24{at:02x}")
    # An ordinary object store must not erase an unrelated private
    # spill. It cannot excuse even a partial explicit overwrite.
    replay = "418900 4c8b1424 418902"
    case(replay, True)
    case(replay, False, dest=0x46)
    case(replay, False, spill="48890c24 c644240101")
    case(replay, False, caller="4c8d4424d7")
    case(replay, False, caller="4c8d4424f0")

    # NEG and DEC count down modulo 2**32. A safe first access on
    # a forced self edge cannot justify an out-of-frame second one.
    loop = bytes.fromhex("418842ff 49ffca ffca 39d1")
    def reverse(pointer):
        head = bytes.fromhex(pointer + " 31c0 89d1 29c1 83e107 f7d9 31d2")
        return (head + loop + struct.pack("Bb", 0x75, -len(loop)-2)).hex()
    for count in (1, 2, 3, 7):
        init = f"ba{count:02x}000000"
        case(reverse("4c8d1411"), count <= 2, dest=0x46, caller=init)
        case(reverse("4c8d5101"), count == 1, dest=0, caller=init)
    case(reverse("4c8d5101"), False, dest=0)

    # A borrow, a boolean and a predecessor choice each give {1,2}.
    # Both writes fit at 0x46. At 0x47 only one alternative is safe.
    for setup, unsafe in (("bd02000000 83dd00 89ea", False),
                          ("31c0 4183f905 0f92c0 ba02000000 29c2", False),
                          ("ba01000000 4585c9 7405 ba02000000", "split")):
        case(reverse("4c8d1411"), True, dest=0x46, caller=setup)
        case(reverse("4c8d1411"), unsafe, dest=0x47, caller=setup)
    for setup in ("b202 80da00", "0f92c0 ba02000000 29c2",
                  "ba02000000 83da00 89fa", "ba00000000 83da00"):
        case(reverse("4c8d1411"), False, dest=0x46, caller=setup)

    saved_origin_cases(exe, path, bodies, expected, ["01040100 04820000", "01050200 0532 0130"])

    # A nested LEA operand can use the same in-function integer proof.
    # It does not inherit bounds assumptions from its outer query.
    for dest in (0x46, 0x47):
        setup = bytes.fromhex(f"4883ec48 488d4c24{dest:02x} bd02000000 83dd00 89ea bb17000000")
        callee = bytes.fromhex("53 4883ec20 31db " + reverse("4c8d1411") + " 4883c420 5b c3")
        tail = bytes.fromhex("31c0 488d0403 4883c448 c3")
        data, (start, leaf) = program([setup + bytes.fromhex("e800000000") + tail, callee])
        append_unwind(data, ["01040100 04820000", "01050200 0532 0130"])
        pc = start + len(setup) + 5
        struct.pack_into("<i", data, 0x200 + pc - 0x1004, leaf-pc)
        path.write_bytes(data)
        answer, = session(exe, path, f"origin {pc+6:x},rax 128 0 {start:x}")
        safe = dest == 0x46
        assert [row["rva"] for row in answer["lines"]] == [pc+2, pc-(10 if safe else 5), pc], answer
        assert ("unresolved" not in answer["scope"]) == safe, answer
        assert "assumes local array bounds" not in answer["scope"], answer


def carried_limits(exe, path):
    from test_native_call_inputs import add_crt_import, append_unwind
    from test_sys_core_dataflow import program

    def case(prior, valid, *, mask="83e703", before="", after="", count="4189f8", dest=0x35,
             import_name="", delay=False, loop="", restore=False, twin=False, fixed=False):
        # Before passing EDI in R8D, cross a real CALL and a join. The
        # second helper writes R8D bytes or repeats a fixed dword store.
        start = bytes.fromhex("53 57 4883ec38 " + mask + before)
        middle = bytes.fromhex(after + " 85f6 7401 90 488d5424" + f"{dest:02x} " + count + " bb17000000")
        invoke = bytes.fromhex("e800000000")
        caller = start + invoke + middle + invoke
        use = len(caller)
        if loop:
            caller += bytes.fromhex("85f6 75") + struct.pack("b", -len(middle)-9)
        caller += bytes.fromhex("4889d8 4883c438 5f 5b c3")
        stores = "c70200000000 ffc0 83f803 72f3" if fixed else "4439c0 7308 c6040200 ffc0 ebf3"
        helper = bytes.fromhex(("57 " if restore else "") + "53 31db 31c0 " + stores
                               + loop + " 5b " + ("5f " if restore else "") + "c3")
        prev = bytes.fromhex(prior)
        bodies = [caller, prev, helper, bytes.fromhex("ff2500000000")]
        unwind = ["01060300 0662 0270 0130 0000", "01010100 01700000" if prev[0] == 0x57 else "01000000",
                  "01020200 0230 0170" if restore else "01010100 01300000", "01000000"]
        if twin:
            other = bytearray(caller)
            other[len(start)-1] = 0xf8 if valid else 0x30
            bodies.append(other)
            unwind.append(unwind[0])
        data, (a, b, c, thunk, *others) = program(bodies)
        for entry in [a, *others]:
            for end, target in ((entry+len(start)+5, b), (entry+use, c)):
                struct.pack_into("<i", data, 0x200 + end-0x1004, target-end)
        append_unwind(data, unwind)
        if import_name:
            jump = b + prev.index(bytes.fromhex("0f85"))
            struct.pack_into("<i", data, 0x200 + jump-0x1000+2, thunk-jump-6)
            struct.pack_into("<i", data, 0x200 + thunk-0x1000+2, 0x2160-thunk-6)
            add_crt_import(data, "msvcrt.dll", import_name, delayed=delay)
        path.write_bytes(data)
        query = f"origin {a+use:x},rbx 128 0 {a:x}"
        other = f"origin {others[0]+use:x},rbx" if twin else f"function-asm {b:x}"
        cold, view, alternate, warm = session(exe, path, query, "explain 1000 128", other, query)
        if twin:
            assert ("mov ebx, 0x17" in text(alternate)) != valid, (cold, alternate)
        if twin or import_name:
            # The first callee has two distinct roles in one session.
            # Only the count witness may use a checked imported tail.
            public = f"origin {a+len(start)+5:x},rdi 128 0 {a:x}"
            seen, first = session(exe, path, public, query)
            second, later = session(exe, path, query, public)
            assert seen == later and first == second == cold, (seen, later, first, second)
            assert ("assumes Win64 callee-save" in seen["scope"]) == bool(import_name), seen
        assert cold == warm and ("mov ebx, 0x17" in text(cold)) == valid, (prior, cold, valid)
        assert "rax=rbx" in "\n".join(text(view)), view
        if valid:
            assert "assumes Win64 callee-save" in cold["scope"] and "unresolved" not in cold["scope"], cold
        else:
            assert any(row["rva"] == a+use-5 for row in cold["lines"]), cold

    case("c3", True)
    case("c3", False, dest=0x36)
    # An unused argument crosses a CALL after a long dependence chain.
    # Solving that chain first would exhaust the ordinary slot proof.
    # The byte at +0x38 belongs to saved RDI in the caller.
    for dest in (0x34, 0x35):
        case("c3", dest == 0x34, dest=dest, mask="01f7"*512, fixed=True)
    case("c3", False, mask="85f6 7405 83e703 eb04 4080e703")
    case("c3", False, after="85ff74034889cc")
    case("c3", False, count="4189f8 4183c002")
    case("85c9 7402 31ff c3", False)
    case("40b704 c3", False)
    case("c20800", False)
    case("57 31ff 5f c3", True)
    case("57 31ff 893c24 5f c3", False)
    # S-16 is the previous helper's saved RDI. A one-byte overlap
    # kills the identity, as does any unknown write through RCX.
    for pointer, safe in (("488d4c2430", True), ("488d4c24f0", False), ("488d4c24ed", False), ("", False)):
        case("57 31ff c70106000000 5f c3", safe, before=pointer)
    # An untouched register is insufficient when the first helper
    # writes its return address. Reuse the same body in both orders.
    for target, valid in (("f8", False), ("30", True)):
        case("c70106000000 c3", valid, before="488d4c24" + target, twin=True)
    for saved in (True, False):
        case("c3", saved, loop="bf07000000", restore=saved)
    # A conditional tail needs an ordinary import binding. Its own
    # outgoing edge must preserve RDI even when the local RET does.
    tail = "85d2 0f8500000000"
    case(tail + " c3", True, import_name="sqrt")
    case(tail + " c3", False, import_name="sqrt", delay=True)
    case(tail + " c3", False, import_name="_setjmp")
    case("4889f8 31ff " + tail + " 4889c7 c3", False, import_name="sqrt")


def stacked_limit(exe, path):
    # The fifth argument is compared in-place. A loop may narrow the
    # index only while the exact four bytes survive every iteration.
    bodies, expected = [], []
    def case(n, safe, *, caller="", before="", after="", compare="39442450", skip=0x7e, dest=0x38,
             carry="", copy="4c89f1", repeat=False):
        start = bytes.fromhex("4883ec48 " + carry)
        header = len(start)
        start += bytes.fromhex("c7442420") + struct.pack("<I", n)
        address = copy if carry else f"488d4c24{dest:02x}"
        start += bytes.fromhex(caller + address + " bb17000000")
        prefix = bytes.fromhex("53 4883ec20 31db 31c0 " + before + " eb00")
        test = bytes.fromhex(compare)
        body = bytes.fromhex("4863d0 ffc0 891491 " + after + " 4585c0")
        leaf = prefix + test + struct.pack("Bb", skip, len(body)+2) + body
        leaf += struct.pack("Bb", 0x75, -len(test)-len(body)-4) + bytes.fromhex("4883c420 5b c3")
        call = start + bytes.fromhex("e800000000")
        if repeat:
            call += bytes.fromhex("4585c9 75") + struct.pack("b", header-len(call)-5)
            call += bytes.fromhex("4585d2 75") + struct.pack("b", 4-len(call)-5)
        bodies.extend([call + bytes.fromhex("4883c448 c3"), leaf])
        expected.append((len(start), safe, False))

    case(4, True)
    case(4, True, compare="3b442450", skip=0x7d)
    case(5, False)
    case(4, False, dest=0x39)
    case(4, False, dest=0x21)
    case(4, False, caller="c644242301")
    case(4, False, before="c644245301")
    case(4, False, after="c644245301")
    case(4, True, after="c644245401")
    case(4, False, compare="6639442450")
    case(4, False, compare="6539442450")
    case(4, False, compare="39442451")
    saved_origin_cases(exe, path, bodies, expected, ["01040100 04820000", "01050200 0532 0130"])

    # Only the outer loop resets R14. Repeated calls in the inner
    # loop can reuse the address while the complete callee leaves it
    # untouched. Recover it at the copy, even if it changes before CALL.
    bodies.clear()
    expected.clear()
    local = "4c8d742438"
    past = "4c8d742439"
    split = "85d2 7401 90"
    case(4, True, carry=local, repeat=True)
    case(5, False, carry=local, repeat=True)
    case(4, False, carry=local, repeat=True, copy="4489f1")
    case(4, False, carry=local, repeat=True, before="4531f6")
    case(4, False, carry=local, repeat=True, copy="4c89f1" + past)
    case(4, False, carry=past + split, copy="4c89f1" + local)
    case(4, True, carry=local + split, copy="4c89f1" + past)
    saved_origin_cases(exe, path, bodies, expected, ["01040100 04820000", "01050200 0532 0130"])


def counted_fields(exe, path):
    # RCX points at four elements followed by a zero-initialized
    # length. Each helper walks a prefix, appends one element when
    # the length allows it and leaves the count in the last cell.
    bodies, expected = [], []
    def case(safe, *, stride=8, before="", caller="", extra="", initialize=0,
             capacity=4, count=None, step=None, guard=True, last=None,
             end="", late="", copy="4189d2", add=1, write="66458953",
             cursor="4d89d9", indexed=False, reverse=False, pretest=False):
        size = capacity*stride
        n = count if count is not None else capacity+1
        begin = bytes.fromhex("5753 4883ec58") + bytes.fromhex(before) + bytes.fromhex("488d7c2428")
        fill = "f348ab" if stride == 8 else "f3ab"
        prefix = (begin + b"\xb9"+struct.pack("<I", n)+b"\xb8"+struct.pack("<I", initialize)
                  + bytes.fromhex(fill + caller + " 488d4c2428 bb2a000000"))
        head = bytes.fromhex("53 31db 4989cb")
        load = bytes.fromhex("410fb753") + bytes([size])
        if indexed:
            setup = bytes.fromhex("4531c9")
            access = "4b8b04cb 4b8904cb" if stride == 8 else "438b048b 4389048b"
            test, jump = "4939d1", 0x72
        else:
            setup = bytes.fromhex(cursor + end + ("4d8d04d3" if stride == 8 else "4d8d0493") + late)
            access = "498b01 498901" if stride == 8 else "418b01 418901"
            test, jump = ("4d39c8" if reverse else "4d39c1"), 0x75
        advance = step if step is not None else (1 if indexed else stride)
        lap = bytes.fromhex(access + extra + " 4983c1") + bytes([advance]) + bytes.fromhex(test)
        walk = setup + lap + struct.pack("Bb", jump, -len(lap)-2)
        if pretest:
            walk = setup + bytes([0xeb, len(lap)-3]) + walk[len(setup):]
        elif guard:
            walk = bytes.fromhex("85d274") + bytes([len(walk)]) + walk
        store = ("498904d3" if stride == 8 else "41890493")
        updates = bytes.fromhex(store + "4183c2") + bytes([add]) + bytes.fromhex(write) + bytes([size])
        bound = capacity if last is None else last
        update = bytes.fromhex(copy + " 6683fa") + bytes([bound,0x74,len(updates)]) + updates
        span = load + walk + update
        helper = head + bytes.fromhex("4585c0 74") + bytes([len(span)]) + span + bytes.fromhex("5b c3")
        bodies.extend((prefix + bytes.fromhex("e800000000 4883c458 5b5f c3"), helper))
        expected.append((len(prefix), safe, safe))

    for stride in (4, 8):
        case(True, stride=stride)
        case(True, stride=stride, indexed=True)
        case(True, stride=stride, reverse=True)
        case(True, stride=stride, pretest=True)
        # Post-test equality needs a positive aligned limit. A
        # different stride may step over the end forever.
        case(False, stride=stride, step=2*stride)
        case(False, stride=stride, guard=False)
        case(False, stride=stride, last=5)
    case(True, before="fdfc")
    case(False, before="fd", caller="fc")
    case(False, count=7)
    case(False, initialize=1)
    case(False, caller="c644244901")
    case(False, caller="48897c2441")
    # Changing a bound, the original base, or a saved field
    # invalidates earlier facts. No unguarded count can wrap.
    case(False, late="4983c008")
    case(False, end="4983c308")
    case(False, extra="4983c108")
    case(False, extra="4983c008")
    case(False, extra="41c6432100")
    case(False, copy="4189d2 31d2")
    case(False, copy="4189d2 4181ca00010000")
    case(False, add=2)
    case(False, write="458953")
    case(False, cursor="4589d9")
    saved_origin_cases(exe, path, bodies, expected, ["01060300 06a2 0230 0170 0000", "01010100 01300000"])


def caller_write_ranges(exe, path):
    from test_sys_core_abi import framed_elf
    from test_sys_core_dataflow import program

    # The same callee is invoked with different actual destinations.
    # Neither the untouched-register mask nor the first safe caller
    # can certify all later invocations.
    def verify(helper, entries):
        callers = []
        for prefix, _, _ in entries:
            code = bytes.fromhex("4883ec38 " + prefix + " 41b823000000 0f57c9")
            callers.append(code + bytes.fromhex("e800000000 4883c438 c3"))
        callee = bytes.fromhex(helper)
        _, starts = program(callers + [callee])
        commands, expected = [], []
        for i, (caller, (_, known, assumed)) in enumerate(zip(callers, entries)):
            after = starts[i] + len(caller) - 5
            callers[i] = caller[:-9] + struct.pack("<i", starts[-1] - after) + caller[-5:]
            for reg in ("r8", "xmm1.f32", "xmm1.f64"):
                commands.append(f"origin {after:x},{reg}")
                expected.append((known, assumed, after - (14 if reg == "r8" else 8)))
        bodies = callers + [callee]
        assert starts[-1] + len(callee) <= 0x1200
        data = program(bodies)[0] if path.suffix == ".dll" else framed_elf(dict(zip(starts, bodies)))
        path.write_bytes(data)
        answers = session(exe, path, *commands, *commands[::-1])
        assert answers[:len(commands)] == answers[len(commands):][::-1], answers
        for command, answer, (known, assumed, producer) in zip(commands, answers, expected):
            assert ("unresolved" not in answer["scope"]) == known, (helper, command, answer)
            assert ("assuming normal return" in answer["scope"]) == assumed, (helper, command, answer)
            if known:
                assert [row["rva"] for row in answer["lines"]] == [producer], (command, answer)

    good, bad = "488d4c2430", "488d4c2438"
    direct = "488911 c3"
    split = "85d2 7401 c3 "
    for helper, safe in ((direct, True), (split + direct, True),
                         (split + "90"*200 + direct, True),
                         ("4883ec28 85d2 7403 488911 4883c428 c3", True),
                         ("4989cb 85d2 7403 4989cb 498913 c3", True),
                         ("4989cb 85d2 7404 4983c308 498913 c3", False)):
        conditional = helper != direct
        verify(helper, [(good, safe, False), ("488d4c2434", False, False), (bad, False, False),
                        ("488d4c24f8", False, False), ("", conditional, conditional),
                        (bad + "48894c2418 488b4c2418", False, False),
                        (bad + "66480f6ec1 66480f7ec1", False, False),
                        (bad + "51 59", False, False)])
    for helper in ("48895500 c3", split + "48895500 c3"):
        verify(helper, [("488d6c2430", True, False), ("488d6c2438", False, False),
                        ("", False, False)])
    # Caller spills carry only their own bytes. A full reload can
    # re-establish the actual destination. A torn copy cannot.
    save, restore = "48894c2418 ", "488b4c2418 "
    for helper in (direct, split + direct):
        verify(helper, [(good + save + "31c9 " + restore, True, False),
                        (good + save + "c644241700 " + restore, True, False),
                        (good + save + "c644241f00 " + restore, False, False),
                        (good + save + "c644241f00 " + bad + save + restore, False, False),
                        (bad + save + good + save + restore, True, False),
                        (bad + save + "488b4c2419", False, False)])
    # Missing evidence on either predecessor must not become a known
    # pointer. Both predecessors assigning the same address can agree.
    verify(split + direct, [(a + save + "85d2 740a " + b + save + restore, a == b == good, False)
                            for a in (good, bad) for b in (good, bad)])
    # Recover a destination on each caller predecessor. A single arm
    # pointing at a return address invalidates the all-path proof.
    verify(split + direct, [(a + "85d2 7405" + b, a == b == good, False)
                            for a in (good, bad) for b in (good, bad)])

    # A bound belongs to one call, even if several callers share
    # the same branch and the same saved-register proof. Exercise both
    # register and stack counts and both query orders.
    count = "ba01000000 "
    many = "ba02000000 "
    verify("83fa02 7203 488911 c3",
           [(bad + count, True, False), (bad + many, False, False),
            (good + many, True, False), (bad, False, False)])
    loop = "31c0 39c2 7e0b 4c63d8 ffc0 4a8914d9 ebf1 c3"
    verify(loop, [(good + count, True, False), (good + many, False, False),
                  (bad + count, False, False), (bad + "31d2", True, False)])
    once = "c7442420 01000000 "
    twice = "c7442420 02000000 "
    verify("8b542428 " + loop,
           [(good + once, True, False), (good + twice, False, False),
            (good + twice + once, True, False), (good + once + "c644242101", False, False),
            (bad + once, False, False)])
    # A pointer formed before a guard can use the guard only while
    # its original counter and base agree at that edge. The source can
    # change after the guard without changing the captured pointer.
    # EDX is masked before sign extension. R10D carries a stack count.
    four, five = "c7442420 04000000", "c7442420 05000000"
    def guarded(setup="4c63da 4a8d0459 4531db", mask="83e207", alter="", cmp="4439d2", late=""):
        store = bytes.fromhex(late + " 668910")
        before = bytes.fromhex("448b542428 " + mask + setup + alter + cmp)
        return (before + bytes((0x73, len(store))) + store + b"\xc3").hex()

    for helper in (guarded(), guarded(setup="488d0451"), guarded(late="ffc2")):
        verify(helper, [(good + four, True, False), (good + five, False, False),
                        (good + five + four, True, False), (good + four + "c644242101", False, False)])
    for helper in (guarded(alter="31d2"), guarded(alter="41ffc2"), guarded(alter="83c2fc"),
                   guarded(alter="4883e904"), guarded(alter="83c2fc", cmp="80fa04"),
                   guarded(mask="81e207010000", cmp="80fa04")):
        verify(helper, [(good + four, False, False)])
    # A qualified external object write may coexist with an unescaped
    # outgoing pointer. Direct aliases of the argument, bytes overlapping
    # its end and copies of a return address cannot.
    outgoing = "48894c2420 "
    verify(split + "488911 488b442428 488910 c3",
           [(good + outgoing + "4889d1", True, True),
            (bad + outgoing + "4889d1", False, False),
            (good + outgoing + "488d4c2420 488d542438", False, False),
            (bad + outgoing + "488d4c2420 488d542430", True, False),
            (good + outgoing + "488d4c2427", False, False)])
    # Incoming home space exists only on Win64 and excludes the return
    # address. All eight bytes of the access must be inside it.
    win = path.suffix == ".dll"
    verify(direct, [("488d4c24" + f"{off:02x}", win and 64 <= off <= 88, False)
                    for off in (56, 60, 63, 64, 88, 89, 96)])


def restored_registers(exe, path):
    from test_sys_core_abi import append_unwind, framed_elf
    from test_sys_core_dataflow import program

    win = path.suffix == ".dll"

    def verify(helper, restored, vector=False, unwind="", assumes=False, bounds=False):
        move = bytes.fromhex("0f57f6" if vector else "4889cb" if win else "4889fb")
        copy = bytes.fromhex("0f28c6 c3" if vector else "4889d8 c3")
        caller = move + bytes.fromhex("e8 38000000") + copy
        body = bytes.fromhex(helper)
        if win:
            data, starts = program([caller.ljust(64, b"\xcc"), body])
            assert starts == [0x1000, 0x1040]
            if unwind:
                append_unwind(data, ["01000000", unwind])
        else:
            data = framed_elf({0x1000: caller, 0x1040: body})
        path.write_bytes(data)
        reg, result = ("xmm6.f32", "xmm0.f32") if vector else ("rbx", "rax")
        query = f"origin 1008,{reg}"
        direct, via, _, again = session(exe, path, query, f"origin 100b,{result}",
                                         "function-asm 1040 16", query, compact=vector)
        assert direct == again, (direct, again)
        source = 0x1000 if restored else 0x1003
        assert [r["rva"] for r in direct["lines"]] == [source], (helper, direct)
        assert [r["rva"] for r in via["lines"]] == [0x1008, source], (helper, via)
        assert ("callee-save" in direct["scope"]) == assumes, direct
        assert ("assumes local array bounds" in direct["scope"]) == bounds, direct
        for answer in (direct, via):
            assert [r["rva"] for r in answer["lines"] if "[if in bounds]" in r["text"]] == (
                [source] if bounds else []), (helper, answer)
        assert ("unresolved" in direct["scope"]) != restored, direct

    branches = "85d2 7401 90 " * 28
    verify("53 31db " + branches + "5b c3", True)
    verify("53 31db 85d2 7404 ffca 75fc 5b c3", True)
    verify("53 31db 85d2 7404 c6042400 5b c3", False)
    verify("53 31db 85d2 7401 50 5b c3", False)  # Join disagrees on depth.
    verify("53 31db 85d2 7401 90 5b 5b c3", False)
    verify("53 31db 85d2 7401 90 5b c20800", False)
    verify("4889d8 31db 85d2 7401 90 4889c3 c3", True)
    verify("4889d8 31db 85d2 7402 b401 4889c3 c3", False)
    # Different copies on disjoint returns, followed by a broken second exit.
    verify("85d2 7405 53 31db 5b c3 4889d8 31db 4889c3 c3", True)
    verify("85d2 7405 53 31db 5b c3 31db c3", False)
    uncertain = "53 31db 85d2 7402 8801 5b c3"
    verify(uncertain, False)
    if not win:
        return
    # Only a matching UWOP_PUSH_NONVOL can justify the explicit ABI
    # qualification through the unknown pointer. Never upgrade a clobber.
    info = "01010100 01300000"
    verify(uncertain, True, unwind=info, assumes=True)
    verify(uncertain, False, unwind="01010100 01500000")
    verify("53 31db 85d2 7405 8801 880424 5b c3", False, unwind=info)
    verify("53 31db 85d2 7407 488d0c24 8801 90 5b c3", False, unwind=info)
    verify("53 31db 85d2 7405 8801 4889e1 5b c3", False, unwind=info)
    # PUSH RAX can allocate exactly one word, but cannot stand for a
    # larger frame. A known write to the save still kills its identity.
    small = "01020200 0202 0130"
    push = "53 50 31db 85d2 7402 8801 "
    pop = "4883c408 5b c3"
    verify(push + pop, True, unwind=small, assumes=True)
    verify(push + pop, False, unwind="01020200 0212 0130")
    verify(push + "c644240800 " + pop, False, unwind=small)
    verify(push + "488d542408 " + pop, False, unwind=small)
    verify(push + "4889e2 4883c208 " + pop, False, unwind=small)
    verify(push + pop, False, unwind="01030200 0202 0130")

    # The range of an unbounded array index reaches the saves and the
    # return address. Preserve the ABI qualification only when its base
    # lies in a verified local allocation and every RET restores RBX.
    local = "01050200 0532 0130"
    setup = "53 4883ec20 "
    index = "31db 85d2 7407 0fb7c2 66ff0444 "
    release = "4883c420 5b c3"
    verify(setup + index + release, True, unwind=local, assumes=True)
    verify(setup + index + release, False)
    verify(setup + index + "88442420 " + release, False, unwind=local)
    verify(setup + index + "88442428 " + release, False, unwind=local)
    verify(setup + index + "4883c420 58 c3", False, unwind=local)
    verify(setup + "31db 85d2 7408 0fb7c2 66ff444420 " + release, False, unwind=local)
    # A walking pointer needs a terminating bound. A stride missing its
    # endpoint, an unrelated condition or an overlong count cannot hide
    # an overwrite of the original save.
    walking = setup + "31db 488d0424 "
    update = "4883c002 668950fe "
    for endpoint, valid in (("10", True), ("11", False), ("24", False)):
        loop = "488d5424" + endpoint + " " + update + "4839d0 75f3 "
        verify(walking + loop + release, valid, unwind=local, assumes=valid)
    verify(walking + update + "85d2 75f4 " + release, False, unwind=local)
    for count, valid in (("41b808000000 ", True), ("41b811000000 ", False), ("", False)):
        loop = count + "31c9 " + update + "ffc1 4439c1 7cf1 "
        verify(walking + loop + release, valid, unwind=local, assumes=valid)
    # A conditional write and a shared latch can live in separate
    # blocks. The next iteration still requires exactly one update.
    for cap, valid in (("0c", True), ("0d", False), ("24", False)):
        loop = "31c9 85d2 7402 8810 4883c004 83c104 83f9" + cap + " 75ee "
        verify(walking + loop + release, valid, unwind=local, assumes=valid)
        # Re-enter through the preheader, which reinitializes both
        # the data pointer and its independent loop counter.
        verify(walking + loop + "ffcf 75e4 " + release, valid, unwind=local, assumes=valid)
    bypass = "31c9 85d2 7406 8810 4883c004 83c104 83f90c 75ee "
    verify(walking + bypass + release, False, unwind=local)
    # Loading a sentinel from the next cell gives a data-dependent
    # exit. Its upper bound is a separate, visible assumption.
    def scan(load="8b4804", compare="39d1", prefix=walking):
        return prefix + "c70000000000 " + load + " 4883c004 " + compare + " 7def " + release

    verify(scan(), True, unwind=local, assumes=True, bounds=True)
    verify(scan(load="8b4808"), False, unwind=local)
    verify(scan(compare="39c9"), False, unwind=local)
    verify(scan(prefix=walking + "ba00000080 "), False, unwind=local)
    verify(scan(prefix=setup + "31db 488d44241c "), False, unwind=local)
    # A nested cursor advances by one row and uses a bounded subscript
    # within the row. Later loads use a spilled pointer to the same
    # array. Reading it must not hide a torn pointer or another root.
    def matrix(size=4, *, adjust=0, spill="48890424", init="", count=2,
               step=2, compare="4139d2", read="", reload="4c8b1c24", index=None,
               before="", after=""):
        store, load = {
            1: ("41881c08", "410fb60c03"),
            2: ("6641891c48", "410fb70c03"),
            4: ("41891c88", "418b0c03"),
            8: ("49891cc8", "498b0c03"),
        }[size]
        root = 64 - 4*size + adjust
        def repeat(body):
            return body + " 75" + f"{254-len(bytes.fromhex(body)):02x}"
        inner = repeat(store + f" 4883c101 4883f9{count:02x}")
        row = repeat("31c9 " + inner + read + f" 4983c0{2*size:02x} 4183c2{step:02x} " + compare)
        index = index or f"89d0 486bc0{size:02x}"
        return ("53 4883ec40 " + before + f" 31db 488d4424{root:02x} " + spill +
                " 4989c0 " + init + " 4531d2 " + row + " " + reload + " " + index +
                " " + load + " 418909 4d8b09 418909 " + after + " 4883c440 5b c3")

    frame = "01050200 0572 0130"
    # The left arm depends on the callee's local array staying in bounds.
    # The right arm and the shared copy after the join do not. The marker
    # is part of the answer even when a client discards scope or paginates.
    caller = bytes.fromhex("85c9 740a 4889cb e834000000 eb03 4889d3 4889d8 c3")
    data, _ = program([caller.ljust(64, b"\xcc"), bytes.fromhex(matrix())])
    append_unwind(data, ["01000000", frame])
    path.write_bytes(data)
    query = "origin 1011,rbx"
    for compact in (False, True):
        direct, first, second, copy, brief, warm = session(
            exe, path, query, query+" 1", "next", "origin 1014,rax",
            "explain 1000", query, compact=compact)
        assert direct["lines"] == first["lines"] + second["lines"] == warm["lines"], direct
        assert "assumes local array bounds" in direct["scope"], direct
        for answer in (first, second, copy):
            if compact:
                assert answer.get("scope_ref") == "prev", answer
            else:
                assert answer["scope"] == direct["scope"], answer
        for answer in (direct, copy):
            assert [r["rva"] for r in answer["lines"] if "[if in bounds]" in r["text"]] == [0x1004], answer
            assert any(r["rva"] == 0x100e for r in answer["lines"]), answer
        assert "[if in bounds]" not in str(brief), brief
    # Folding a trivial phi must not erase the guarded path. The entry
    # and the one physical MOV still appear only once.
    caller = bytes.fromhex("4889cb 85c9 7405 e834000000 4889d8 c3")
    data, _ = program([caller.ljust(64, b"\xcc"), bytes.fromhex(matrix())])
    append_unwind(data, ["01000000", frame])
    path.write_bytes(data)
    folded, = session(exe, path, "origin 100c,rbx")
    assert [r["rva"] for r in folded["lines"]] == [0x1000], folded
    assert folded["lines"][0]["text"].count("[if in bounds]") == 1, folded
    for arm in ("7406 488b4308 eb09 e82d000000 488b4310",
                "740b e833000000 488b4308 eb04 488b4310"):
        caller = bytes.fromhex("4889cb 4585c0 " + arm + " c3")
        data, _ = program([caller.ljust(64, b"\xcc"), bytes.fromhex(matrix())])
        append_unwind(data, ["01000000", frame])
        path.write_bytes(data)
        joined, = session(exe, path, "origin 1017,rax")
        # Both display orders use the same base. Dropping the second
        # copy must preserve its condition on the shared input row.
        assert [row["rva"] for row in joined["lines"] if "[if in bounds]" in row["text"]] == [0x1000], joined
        assert sum("base from +0x1000" in row for row in text(joined)) == 2, joined
    for size in (1, 2, 4, 8):
        verify(matrix(size), True, unwind=frame, assumes=True, bounds=True)
        verify(matrix(size, adjust=1), False, unwind=frame)
        verify(matrix(size, count=3), False, unwind=frame)
    # A shared cursor keeps its write constraint when a second read
    # succeeds or fails. The load into EAX is overwritten after the loop.
    for read in ("418b00", "438b0458", "418b00 438b0458", "438b0458 418b00"):
        verify(matrix(read=read), True, unwind=frame, assumes=True, bounds=True)
        verify(matrix(read=read, step=1), False, unwind=frame)
    # Reversing the latch operands keeps the paired facts. A narrowed
    # comparison or an extra unknown step cannot reuse that witness.
    verify(matrix(compare="4439d2", init="8d1409"), True, unwind=frame, assumes=True, bounds=True)
    for args in (
        dict(compare="4439d2", init="8d540901"),
        dict(compare="664139d2"),
        dict(compare="4939d2"),
        dict(compare="4439d2", init="8d1409", read="4585c9 7404 4183c201"),
        dict(compare="4539d2"),             # same register
        dict(init="ba77000000"),           # explicit excessive count
        dict(init="8d540901"),             # odd bound, even step
        dict(spill="48890424 c644240101"),
        dict(spill="4889442430", reload="4c8b5c2430"),
        dict(init="4c89442430"),            # pointer in the read region
        dict(index="89d0 486bc0fc"),        # negative scale
        dict(index="b804000000 486bc004"),
        dict(index="0fb6c2 486bc004"),      # finite but oversized
        dict(index="48c7c0fcffffff"),
    ):
        verify(matrix(**args), False, unwind=frame)
    # The save area may start inside the frame rather than at its end.
    for adjust, valid in ((-16, True), (0, False)):
        verify(matrix(adjust=adjust, before="0f29742430", after="0f28742430"), valid,
               unwind="010a0400 0a68 0300 0572 0130", assumes=valid, bounds=valid)
    # Caller substitutions beat both the loop condition and a private
    # spill. A qualified origin cannot supply an ordinary call argument.
    for actual in ("ba77000000", "4c8d4c24b0", "4c8d4c24f0", "4c8d4c24f8"):
        caller = bytes.fromhex("4889cb " + actual + " e833000000 4889d8 c3")
        data, _ = program([caller.ljust(64, b"\xcc"), bytes.fromhex(matrix())])
        append_unwind(data, ["01000000", frame])
        path.write_bytes(data)
        direct, brief, again = session(exe, path, "origin 100d,rbx", "explain 1000", "origin 100d,rbx")
        assert direct == again and "unresolved" in direct["scope"], (actual, direct)
        assert "assumes local array bounds" not in str([direct, brief]), (actual, direct, brief)
        assert "[if in bounds]" not in str([direct, brief]), (actual, direct, brief)
    # Complete XMM saves must match the actual register and offset too.
    mixed = setup + "0f293424 31db 85d2 7402 8801 0f283424 " + release
    verify(mixed, True, unwind="01090400 0968 0000 0532 0130", assumes=True)
    verify(mixed, False, unwind="01090400 0978 0000 0532 0130")
    verify(mixed, False, unwind="01090400 0968 0100 0532 0130")

    # Straight-line and split bodies share the same evidence rules.
    # A fixed address of a stack argument is not an exposed save slot.
    verify("53 31db 8801 5b c3", True, unwind=info, assumes=True)
    verify("53 31db 8801 5b c3", False)
    verify("53 31db 488d542430 8801 5b c3", True, unwind=info, assumes=True)
    verify("53 31db 488d542428 8801 5b c3", False, unwind=info)
    verify("53 31db 488d541430 8801 5b c3", False, unwind=info)
    verify("53 31db 8801 88442407 5b c3", False, unwind=info)

    # Win64 XMM6 requires the complete low 128-bit copy to survive.
    start, end = "4883ec18 0f293424 0f57f6 ", " 0f283424 4883c418 c3"
    verify(start + branches + end, True, vector=True)
    verify(start + "85d2 7404 88542410" + end, True, vector=True)
    verify(start + "85d2 7404 88542408" + end, False, vector=True)
    verify("0f28c6 0f57f6 85d2 7401 90 0f28f0 c3", True, vector=True)
    verify("0f28c6 0f57f6 85d2 7403 0f57c0 0f28f0 c3", False, vector=True)
    # An intervening opaque store requires an exact SAVE_XMM128,
    # a matching restore on all returns and no exposed partial lane.
    simd = "01080300 0868 0000 0422 0000"
    verify(start + "8801" + end, True, True, simd, assumes=True)
    verify(start + "8801" + end, False, True, "01080300 0878 0000 0422 0000")
    verify(start + "8801 8844240f" + end, False, True, simd)
    verify(start + "8801 488d54240f" + end, False, True, simd)
    verify(start + "8801 85d2 7409" + end + end, True, True, simd, assumes=True)
    verify(start + "8801 85d2 7409" + end + " 4883c418 c3", False, True, simd)
    verify(start + "8801 f30f103424 4883c418 c3", False, True, simd)


def repeated_fills(exe, path):
    from test_sys_core_abi import append_unwind, program

    # The hidden destination has to come from this particular caller.
    # Run both directions against a single callee for each instruction.
    prefixes = ("4889d1", "", "488d4c2410", "488d4c2428", "4889d1")
    entry = 0x1000+64*len(prefixes)
    callers, queries = [], []
    for i, prefix in enumerate(prefixes):
        before = bytes.fromhex("4883ec28 4531c9 " + prefix)
        pc = 0x1000 + 64*i + len(before)
        code = before + b"\xe8" + struct.pack("<i", entry-pc-5) + bytes.fromhex("4489c8 4883c428 c3")
        callers.append(code.ljust(64, b"\xcc"))
        queries.extend([f"origin {pc+5:x},r9d", f"origin {pc+5:x},ecx"])
    def verify(fill, ok, align="4983e0f8", dest="4c8d4108", extra=""):
        helper = bytes.fromhex("57 " + dest + align + " 4c89c7 b902000000 31c0 " + fill + extra + " 5f c3")
        data, starts = program([*callers, helper])
        assert starts[-1] == entry
        append_unwind(data, ["01040100 04420000"]*len(prefixes) + ["01010100 01700000"])
        path.write_bytes(data)
        answers = session(exe, path, *queries, *reversed(queries))
        assert answers[:len(queries)] == answers[:len(queries)-1:-1], answers
        for i, prefix in enumerate(prefixes):
            direct, count = answers[2*i:2*i+2]
            good = ok and prefix == "4889d1"
            assert ("assuming normal return" in direct["scope"]) == good, (prefix, direct)
            assert ("unresolved" in direct["scope"]) != good and "unresolved" in count["scope"]
            if good:
                assert text(direct) == ["xor r9d, r9d"], direct
    for fill in ("f3aa", "66f3ab", "f3ab", "f348ab"):
        verify(fill, True)
    verify("f348ab", True, align="")
    verify("f348ab", False, align="4983e0fa")
    verify("f348ab", False, dest="4c8d442408")  # points to the callee return
    verify("f348ab", False, extra="41b100")      # R9B changed
    for fill in ("67f3ab", "f248ab", "f348a5"):
        verify(fill, False)


def conditional_saves(exe, path):
    from test_sys_core_abi import append_unwind
    from test_sys_core_dataflow import program

    save = "01010100 01300000"
    copy = "ffd0 4989f0"  # call rax, mov r8,rsi
    store = "31c9 6641891408"

    def install(body=store, *, disp=32, prefix="", setup=copy, repeat=1, join=None, end="5b c3", info=save):
        # RSI holds a private buffer across an indirect call, whose
        # actual preservation cannot be established from this body.
        code = bytearray.fromhex("4883ec48 4889d3")
        if join is not None:
            code += bytes.fromhex("85c9 7411")
        code += bytes.fromhex(prefix) if prefix else bytes.fromhex("488d7424") + struct.pack("b", disp)
        calls = []
        for _ in range(repeat):
            code += bytes.fromhex(setup)
            calls.append(0x1000 + len(code))
            code += b"\xe8" + struct.pack("<i", 0x1080-calls[-1]-5)
        if join is not None:
            other = bytes.fromhex(join)
            code += bytes((0xeb, len(other))) + other
        ip = 0x1000 + len(code)
        code += bytes.fromhex("4889d9 e8") + struct.pack("<i", 0x10c0-ip-8) + bytes.fromhex("4883c448 c3")
        helper = bytes.fromhex("53 31db" + body + end)
        data, starts = program([code.ljust(128, b"\xcc"), helper.ljust(64, b"\xcc"), bytes.fromhex("8b01 c3")])
        assert starts == [0x1000, 0x1080, 0x10c0]
        append_unwind(data, ["01040100 04820000", info, "01000000"])
        path.write_bytes(data)
        return f"origin {ip:x},rbx", calls

    once = " [if reached and preserved]"
    all_calls = " [if reached and preserved by all calls]"
    query, calls = install(repeat=2)
    for compact in (False, True):
        full, brief, first, second, last, _, warm = session(
            exe, path, query, "explain 1000", query + " 1", "next", "next", "function-asm 1080", query,
            compact=compact)
        assert full == warm and "unresolved" in full["scope"], full
        assert "entry.rdx" not in str(brief) and "[if reached" not in str(brief), brief
        assert full["lines"] == first["lines"] + second["lines"] + last["lines"]
        assert [r["rva"] for r in full["lines"]] == [*reversed(calls), 0x1004]
        assert "[if" not in text(first)[0] and text(second)[0].endswith(once)
        assert text(last)[0].endswith(all_calls) and text(last)[0].count("[if") == 1

    # At a join, keep the independent writer and the CALL first. If
    # another edge already supplies the old writer, do not duplicate it.
    for alt in ("", "bb21000000"):
        query, calls = install(join=alt)
        value, = session(exe, path, query)
        assert "unresolved" in value["scope"] and any(r["rva"] == calls[0] for r in value["lines"])
        former = [r["text"] for r in value["lines"] if r["rva"] == 0x1004]
        assert len(former) == 1 and former[0].endswith(once) == bool(alt), value

    # Reject either return slot, a partial overlap with the original
    # PUSH, an explicit bad arm and a mismatched restore or unwind save.
    for args in ({"disp": -17}, {"disp": -8}, {"disp": 71}, {"body": store + "85d2 7404 c6042400"},
                 {"end": "59 c3"}, {"info": "01010100 01500000"}):
        query, calls = install(**args)
        value, = session(exe, path, query)
        assert [r["rva"] for r in value["lines"]] == calls and "unresolved" in value["scope"], (args, value)

    # A pointer descriptor and a dynamic descending index leave a
    # possible write to a save. A torn descriptor, a finite overflow,
    # a raw incoming index or a truncated step is not such a candidate.
    prefix = "488d442430 4889442420 488d4c2420 31c0"
    for seed, change, setup, good in (
            ("4c8b4120", "4983e801", "90", True),
            ("4c8b4120", "4183e801", "90", False),
            ("4c8b4120", "4983e802", "90", False),
            ("4c8b4120", "4983e801", "c644242100", False),
            ("", "4983e801", "49c7c0f0ffffff", False),
            ("49c7c0f0ffffff", "4983e801", "90", False),
            ("49c7c008000000", "4983e801", "90", False)):
        helper = seed + " 4d85c0 740d 488b11 42890482 " + change + " 75f3"
        query, _ = install(helper, prefix=prefix, setup=setup)
        answer, = session(exe, path, query)
        assert any(line.endswith(once) for line in text(answer)) == good, (helper, answer)
        assert text(answer)[0].startswith("call ") and "unresolved" in answer["scope"], answer

    # A verified descending probe keeps the fixed RBP area above
    # the highest possible RSP. A change to RAX, a bypass, an unverified
    # probe or an overlap at the save boundary invalidates the trial.
    probe = bytes.fromhex("51 50 483d00100000 488d4c2418 7219 4881e900100000 48830900 "
                          "482d00100000 483d00100000 77e7 4829c1 48830900 58 59 c3")
    for gap, disp, body, safe in (
            ("31d2", -8, probe, True), ("", -7, probe, False), ("", -80, probe, False),
            ("4883c008", -8, probe, False), ("85d2 7401 90", -8, probe, False),
            ("", -8, probe[:-2] + b"\x5a\xc3", False)):
        caller = bytearray.fromhex("55 4883ec40 488d6c2440 4889d3 85c9 7401 90 4889c8 4883e0f0")
        caller += b"\xe8" + struct.pack("<i", 0xc0-len(caller)-5)
        caller += bytes.fromhex(gap + "4829c4 488d55") + struct.pack("b", disp)
        target = 0x1000 + len(caller) + 5
        caller += b"\xe8" + struct.pack("<i", 0x1080-target) + bytes.fromhex("4889d9 4889ec 5d c3")
        leaf = bytes.fromhex("53 31db 488902 5b c3")
        data, _ = program([caller.ljust(128, b"\xcc"), leaf.ljust(64, b"\xcc"), body])
        append_unwind(data, ["010a0345 0a03 0572 0150 0000", save, "01000000"])
        path.write_bytes(data)
        value, = session(exe, path, f"origin {target:x},rbx")
        assert any(line.endswith(once) for line in text(value)) == safe, (gap, disp, value)
        assert text(value)[0].startswith("call ") and "unresolved" in value["scope"], value


def protected_arguments(exe, path):
    from test_sys_core_abi import append_unwind
    from test_sys_core_dataflow import program

    # All callers share the same callee. Include both directions of
    # cache reuse and a pointer reloaded after overwriting its register.
    for vector in (False, True):
        setup = "0f57f6" if vector else "4889d3"
        reg = "xmm6.f32" if vector else "rbx"
        private = -32 if vector else -16
        high = -17 if vector else -9
        helper = ("4883ec18 0f293424 0f57f6 8801 0f283424 4883c418 c3" if vector
                  else "53 31db 8801 5b c3")
        info = "01080300 0868 0000 0422 0000" if vector else "01010100 01300000"
        offsets = (0, private, high, -8, -1, 40, private, 16)
        callers, points = [], []
        target = 0x1000 + 64*len(offsets)
        for i, disp in enumerate(offsets):
            start = 0x1000 + 64*i
            prefix = bytes.fromhex("4883ec28 " + setup + " 488d4c24") + struct.pack("b", disp)
            if i >= 6:
                prefix += bytes.fromhex("48894c2410 31c9 488b4c2410")
            pc = start + len(prefix)
            points.append((pc, start + 4, disp >= 0 and disp < 40))
            call = b"\xe8" + struct.pack("<i", target-pc-5)
            callers.append((prefix + call + bytes.fromhex("4883c428 c3")).ljust(64, b"\xcc"))
        data, starts = program([*callers, bytes.fromhex(helper)])
        assert starts[-1] == target
        append_unwind(data, ["01040100 04420000"]*len(offsets) + [info])
        path.write_bytes(data)
        queries = [f"origin {pc+5:x},{reg}" for pc, _, _ in points]
        answers = session(exe, path, *queries, *reversed(queries))
        assert answers[:len(queries)] == answers[:len(queries)-1:-1], answers
        for (pc, initial, safe), answer in zip(points, answers):
            assert [r["rva"] for r in answer["lines"]] == [initial if safe else pc], answer
            assert ("callee-save" in answer["scope"]) == safe, answer
            assert ("unresolved" in answer["scope"]) != safe, answer

    # A helper writing a known caller object need not destroy a
    # different pointer spill. Test both abutting boundaries, one byte
    # of overlap from either side, a single bad arm and an unknown root.
    for disp, middle, safe in (
            (32, "488901 c3", True), (33, "488901 c3", False),
            (40, "488901 c3", False), (47, "488901 c3", False),
            (48, "488901 c3", True), (48, "488902 c3", False),
            (48, "488901 48894110 c3", True), (32, "488901 48894110 c3", False),
            (48, "85d2 7404 488941ff c3", False), (48, "85d2 7404 48894100 c3", True)):
        caller = bytes.fromhex("4883ec48 4889d3 488d4c2430 48894c2428 488d4c24") + bytes([disp])
        caller += b"\xe8" + struct.pack("<i", 64-len(caller)-5)
        caller += bytes.fromhex("488b4c2428")
        ip = 0x1000 + len(caller) + 5
        caller += b"\xe8" + struct.pack("<i", 0x1080-ip) + bytes.fromhex("4883c448 c3")
        helper = bytes.fromhex("53 31db 8801 5b c3")
        data, starts = program([caller.ljust(64, b"\xcc"), bytes.fromhex(middle).ljust(64, b"\xcc"), helper])
        assert starts == [0x1000, 0x1040, 0x1080]
        append_unwind(data, ["01040100 04820000", "01000000", "01010100 01300000"])
        path.write_bytes(data)
        query = f"origin {ip:x},rbx"
        answer, _, again = session(exe, path, query, "function-asm 1040", query)
        assert answer == again and ("unresolved" not in answer["scope"]) == safe, (disp, middle, answer)
        assert [r["rva"] for r in answer["lines"]] == [0x1004 if safe else ip-5], answer


def qualified_frames(exe, path):
    from test_native_call_inputs import append_unwind
    from test_sys_core_dataflow import program

    # An ordinary volatile XMM spill ends the verified prologue. An
    # unrecorded nonvolatile save or overlap with pushed RBX is unsafe.
    prefix = bytes.fromhex("4883ec48 488d4c2420 bb15000000")
    bodies, expected = [], []
    for store, safe in (("0f29442420", True), ("0f29742420", False), ("0f11442421", False)):
        helper = bytes.fromhex("53 4883ec30 " + store + " 31db 8801 4883c430 5b c3")
        bodies.extend([prefix + bytes.fromhex("e800000000 4883c448 c3"), helper])
        expected.append((len(prefix), safe, False))
    saved_origin_cases(exe, path, bodies, expected, ["01040100 04820000", "01050200 0552 0130"])

    # A Win64 handler prevents a normal-path proof. A qualified ABI
    # answer needs matching unwind codes and the untouched incoming RBX.
    for first, saved in (("", 3), ("89cb", 3), ("88cf", 3), ("4889cb", 3), ("", 5)):
        head = bytes.fromhex(first + "53 4883ec20")
        helper = head + bytes.fromhex("31db 4883c420 5b c3")
        caller = bytes.fromhex("53 4883ec20 4889d3 e800000000 4889d9 e800000000 4883c420 5b c3")
        data, (to, leaf, begin, handler) = program([bytes.fromhex("8b01 c3"), helper, caller, b"\xc3"])
        for offset, target in ((8, leaf), (16, to)):
            struct.pack_into("<i", data, 0x201+begin-0x1000+offset, target-begin-offset-5)
        info = bytes((9, len(head), 2, 0, len(head), 0x32, len(head)-4, saved << 4))
        append_unwind(data, ["01000000", (info + struct.pack("<I", handler)).hex()])
        path.write_bytes(data)
        brief, _, again = session(exe, path, f"explain {begin:x}", f"function-asm {leaf:x}",
                                   f"explain {begin:x}")
        assert brief == again, brief
        valid = not first and saved == 3
        assert ("rcx=entry.rdx" in str(brief)) == valid, brief
        assert ("assumes Win64 callee-save" in brief["scope"]) == valid, brief

    # The sentinel bound is an explicit caller-only assumption. The
    # cross-call explanation cannot use it. INT_MIN makes signed >=
    # unconditional, so a concrete conflicting argument must win.
    helper = bytes.fromhex("53 4883ec20 31db 488d0424 c70000000000 8b4804 "
                           "4883c004 39d1 7def 4883c420 5b c3")
    for threshold in (b"", bytes.fromhex("ba00000080")):
        caller = (bytes.fromhex("53 4883ec20 4889d3") + threshold +
                  bytes.fromhex("e800000000 4889d9 e800000000 4883c420 5b c3"))
        data, (to, leaf, begin) = program([bytes.fromhex("8b01 c3"), helper, caller])
        for offset, target in ((8, leaf), (16, to)):
            offset += len(threshold)
            struct.pack_into("<i", data, 0x201+begin-0x1000+offset, target-begin-offset-5)
        append_unwind(data, ["01000000", "01050200 0532 0130", "01050200 0532 0130"])
        path.write_bytes(data)
        query = f"origin {begin+13+len(threshold):x},rbx"
        direct, brief, again = session(exe, path, query, f"explain {begin:x}", query)
        assert direct == again and "rcx=entry.rdx" not in str(brief), (direct, brief)
        assert "assumes local array bounds" not in brief["scope"], brief
        assert ("assumes local array bounds" in direct["scope"]) != bool(threshold), direct
        assert ("entry rdx" in str(direct)) != bool(threshold), direct
        assert ("unresolved" in direct["scope"]) == bool(threshold), direct

    # The left arm calls a function that clobbers RBP. Both arms then
    # store in their own RSP frame. A prior value cannot cross the CALL.
    caller = bytes.fromhex("55 4883ec30 4889e5 48c74424182c000000 85d2 7410 e800000000 "
                           "48c744242025000000 eb09 48c744242027000000 488b442420 4883c430 5d c3")
    for end in ("c3", "c20800", "4883ec08 c3"):
        data, (begin, target) = program([caller, bytes.fromhex("4889d5 488901 " + end)])
        struct.pack_into("<i", data, 0x216, target-begin-0x1a)
        path.write_bytes(data)
        rsp, rbp, prior, repeat = session(exe, path, "origin 102e,mem64[rsp+32]", "origin 102e,mem64[rbp+32]",
                                           "origin 102e,mem64[rsp+24]", "origin 102e,mem64[rsp+32]")
        assert rsp == repeat and not rbp["lines"] and not prior["lines"], (rsp, rbp, prior)
        expected = [0x101a, 0x1025] if end == "c3" else []
        assert [line["rva"] for line in rsp["lines"]] == expected, rsp
        assert ("assumes Win64 call frame" in rsp["scope"]) == bool(expected), rsp


def result_parts(exe, path):
    from test_sys_core_abi import framed_elf
    from test_sys_core_dataflow import program

    caller = bytes.fromhex("b82a000000 0f57c0 e8 03000000 c3")

    def verify(helpers, expect):
        bodies = [caller, *helpers]
        data, starts = program(bodies)
        if path.suffix == ".so":
            assert starts[-1] + len(helpers[-1]) <= 0x1200
            data = framed_elf(dict(zip(starts, bodies)))
        path.write_bytes(data)
        commands = [f"origin 100d,{reg}" for reg in expect]
        replies = session(exe, path, *commands, "function-asm 1010 16", *commands[::-1])
        assert replies[:len(commands)] == replies[:len(commands):-1], replies
        for answer, (reg, sources) in zip(replies, expect.items()):
            expected = [0x1008] if sources is None else sources
            assert [r["rva"] for r in answer["lines"]] == expected, (reg, answer)
            assert ("callee result unresolved" in answer["scope"]) == (sources is None), (reg, answer)
        return replies[:len(commands)]

    # AH and the low MOVSS lane have new definitions. AL and the other
    # lanes still come from the two instructions in the caller.
    first = 0x1010 + 200
    partial = b"\x90"*200 + bytes.fromhex("b437 f30f10c2 c3")
    sources = [0x1008, first+2, 0x1005, 0x1000]
    answers = verify([partial], {"al": [0x1000], "ah": [0x1008, first], "eax": None,
                                 "xmm0.f64": sources, "xmm0": sources})
    for reply, lanes in zip(answers[-2:], ("32..63", "32..127")):
        assert "callee: movss" in text(reply)[1] and lanes in text(reply)[2], reply
        assert "entry xmm2.f32" in text(reply)[3], reply

    result = bytes.fromhex("b837000000 0f57c0 c3")
    verify([bytes.fromhex("eb02 0f0b") + result],
           {"rax": [0x1008, 0x1014], "xmm0.f64": [0x1008, 0x1019]})
    unknown = {"rax": None, "xmm0.f64": None}
    # A helper and its callee share 128 physical instructions. A tail
    # jump reuses the frame and is displayed at the original jump site.
    for prefix, count in (("e8 0b000000 c3", 123), ("e9 0b000000", 124)):
        producer = 0x1020 + count
        child = b"\x90"*count + result
        rows = verify([bytes.fromhex(prefix), child],
                      {"rax": [0x1008, 0x1010, producer], "xmm0.f64": [0x1008, 0x1010, producer+5]})
        for answer in rows:
            assert text(answer)[1].startswith("tail:" if prefix.startswith("e9") else "callee: call"), answer
        verify([bytes.fromhex(prefix), b"\x90"+child], unknown)
    for code in ("e8 fbffffff c3", "ebfe", "4883ec08 e9 07000000"):
        verify([bytes.fromhex(code), result], unknown)
    if path.suffix == ".dll":
        for extra in (0, 1):
            verify([b"\x90"*(4093+extra) + result], unknown if extra else
                   {"rax": [0x1008, 0x200d], "xmm0.f64": [0x1008, 0x2012]})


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
        shared_definitions(Path(sys.argv[1]).resolve(), Path(temp) / "shared.dll")
        qualified_frames(Path(sys.argv[1]).resolve(), Path(temp) / "frames.dll")
        protected_arguments(Path(sys.argv[1]).resolve(), Path(temp) / "protected.dll")
        conditional_saves(Path(sys.argv[1]).resolve(), Path(temp) / "conditional-save.dll")
        repeated_fills(Path(sys.argv[1]).resolve(), Path(temp) / "repeat.dll")
        caller_save_bounds(Path(sys.argv[1]).resolve(), Path(temp) / "caller-save.dll")
        caller_array_domains(Path(sys.argv[1]).resolve(), Path(temp) / "caller-array.dll")
        pointer_callers(Path(sys.argv[1]).resolve(), Path(temp) / "caller-frame.dll")
        carried_limits(Path(sys.argv[1]).resolve(), Path(temp) / "carried-limit.dll")
        stacked_limit(Path(sys.argv[1]).resolve(), Path(temp) / "stacked-limit.dll")
        joined_caller_fields(Path(sys.argv[1]).resolve(), Path(temp) / "caller-fields.dll")
        counted_fields(Path(sys.argv[1]).resolve(), Path(temp) / "counted.dll")
        for ext in (".dll", ".so"):
            check(Path(sys.argv[1]).resolve(), Path(temp) / ("demand" + ext))
            returned_values(Path(sys.argv[1]).resolve(), Path(temp) / ("returns" + ext))
            result_parts(Path(sys.argv[1]).resolve(), Path(temp) / ("result" + ext))
            kept_registers(Path(sys.argv[1]).resolve(), Path(temp) / ("kept" + ext))
            restored_registers(Path(sys.argv[1]).resolve(), Path(temp) / ("saved" + ext))
            caller_write_ranges(Path(sys.argv[1]).resolve(), Path(temp) / ("caller-stores" + ext))
    print("[PASS] pruned register SSA, cyclic joins, alternative entries and query budgets")
