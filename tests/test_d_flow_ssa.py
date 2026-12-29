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


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        for ext in (".dll", ".so"):
            check(Path(sys.argv[1]).resolve(), Path(temp) / ("demand" + ext))
    print("[PASS] pruned register SSA, cyclic joins, alternative entries and query budgets")
