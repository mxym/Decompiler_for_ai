"""Call setup snapshots and exact-width register arguments on x86-64.
The fixtures contain simple invoice arithmetic and are inspected only.
"""
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_query import program
from test_native_elf import image as elf


def run(exe, path, commands, project=""):
    args = [exe, path, "--session"]
    if project:
        file = path.with_suffix(".dfa")
        file.write_text(project, encoding="utf8")
        args.append("--project="+str(file))
    replies = subprocess.check_output(args, input=("\n".join(commands)+"\n").encode(),
                                      creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    answers = list(map(json.loads, replies.splitlines()))
    assert len(answers) == len(commands) and all("error" not in row for row in answers), answers
    return answers


def text(row):
    return "\n".join(line["text"] for line in row["lines"])


def check(exe, root):
    target = "8d 04 11 c3"  # lea eax,[rcx+rdx]
    order = "ba 07000000 b9 09000000"
    signature = "1000 u32 subtotal(u32 amount, u32 count)\n"
    path = root/"bill.dll"

    def pe(setup=order, end="31 d2", callee=target, note=signature, direct=""):
        head = bytes.fromhex("48 83 ec 28 "+setup)
        call = bytes.fromhex(direct) if direct else b"\xe8"+struct.pack("<i", -16-len(head)-5)
        code = head+call+bytes.fromhex(end+" 48 83 c4 28 c3")
        data, ips = program([bytes.fromhex(callee), code])
        assert ips == [0x1000, 0x1010]
        path.write_bytes(data)
        a, b = run(exe, path, ["decompile 1010 40", "explain 1010 40"], note)
        return text(a), text(b)

    a, b = pe(note="")
    assert "call(sub_1000, edx = 7, ecx = 9);" in a and "call +0x1000 [edx=7,ecx=9]" in b, (a, b)
    a, b = pe()
    assert "subtotal(9, 7);" in a and "subtotal(9,7)" in b, (a, b)
    index = a.splitlines().index("subtotal(9, 7);")
    first, asm, full, page, rest = run(exe, path, [
        f"decompile 1010 1 {index}", "asm @1 3", "function-asm 1010 20",
        "decompile 1010 2", "next"], signature)
    assert first["lines"][0]["rva"] == 0x1014 and text(first) == "subtotal(9, 7);"
    assert [x["rva"] for x in asm["lines"]] == [0x1014, 0x1019, 0x101e]
    assert [x["text"].split()[0] for x in asm["lines"]] == ["mov", "mov", "call"]
    assert "mov edx" in text(full) and "mov ecx" in text(full)
    assert (text(page)+"\n"+text(rest)).splitlines() == a.splitlines()[:4]

    # A declaration provided by the user does not exclude an RDX result.
    assert "subtotal(9, edx = 7);" in pe(end="")[0]
    assert "subtotal(ecx = 9, 7);" in pe(end="01 c8 31 d2")[0]
    assert "subtotal(ecx = 9, 7);" in pe(end="d3 e0 31 d2")[0]  # CL used implicitly
    assert "subtotal(" not in pe(note="1000 u64 subtotal(u64 a, u32 b)\n")[0]
    assert "subtotal(" not in pe(note="1000 u32 subtotal(u32 a)\n")[0]
    assert "subtotal(" not in pe(note="1000 u32 subtotal(u16 a, u32 b)\n")[0]
    assert "subtotal(" not in pe(callee="89 c8 c3")[0]  # never reads EDX
    # Two live writes with reversed slot order retain the snapshot.
    a, _ = pe(end="01 c8 01 d0")
    assert "call(subtotal, edx = 7, ecx = 9);" in a, a
    # An interior target must keep its own label. A project comment must
    # remain at the instruction the user annotated.
    a, _ = pe(setup="85 c0 74 0a "+order)
    assert "subtotal(" not in a and "call(subtotal);" in a, a
    for at in ("1014", "1019", "101e"):
        note = signature+at+" ; saved invoice step\n"
        a, _ = pe(note=note)
        assert "saved invoice step" in a and "subtotal(9, 7)" not in a, a
    a, _ = pe(note=signature+"101e apply_line\n")
    assert "call(subtotal);" in a, a
    # A narrow write is not a definition of the whole register.
    a, _ = pe("b2 07 b9 09000000")
    assert "dl = 7;" in a and "subtotal(9, edx);" in a, a
    # EDX is an input to the R8D definition. Keep it in front of the call.
    a, _ = pe("b9 09000000 ba 07000000 41 89 d0", callee="41 8d 04 10 01 c8 c3",
              note="1000 u32 charge(u32 a, u32 b, u32 c)\n")
    assert "edx = 7;" in a and "charge(ecx, edx, edx);" in a, a
    # Distinct reads remain distinct even when the addresses match.
    a, _ = pe("8b 0b 8b 13")
    assert a.count("mem32[rbx]") == 2 and "ecx = mem32[rbx];" in a, a
    a, _ = pe("48 89 da 8b 0a")
    assert "rdx = rbx;" in a and "subtotal(mem32[rdx], edx);" in a, a
    a, _ = pe("31 c9", callee="11 d0 c3")
    assert "xor ecx, ecx" in a and "call(subtotal);" in a, a
    a, _ = pe(direct="ff d0", note="")
    assert "call(rax, edx = 7, ecx = 9);" in a, a
    a, _ = pe("48 89 d9", direct="ff d1", note="")
    assert "rcx = rbx;" in a and "call(rcx);" in a, a

    # Same business operation, SysV register order. Retain the raw target.
    path = root/"bill.so"
    data = elf()
    h = bytes.fromhex("50 be 07000000 bf 09000000")
    f = h + b"\xe8" + struct.pack("<i", 0x20-len(h)-5) + bytes.fromhex("48 83 c4 08 c3")
    data[0x200:0x200+len(f)] = f
    data[0x220:0x224] = bytes.fromhex("8d 04 37 c3")
    for off in (0x428, 0x528):
        struct.pack_into("<Q", data, off, len(f))
    path.write_bytes(data)
    a, b = run(exe, path, ["decompile 1000 30", "function-asm 1000 30"],
               "1020 u32 add_tax(u32 amount, u32 rate)\n")
    assert "add_tax(9, 7);" in text(a) and "mov esi" in text(b) and "mov edi" in text(b), (a, b)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] native call setup and typed arguments")
