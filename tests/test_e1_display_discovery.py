"""Static Win64 and Linux x86-64 display fixtures. No fixture is executed."""
import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_elf import image as elf_image
from test_native_elf_exits import invoice, marked_plt
from test_native_query import image as pe_image


def win_catalog():
    data = pe_image()
    data[0x200:0x300] = b"\xcc" * 0x100
    data[0x400:0x600] = bytes(0x200)
    opt = 0x98
    struct.pack_into("<I", data, opt + 240 + 40 + 8, 0x200)
    struct.pack_into("<II", data, opt + 112, 0x2000, 0x100)
    struct.pack_into("<II", data, opt + 120, 0x2100, 40)
    names = (
        b"?widget@scope@@YAHH@Z", b"_ZN5scope3mixEi", b"_RNvC4demo6decode",
        b"_ZN4demo7inspect17h1234567890abcdefE", b"_RNvC4demo6oops",
    )
    # Entry calls mix and takes the address of the first string.
    entry = bytes.fromhex("e8 1b000000 48 8d 15 94010000 c3")
    entry = entry[:8] + struct.pack("<i", 0x21A0 - 0x100C) + entry[12:]
    data[0x200:0x200 + len(entry)] = entry
    struct.pack_into("<IIIIII", data, 0x410, 1, len(names), len(names), 0x2028, 0x2040, 0x2054)
    next_name = 0x460
    for i in range(len(names)):
        rva = 0x1000 + i * 0x20
        if i:
            data[0x200 + i * 0x20] = 0xC3
        struct.pack_into("<I", data, 0x428 + 4 * i, rva)
    for row, (ordinal, name) in enumerate(sorted(enumerate(names), key=lambda item: item[1])):
        struct.pack_into("<I", data, 0x440 + 4 * row, 0x2000 + next_name - 0x400)
        struct.pack_into("<H", data, 0x454 + 2 * row, ordinal)
        data[next_name:next_name + len(name) + 1] = name + b"\0"
        next_name += len(name) + 1
    struct.pack_into("<IIIII", data, 0x500, 0x2140, 0, 0, 0x2160, 0x2150)
    for at in (0x540, 0x550):
        struct.pack_into("<QQ", data, at, 0x2170, 0)
    data[0x560:0x56B] = b"KERNEL.dll\0"
    data[0x572:0x57C] = b"ReadThing\0"
    data[0x5A0:0x5AB] = b"TOKEN_USED\0"
    data[0x5B0:0x5C3] = b"TOKEN_UNREFERENCED\0"
    return data, names


def linux_function(code):
    data = elf_image()
    data[0x200:0x280] = b"\xcc" * 0x80
    data[0x200:0x200 + len(code)] = code
    # Remove function aliases that would start inside a customized body.
    for i in (2, 3, 5):
        data[0x400 + 24 * i:0x418 + 24 * i] = bytes(24)
    data[0x500:0x548] = data[0x400:0x448]
    for at in (0x400, 0x500):
        struct.pack_into("<Q", data, at + 24 + 16, len(code))
    struct.pack_into("<Q", data, 0x700 + 64 + 32, len(code))
    return data


def linux_canary(*, wrong_slot=False, marked=False):
    loader = marked_plt if marked else invoice
    data = loader(name="__stack_chk_fail", version="GLIBC_2.4")
    struct.pack_into("<Q", data, 24, 0x1000)
    prologue = bytes.fromhex("48 83 ec 28 64 48 8b 04 25 28 00 00 00 48 89 44 24 18")
    payload = bytes.fromhex("31 c0 01 f8")
    compare = bytes.fromhex("48 8b 4c 24") + bytes([0x20 if wrong_slot else 0x18])
    compare += bytes.fromhex("64 48 2b 0c 25 28 00 00 00 75 05")
    code = prologue + payload + compare + bytes.fromhex("48 83 c4 28 c3 e8")
    code += struct.pack("<i", 0x1050 - 0x1000 - len(code) - 4)
    data[0x200:0x250] = code.ljust(0x50, b"\xcc")
    struct.pack_into("<Q", data, 0x528, len(code))
    return data


def windows_cookie(*, wrong_slot=False, returns=False):
    data, _ = win_catalog()
    struct.pack_into("<II", data, 0x410 + 4, 2, 2)
    struct.pack_into("<II", data, 0x428, 0x1000, 0x1070)
    struct.pack_into("<II", data, 0x440, 0x2060, 0x2080)
    struct.pack_into("<HH", data, 0x454, 1, 0)
    data[0x460:0x478] = b"__report_gsfailure\0".ljust(0x18, b"\0")
    data[0x480:0x498] = b"widget\0".ljust(0x18, b"\0")
    data[0x200:0x300] = b"\xcc" * 0x100
    code = bytes.fromhex("48 83 ec 28 48 8b 05") + struct.pack("<i", 0x2190 - 0x100B)
    code += bytes.fromhex("48 33 c4 48 89 44 24 18 31 c0 01 c8 48 8b 4c 24")
    code += bytes([0x20 if wrong_slot else 0x18]) + bytes.fromhex("48 33 cc e8")
    code += struct.pack("<i", 0x1050 - 0x1000 - len(code) - 4) + bytes.fromhex("48 83 c4 28 c3")
    data[0x200:0x200 + len(code)] = code
    helper = bytes.fromhex("48 3b 0d") + struct.pack("<i", 0x2190 - 0x1057)
    helper += bytes.fromhex("75 01 c3 e9") + struct.pack("<i", 0x1070 - 0x105F)
    data[0x250:0x250 + len(helper)] = helper
    data[0x270:0x272] = b"\xc3\xcc" if returns else b"\xcd\x29"
    struct.pack_into("<II", data, 0x98 + 136, 0x21D0, 12)
    struct.pack_into("<III", data, 0x5D0, 0x1000, 0x1000 + len(code), 0x21E0)
    data[0x5E0:0x5E8] = bytes.fromhex("01 04 01 00 04 42 00 00")
    return data


def windows_frame(*, shadow):
    data = windows_cookie()
    prefix = bytes.fromhex("53 48 83 ec 20" if shadow else "53")
    suffix = bytes.fromhex("48 83 c4 20 5b c3" if shadow else "5b c3")
    code = prefix + b"\xe8" + struct.pack("<i", 0x1050 - 0x1000 - len(prefix) - 5) + suffix
    data[0x200:0x240] = code.ljust(0x40, b"\xcc")
    data[0x250:0x260] = bytes.fromhex("48 89 4c 24 08 c3").ljust(0x10, b"\xcc")
    struct.pack_into("<I", data, 0x5D4, 0x1000 + len(code))
    data[0x5E0:0x5E8] = bytes.fromhex("01 05 02 00 05 32 01 30" if shadow else "01 01 01 00 01 30 00 00")
    return data


def check(exe, root):
    win = root / "discovery.exe"
    elf = root / "format.elf"

    def query(path, *opts):
        out = subprocess.run([exe, path, "--json", *opts], capture_output=True, timeout=30)
        assert not out.returncode, (opts, out.returncode, out.stdout, out.stderr)
        return json.loads(out.stdout)

    def body(result):
        return "\n".join(line["text"] for line in result["lines"])

    data, names = win_catalog()
    win.write_bytes(data)
    exports = query(win, "--exports=*")["lines"]
    assert [line["text"] for line in exports] == ["scope::widget", "scope::mix", "demo::decode", "demo::inspect", names[4].decode()], exports
    assert [line["raw_name"] for line in exports] == [name.decode() for name in names], exports
    assert [line["text"] for line in query(win, "--exports=*SCOPE*", "--native-limit=2")["lines"]] == ["scope::widget", "scope::mix"]
    assert not query(win, "--exports=mix*")["lines"]
    calls = query(win, "--calls=0x1000")
    assert "scope::mix" in body(calls) and calls["lines"][0]["raw_name"] == names[1].decode(), calls
    assert "scope::mix" in body(query(win, "--explain=0x1000", "--detail=full"))
    assert "ReadThing" in body(query(win, "--list=imports:*read*"))
    assert ".rdata r--" in body(query(win, "--list=sections:.rdata", "--sort=size"))
    rows = body(query(win, "--list=strings:*TOKEN*,sort=refs,min-length=9,max-length=12,min-refs=1"))
    assert "TOKEN_USED" in rows and "TOKEN_UNREFERENCED" not in rows, rows
    card = body(query(win, "--list=summary:0x1000"))
    assert all(s in card for s in ("scope::widget", "Win64", "calls=1", "strings=1", "switches=0", "EH=")), card
    assert query(win, "--functions=*", "--sort=calls")["lines"][0]["at"] == "0x1000"
    refs = query(win, "--functions=*", "--sort=refs")["lines"]
    assert refs[0]["at"] == "0x1020" and "refs" in refs[0]["text"], refs
    assert query(win, "--search=TOKEN_USED", "--region=.rdata")["hits"]
    project = root / "names.dfa"
    project.write_text("1020 user_mix\n", encoding="utf-8")
    for mode in ("functions", "symbols"):
        result = query(win, f"--{mode}=user_*", f"--project={project}")["lines"]
        assert len(result) == 1 and result[0]["text"] == "user_mix" and result[0]["raw_name"] == names[1].decode(), result

    # The business computation follows a balanced frame, NOP and an
    # architecturally inert 64-bit self-move. The byte mask has bit 7 set.
    prefix = bytes.fromhex("f3 0f 1e fa 53 48 83 ec 20")
    work = bytes.fromhex("48 89 c0 90 b8 4b 43 46 47 80 f0 aa 0f c8 d3 c0 0f a5 c8")
    suffix = bytes.fromhex("48 83 c4 20 5b c3")
    elf.write_bytes(linux_function(prefix + work + suffix))
    rendered = body(query(elf, "--explain=entry", "--detail=full", "--native-limit=40")).lower()
    assert all(text in rendered for text in ("0xaa", "'kcfg'", "bswap", "rotl", "shld")), rendered
    assert all(text not in rendered for text in ("endbr64", "nop", "rax = rax", "push(rbx)", "pop(rbx)")), rendered
    assembly = body(query(elf, "--asm=func:entry", "--native-limit=40")).lower()
    assert "endbr64" in assembly and "push" in assembly and "nop" in assembly, assembly

    # The saved RBX is explicitly overwritten through an escaped frame
    # address. A visually similar push/sub and add/pop pair is unsafe.
    escape = bytes.fromhex("48 8d 44 24 20 48 89 38")
    elf.write_bytes(linux_function(prefix + escape + work + suffix))
    rendered = body(query(elf, "--explain=entry", "--detail=full", "--native-limit=40")).lower()
    assert "rbx" in rendered and "rsp-=$20" in rendered, rendered

    # By contrast with the 64-bit self-move, writing EAX clears its high half.
    elf.write_bytes(linux_function(bytes.fromhex("48 89 f8 89 c0 48 83 c0 01 c3")))
    rendered = body(query(elf, "--explain=entry", "--detail=full", "--native-limit=40")).lower()
    assert "u32(" in rendered, rendered

    select = bytes.fromhex("89 f8 39 f7 0f 4c 02 41 0f 95 c0 89 42 18 44 88 42 1c c3")
    elf.write_bytes(linux_function(select))
    rendered = body(query(elf, "--explain=entry", "--detail=full", "--native-limit=40")).lower()
    assert "select(sf != of, mem32[rdx], eax)" in rendered and "u8(!zf)" in rendered and "asm {" not in rendered, rendered

    spill = bytes.fromhex("48 83 ec 28 89 7c 24 1c")
    reload_copy = bytes.fromhex("8b 44 24 1c 89 44 24 1c 31 c0 48 83 c4 28 c3")
    elf.write_bytes(linux_function(spill + reload_copy))
    result = query(elf, "--explain=entry", "--detail=full", "--native-limit=40", "--source-map=full")
    rendered = body(result).lower()
    assert "[rsp+$1c]=edi;\neax=edi;\n[rsp+$1c]=eax;" in rendered, rendered
    assert result["lines"][0]["src"][:3] == [["0x1004"], ["0x1004", "0x1008"], ["0x100c"]], result

    # INC EDI invalidates forwarding. The original reload and store must
    # both remain visible even though their stack addresses match.
    elf.write_bytes(linux_function(spill + bytes.fromhex("ff c7") + reload_copy))
    rendered = body(query(elf, "--explain=entry", "--detail=full", "--native-limit=40")).lower()
    assert "eax=[rsp+$1c]" in rendered and "[rsp+$1c]=eax" in rendered, rendered
    raw = body(query(elf, "--asm=func:entry", "--native-limit=40")).lower()
    assert "rsp+0x1c" in raw and "$" not in raw, raw

    constant = b"\x8b\x05" + struct.pack("<i", 0x2008 - 0x1006)
    constant += bytes.fromhex("49 89 f0 4c 89 47 08 89 07 c3")
    data = linux_function(constant)
    data[0x308:0x30C] = bytes.fromhex("aa 00 de ad")
    struct.pack_into("<Q", data, 0x700 + 2 * 64 + 32, 0x10)
    elf.write_bytes(data)
    rendered = body(query(elf, "--explain=entry", "--detail=full", "--native-limit=40")).lower()
    assert ".rodata file:aa00dead" in rendered, rendered

    for wrong_slot, marked in ((False, False), (True, False), (False, True)):
        keep = wrong_slot or marked
        elf.write_bytes(linux_canary(wrong_slot=wrong_slot, marked=marked))
        rendered = body(query(elf, "--explain=entry", "--detail=full", "--native-limit=40")).lower()
        assert ("fs:[$28]" in rendered) == keep, rendered
        assert ("sub_1050" in rendered or "__stack_chk_fail" in rendered) == keep, rendered
        raw = body(query(elf, "--asm=func:entry", "--native-limit=40")).lower()
        assert "fs:" in raw and "call +0x1050" in raw, raw

    for wrong_slot, returns in ((False, False), (True, False), (False, True)):
        win.write_bytes(windows_cookie(wrong_slot=wrong_slot, returns=returns))
        rendered = body(query(win, "--explain=entry", "--detail=full", "--native-limit=40")).lower()
        assert ("0x2190" in rendered) == (wrong_slot or returns), rendered
        assert ("0x1050" in rendered or "sub_1050" in rendered) == (wrong_slot or returns), rendered

    for shadow in (True, False):
        win.write_bytes(windows_frame(shadow=shadow))
        rendered = body(query(win, "--explain=entry", "--detail=full", "--native-limit=40")).lower()
        assert ("rbx" in rendered) == (not shadow), rendered


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="dfa-e1-display-") as tmp:
        check(sys.argv[1], Path(tmp))
