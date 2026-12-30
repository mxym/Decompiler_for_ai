"""Query a thin Mach-O executable and a library without executing either."""
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile


def image(base=0x100000000, entry=True, names=True):
    data = bytearray(0x800)
    commands = []

    def segment(name, rva, size, offset, raw, prot, sections=()):
        command = struct.pack("<II16sQQQQIIII", 0x19, 72+80*len(sections), name, base+rva, size,
                              offset, raw, prot, prot, len(sections), 0)
        for label, address, length, flags in sections:
            command += struct.pack("<16s16sQQIIIIIIII", label, name, base+address, length,
                                   offset+address-rva, 0, 0, 0, flags, 0, 0, 0)
        commands.append(command)

    if base:
        segment(b"__PAGEZERO", -base, base, 0, 0, 0)
    segment(b"__TEXT", 0, 0x1000, 0, 0x500, 5, (
        (b"__text", 0x300, 0x36, 0x80000400),
        (b"__cstring", 0x400, 12, 2)))
    segment(b"__DATA", 0x2000, 0x1000, 0x500, 0x100, 3, ((b"__data", 0x2000, 0x10, 0),))
    segment(b"__LINKEDIT", 0x3000, 0x1000, 0x600, 0x200, 1)
    if entry:
        commands.append(struct.pack("<IIQQ", 0x80000028, 24, 0x300, 0))
    if names:
        strings = b"\0_invoice\0_add_tax\0_currency\0_count\0"
        commands.append(struct.pack("<IIIIII", 2, 24, 0x600, 4, 0x680, len(strings)))
        data[0x680:0x680+len(strings)] = strings
        for i, (name, rva, section) in enumerate(((b"_invoice", 0x300, 1), (b"_add_tax", 0x320, 1),
                                                  (b"_currency", 0x400, 2), (b"_count", 0x2000, 3))):
            struct.pack_into("<IBBHQ", data, 0x600+i*16, strings.index(name), 0xf, section, 0, base+rva)
    commands.append(struct.pack("<IIII", 0x26, 16, 0x700, 5))
    data[0x700:0x705] = b"\x80\x06\x20\x10\0"
    payload = b"".join(commands)
    struct.pack_into("<8I", data, 0, 0xfeedfacf, 0x1000007, 3, 2 if entry else 6, len(commands), len(payload), 0, 0)
    data[32:32+len(payload)] = payload
    data[0x300:0x30d] = bytes.fromhex("e8 1b000000 48 8d 35 f4000000 c3")
    data[0x320:0x324] = bytes.fromhex("8d 47 07 c3")
    data[0x330:0x336] = bytes.fromhex("e8 ebffffff c3")
    data[0x400:0x404] = b"USD\0"
    data[0x500:0x504] = b"\x42\0\0\0"
    return data


def dwarf_image(kind, local=False):
    """No symbol, LC_MAIN or LC_FUNCTION_STARTS. Only indexed DWARF evidence."""
    base = 0x100000000
    data = bytearray(0x800)
    sections = ((b"__text", 0x300, 0x40, 0x80000400),
                (b"__unwind_info", 0x400, 0x80, 0),
                (b"__eh_frame", 0x500, 0x40, 0xb))
    size = 72 + 80*len(sections)
    struct.pack_into("<8I", data, 0, 0xfeedfacf, 0x1000007, 3, 6, 1, size, 0, 0)
    struct.pack_into("<II16sQQQQIIII", data, 32, 0x19, size, b"__TEXT", base, 0x1000, 0, 0x800, 5, 5, 3, 0)
    for i, (name, rva, length, flags) in enumerate(sections):
        struct.pack_into("<16s16sQQIIIIIIII", data, 32+72+80*i, name, b"__TEXT", base+rva, length,
                         rva, 0, 0, 0, flags, 0, 0, 0)
    data[0x320:0x324] = bytes.fromhex("8d 47 07 c3")
    data[0x330:0x336] = bytes.fromhex("e8 ebffffff c3")
    encoding = 0x04000018
    struct.pack_into("<8I", data, 0x400, 1, 28, int(not local), 32, 0, 32, 2, encoding)
    struct.pack_into("<6I", data, 0x420, 0x330, 56, 56, 0x336, 0, 56)
    if kind == 2:
        struct.pack_into("<IHHII", data, 0x438, 2, 8, 1, 0x330, encoding)
    else:
        struct.pack_into("<IHHHHII", data, 0x438, 3, 12, 1, 16, int(local), 0, encoding)
    struct.pack_into("<II16s", data, 0x500, 20, 0, bytes.fromhex("01 7a 52 00 01 78 10 01 10 0c 07 08 90 01"))
    struct.pack_into("<IIqQ16x", data, 0x518, 36, 28, 0x330-0x520, 6)
    return data


def check(exe, root):
    path = root / "invoice.mach"
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))

    def query(*args, error=False):
        result = subprocess.run([exe, path, *args, "--json=v1"], env=env,
                                capture_output=True, timeout=30)
        if error:
            assert result.returncode == 3, result
            return json.loads(result.stderr)["error"]["message"]
        assert not result.returncode, result
        return json.loads(result.stdout)

    for kind, local in ((2, False), (3, False), (3, True)):
        data = dwarf_image(kind, local)
        path.write_bytes(data)
        assert query("--xref=320")["lines"] == [{"rva": 0x330, "text": "call"}]
        assert query("--asm=func:332")["lines"][0]["rva"] == 0x330
        assert not query("--asm=330", "--native-limit=2")["limited"]
        data[0x520] ^= 1
        path.write_bytes(data)
        assert not query("--xref=320")["lines"]
    data = dwarf_image(3)
    struct.pack_into("<I", data, 0x41c, 0x01000000)  # compact frame, no FDE reference
    path.write_bytes(data)
    assert not query("--xref=320")["lines"]

    for base in (0x100000000, 0):
        path.write_bytes(image(base))
        assert query() == query("--explain=entry")
        a = query("--asm=_invoice")
        assert a == query("--asm=invoice") == query("--asm=entry") == query("--asm=off:300")
        assert "_add_tax" in a["lines"][0]["text"], a
        assert "arg1 + 7" in str(query("--explain=sym:_add_tax", "--detail=full"))
        assert query("--calls=entry")["lines"][0]["text"] == "_add_tax"
        assert query("--bytes=currency", "--native-limit=4")["bytes"] == "55 53 44 00"
        assert query("--bytes=count") == query(f"--bytes=va:{base+0x2000:x}")
        assert query("--bytes=count")["bytes"] == query("--bytes=off:500")["bytes"]
        assert "non-executable" in query("--asm=currency", error=True)
        assert query("--asm=section:__text", "--native-limit=2")["next_address"] == "0x30c..0x336"
        assert "section name" in query("--asm=section:add_tax", "--native-limit=all", error=True)
        assert all(0x300 <= x["rva"] < 0x336 for x in query("--asm=all", "--native-limit=128")["lines"])
        assert [x["rva"] for x in query("--xref=add_tax")["lines"]] == [0x300, 0x330]
        search = subprocess.check_output([exe, path, "--json=v1", "--session=full"], input=b"search region=__cstring USD\n",
                                         timeout=30, env=env)
        assert json.loads(search)["hits"][0]["at"] == "str:0x400"

    framed=image()
    framed[0x320:0x32d]=bytes.fromhex("55 48 89 e5 48 8b 07 0f b7 40 04 5d c3")
    path.write_bytes(framed)
    assert "return mem16[mem64[arg1] + 4]" in str(query("--explain=add_tax"))
    assert query("--asm=func:add_tax")["lines"][0]["text"]=="push rbp"

    # A direct call reaches a RIP-relative stub. The lazy slot is backed
    # by an undefined external symbol and a valid indirect table index.
    imports=image()
    count,length=struct.unpack_from("<II",imports,16)
    assert 32+length+80<=0x300
    struct.pack_into("<II",imports,16,count+1,length+80)
    struct.pack_into("<II",imports,32+length,0xb,80)
    struct.pack_into("<II",imports,32+length+24,3,1)
    struct.pack_into("<II",imports,32+length+56,0x720,1)
    struct.pack_into("<I",imports,0x720,3)
    data_row=32+72+(72+160)+72
    struct.pack_into("<Q",imports,data_row+40,8)
    struct.pack_into("<II",imports,data_row+64,7,0)
    struct.pack_into("<BBHQ",imports,0x634,1,0,0,0)
    imports[0x320:0x326]=bytes.fromhex("ff 25 da1c0000")
    path.write_bytes(imports)
    assert "got:_count" in str(query("--calls=entry"))
    assert "got:_count" in str(query("--asm=320"))
    assert query("--xref=got:_count")["lines"]==[{"rva":0x320,"text":"jmp got:_count"}]
    assert query("--bytes=got[_count]") == query("--bytes=2000")
    for position,value in ((0x638,4), (32+length+24,2), (32+length+28,20)):
        invalid=imports.copy()
        struct.pack_into("<I",invalid,position,value)
        path.write_bytes(invalid)
        assert "got:" not in str(query("--calls=entry"))
    struct.pack_into("<I",imports,0x720,0x80000000)
    path.write_bytes(imports)
    assert "got:" not in str(query("--calls=entry"))
    assert query("--xref=got:_count",error=True)

    path.write_bytes(image(entry=False))
    assert "no entry" in query("--asm=entry", error=True)
    assert query("--asm=invoice")["lines"][0]["rva"] == 0x300
    path.write_bytes(image(names=False))
    assert [x["rva"] for x in query("--xref=320")["lines"]] == [0x300, 0x330]
    assert query("--asm=invoice", error=True)

    for offset, value in ((4, 0x100000c), (20, 0xffffffff), (36, 0), (32+72+64, 0xffffffff),
                          (32+72+72+48, 0x400)):
        data = image()
        struct.pack_into("<I", data, offset, value)
        path.write_bytes(data)
        assert "Mach-O" in query("--asm=entry", error=True)
    data = image()
    struct.pack_into("<I", data, 0x610, 0xffffffff)
    path.write_bytes(data)
    assert query("--asm=add_tax", error=True)
    assert query("--asm=320")["lines"][-1]["text"] == "ret"


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] native Mach-O mapping, symbols, function starts and queries")
