"""Check Go buildinfo and typelink evidence on mapped PE and ELF fixtures."""

import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_go import fixture, windows

BASE = 0x400000
MAGIC = b"\xff Go buildinf:"
MOD_START = bytes.fromhex("3077af0c9274080241e1c107e6d618e6")
MOD_END = bytes.fromhex("f932433186182072008242104116d8f2")


def uvarint(n):
    result = bytearray()
    while n >= 128:
        result.append((n & 127) | 128)
        n >>= 7
    return bytes(result) + bytes([n])


def blob(minor):
    version = f"go1.{minor}.3".encode()
    module = MOD_START + (
        b"path\texample.org/order/cmd/order\nmod\texample.org/order\tv1.4.2\t\n"
        b"dep\texample.org/tax\tv2.2.1\t\nbuild\tGOARCH=amd64\n"
    ) + MOD_END
    return MAGIC + bytes([8, 2]) + bytes(16) + uvarint(len(version)) + version + uvarint(len(module)) + module


def sample(pe, minor=23, pie_sections=False):
    if pe:
        data = windows(minor >= 20)
        data.extend(bytes(0x600))
        data[0xb00:0xbc0] = data[0x880:0x940]
        data[0x800:0xa00] = bytes(0x200)
        sh = 0x98 + 240
        struct.pack_into("<IIII", data, sh + 48, 0x600, 0x2000, 0x600, 0x400)
        struct.pack_into("<IIII", data, sh + 88, 0x600, 0x3000, 0x600, 0xa00)
        build, module, raw, addr = 0xa00, 0xb00, 0x700, 0x2300
    else:
        data = fixture(minor >= 20)
        data.extend(bytes(0x2800 - len(data)))
        struct.pack_into("<H", data, 56, 5)
        struct.pack_into("<QQ", data, 64 + 2*56 + 32, 0x600, 0x600)
        struct.pack_into("<Q", data, 0x700 + 3*64 + 32, 0x200 if minor >= 20 else 0x1e0)
        for i, (flags, offset, rva, size) in enumerate(((4, 0x2000, 0x3000, 0x300),
                                                       (6, 0x2600, 0x3600, 0x200)), 3):
            struct.pack_into("<IIQQQQQQ", data, 64 + i*56, 1, flags, offset, BASE+rva, BASE+rva,
                             size, size, 0x100)
        build, module, raw, addr = 0x2600, 0x1400 if minor >= 20 else 0x1420, 0x2000, 0x3000
        if pie_sections:
            struct.pack_into("<I", data, 64 + 3*56 + 4, 6)
            struct.pack_into("<H", data, 60, 9)
            names = struct.unpack_from("<Q", data, 0x700+4*64+32)[0]
            for i, (name, address, offset, size) in enumerate((
                    (b".data.rel.ro", addr, raw, 0x280),
                    (b".data.rel.ro.typelink", addr+0x280, raw+0x280, 12),
                    (b".go.buildinfo", 0x3600, build, 0x200)), 6):
                data[0x600+names:0x600+names+len(name)+1] = name + b"\0"
                struct.pack_into("<IIQQQQIIQQ", data, 0x700+i*64, names, 1, 3,
                                 BASE+address, offset, size, 0, 0, 8, 0)
                names += len(name)+1
            struct.pack_into("<Q", data, 0x700+4*64+32, names)
    payload = blob(minor)
    data[build:build+len(payload)] = payload
    types_off = 296 if minor >= 20 else 280
    links_off = 360 if minor >= 26 else 352 if minor >= 20 else 336
    typelinks = addr+0x280
    struct.pack_into("<QQ", data, module+types_off, BASE+addr, BASE+typelinks)
    struct.pack_into("<QQQ", data, module+links_off, BASE+typelinks, 3, 3)
    struct.pack_into("<III", data, raw+0x280, 0xa0, 0, 0xe0)

    def rtype(off, size, align, kind, flags, name):
        struct.pack_into("<QQIBBBBQQII", data, raw+off, size, 0, 0, flags, align, align, kind, 0, 0, name, 0)

    def name(off, text, flags=0):
        encoded = bytes([flags]) + uvarint(len(text)) + text
        data[raw+off:raw+off+len(encoded)] = encoded

    rtype(0, 16, 8, 25, 7, 0x180)
    name(0x180, b"*main.Order")
    struct.pack_into("<QQQ", data, raw+56, BASE+addr+0x60, 2, 2)
    rtype(0xa0, 8, 8, 22, 0, 0x180)
    struct.pack_into("<Q", data, raw+0xa0+48, BASE+addr)
    rtype(0xe0, 1, 1, 1, 0, 0x190)
    name(0x190, b"bool")
    rtype(0x110, 8, 8, 25, 4, 0x1a0)
    name(0x1a0, b"main.Tax")
    name(0x1b0, b"Flag")
    name(0x1c0, b"Tax", 0x09)
    struct.pack_into("<QQQ", data, raw+0x60, BASE+addr+0x1b0, BASE+addr+0xe0, 1)
    struct.pack_into("<QQQ", data, raw+0x78, BASE+addr+0x1c0, BASE+addr+0x110, 8)
    return data, build, module, raw, addr


def check(run):
    for pe, minor in ((False, 19), (False, 23), (True, 23), (True, 26)):
        data, build, _, raw, addr = sample(pe, minor)
        summary = run(data)["go"]
        assert summary["version"] == f"go1.{minor}.3", summary
        assert summary["path"] == "example.org/order/cmd/order", summary
        assert summary["module"] == "example.org/order" and summary["module_version"] == "v1.4.2", summary
        assert "type_links" not in summary and "settings" not in summary, summary

        full = run(data, "--detail=full")["go"]
        links = full["type_links"]
        assert links["count"] == 3 and links["struct_count"] == 1, links
        order, = links["structs"]
        assert order == {
            "name": "main.Order", "at": hex(addr), "size": 16, "field_count": 2,
            "fields": [
                {"name": "Flag", "type": "bool", "offset": 1, "at": hex(addr+0x60), "embedded": False},
                {"name": "Tax", "type": "main.Tax", "offset": 8, "at": hex(addr+0x78), "embedded": True},
            ],
        }, order
        assert full["settings"] == ["GOARCH=amd64"] and full["dependencies_count"] == 1, full

        for offset, replacement in ((raw+0x78+16, 17), (raw+0x78, BASE+addr+0x280),
                                    (raw+0x78+8, BASE+addr+0x280-47)):
            invalid = data.copy()
            struct.pack_into("<Q", invalid, offset, replacement)
            result = run(invalid, "--detail=full")
            assert not result["go"]["type_links"]["structs"], result
            assert "incomplete Go type descriptors" in result["coverage"]["unresolved"], result

        invalid = data.copy()
        invalid[build + 14] = 4
        assert "go" not in run(invalid), (pe, minor)

    data, build, module, _, _ = sample(True, 27)
    result = run(data, "--detail=full")
    assert result["go"]["version"] == "go1.27.3", result
    assert "unsupported Go type layout" in result["coverage"]["unresolved"], result
    data[build:build+len(blob(27))] = blob(23)
    struct.pack_into("<Q", data, module+352+8, 3)
    struct.pack_into("<Q", data, module+352+16, 4)
    result = run(data, "--detail=full")
    assert result["go"]["type_links"]["status"] == "invalid Go type links", result

    data, build, _, _, _ = sample(False)
    payload = blob(23)
    data[build + len(payload) - len(MOD_END)] ^= 1
    result = run(data)
    assert result["go"]["version"] == "go1.23.3" and result["go"]["module_incomplete"], result
    assert "incomplete Go build information" in result["coverage"]["unresolved"], result

    data, _, _, _, _ = sample(False, pie_sections=True)
    result = run(data, "--detail=full")
    assert result["go"]["type_links"]["structs"][0]["name"] == "main.Order", result
    struct.pack_into("<I", data, 0x700+7*64, 0)  # No validated link-section extent for this writable range.
    result = run(data, "--detail=full")
    assert result["go"]["type_links"]["status"] == "unmapped Go type metadata", result


if __name__ == "__main__":
    exe = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory(prefix="dfa-go-header-") as tmp:
        path = Path(tmp) / "order.bin"

        def run(data, *options):
            path.write_bytes(data)
            result = subprocess.run([exe, path, "--json=v2", "--header", *options], capture_output=True, timeout=15)
            assert result.returncode == 0, (options, result.stdout, result.stderr)
            return json.loads(result.stdout)

        check(run)
    print("[PASS] Go buildinfo and structured field offsets in PE and ELF headers")
