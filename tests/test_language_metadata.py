"""File-only language metadata checks. The fixtures are never executed."""

import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from test_native_dispatch_targets import relocations
from test_native_transfer_paths import BASE, program
from test_sys_class_views import elf_fixture


def rip(opcode, ip, target):
    prefix = bytes.fromhex(opcode)
    return prefix + struct.pack("<i", target - ip - len(prefix) - 4)


def pe(code):
    data = program(code)
    data.extend(bytes(0x400))
    struct.pack_into("<III", data, 0x98 + 240 + 40 + 8, 0x600, 0x2000, 0x600)
    return data


def msvc_type(data, rva, raw):
    struct.pack_into("<QQ24s", data, rva - 0x1C00, BASE + 0x2020, 0, raw)


def msvc_vftable(*, locator=0x2100, self_rva=0x2100):
    data = pe(rip("48 8D 05", 0x1000, 0x2070) + bytes.fromhex("FF 50 08 C3"))
    struct.pack_into("<QQQ", data, 0x468, BASE + locator, BASE + 0x1080, BASE + 0x1090)
    struct.pack_into("<6I", data, 0x500, 1, 0, 0, 0x2180, 0x2120, self_rva)
    struct.pack_into("<4II", data, 0x520, 0, 0, 1, 0x2130, 0x2140)
    struct.pack_into("<7I", data, 0x540, 0x2180, 0, 0, 0xFFFFFFFF, 0, 0x40, 0x2120)
    msvc_type(data, 0x2180, b".?AUShape@math@@")
    relocations(data, 0x68, 0x70, 0x78, 0x180)
    return data


def msvc_runtime(*, provider=b"VCRUNTIME140.dll", partial=False, malformed_throw=False):
    code = rip("4C 8D 05", 0x1000, 0x2180) + rip("4C 8D 0D", 0x1007, 0x21b0)
    if partial:
        code += bytes.fromhex("41 B1 00")  # A low-byte write to the type argument.
    code += rip("E8", 0x1000 + len(code), 0x1060)
    code += rip("FF 15", 0x1000 + len(code), 0x2338)
    code += rip("48 8D 15", 0x1000 + len(code), 0x2250)
    code += rip("E8", 0x1000 + len(code), 0x1070) + b"\xC3"
    data = pe(code)
    data[0x260:0x266] = rip("FF 25", 0x1060, 0x2330)
    data[0x270:0x276] = rip("FF 25", 0x1070, 0x2340)
    msvc_type(data, 0x2180, b".?AUBase@math@@")
    msvc_type(data, 0x21B0, b".?AVShape@math@@")
    struct.pack_into("<II", data, 0x98 + 120, 0x2300, 40)
    struct.pack_into("<5I", data, 0x700, 0x2350, 0, 0, 0x2370, 0x2330)
    struct.pack_into("<4Q", data, 0x750, 0x2390, 0x23B0, 0x23D0, 0)
    struct.pack_into("<32s", data, 0x770, provider)
    for offset, name in ((0x790, b"__RTDynamicCast"), (0x7B0, b"__RTtypeid"), (0x7D0, b"_CxxThrowException")):
        struct.pack_into("<H24s", data, offset, 0, name)
    struct.pack_into("<4I", data, 0x650, 0, 0, 0, 0x2260)
    struct.pack_into("<2I", data, 0x660, 1, 0x2270)
    struct.pack_into("<7I", data, 0x670, 0, 0x21B0, 1 if malformed_throw else 0, 0xFFFFFFFF, 0, 8, 0)
    return data


def rust_dispatch(*, size=16, align=8, drop=0, wrong_receiver=False, unknown_arm=False):
    code = rip("48 8D 15", 0x1000, 0x2070)
    if unknown_arm:
        code += bytes.fromhex("45 85 C0 74 03 4C 89 CA")  # Some callers pass an unknown R9.
    code += rip("E8", 0x1000 + len(code), 0x1040) + b"\xC3"
    data = pe(code)
    dispatch = (bytes.fromhex("4C 89 C1") if wrong_receiver else b"") + bytes.fromhex("FF 52 18 C3")
    data[0x240:0x240 + len(dispatch)] = dispatch
    struct.pack_into("<I", data, 0x98 + 140, 24)
    struct.pack_into("<6I", data, 0x4E0, 0x1000, 0x1000 + len(code), 0, 0x1040, 0x1040 + len(dispatch), 0)
    struct.pack_into("<4Q", data, 0x470, drop, size, align, BASE + 0x1080)
    return data


def elf_rust_dispatch(*, writable=False, relocated_align=False):
    data = elf_fixture(relative=True, call=True, variant="writable" if writable else "")
    code = rip("48 8D 35", 0x1000, 0x3180) + rip("E8", 0x1007, 0x1040) + b"\xC3"
    data[0x1000:0x1000 + len(code)] = code
    data[0x1040:0x1044] = bytes.fromhex("FF 56 18 C3")
    struct.pack_into("<3Q", data, 0x3180, 0, 0, 8)
    struct.pack_into("<QIIQ", data, 0x2400 + 5 * 24, 0x3198, 8, 0, 0x1080)
    if relocated_align:
        struct.pack_into("<QIIQ", data, 0x2400 + 6 * 24, 0x3190, 8, 0, 8)
    struct.pack_into("<Q", data, 0x3858, (7 if relocated_align else 6) * 24)
    return data


def two_slots(*, callee="48 8B 41 08 C3", between="", handler=False):
    caller = bytes.fromhex("48 83 EC 28")
    caller += rip("48 8D 05", 0x1004, 0x2070) + rip("48 8D 15", 0x100B, 0x2110)
    caller += bytes.fromhex("45 85 C0 48 0F 44 D0")
    call = 0x1000 + len(caller)
    caller += rip("E8", call, 0x1040) + bytes.fromhex("48 83 C4 28 C3")
    code = bytes.fromhex("56 48 83 EC 20 48 89 D6 FF 56 18 " + between)
    later = 0x1040 + len(code)
    code += bytes.fromhex("FF 56 20 48 83 C4 20 5E C3")
    data = pe(caller)
    data[0x240:0x240 + len(code)] = code
    first = bytes.fromhex("48 89 D0 48 0F AF 01 C3")
    second = bytes.fromhex(callee)
    data[0x280:0x280 + len(first)] = first
    data[0x290:0x290 + len(second)] = second
    data[0x2B0] = 0xC3
    struct.pack_into("<I", data, 0x98 + 140, 36 if handler else 24)
    struct.pack_into("<6I", data, 0x4E0, 0x1000, 0x1000 + len(caller), 0, 0x1040, 0x1040 + len(code), 0)
    if handler:
        struct.pack_into("<III", data, 0x4F8, 0x1090, 0x1090 + len(second), 0x2320)
        data[0x720:0x728] = bytes.fromhex("09 00 00 00 80 10 00 00")
    struct.pack_into("<5Q", data, 0x470, 0, 8, 8, BASE + 0x1080, BASE + 0x10A0)
    struct.pack_into("<5Q", data, 0x510, 0, 16, 8, BASE + 0x1090, BASE + 0x10B0)
    return data, call, later


def run(exe, root):
    def query(blob, commands, *, version=2, mode="full"):
        path = root / "metadata.bin"
        path.write_bytes(blob)
        session = "--session=full" if mode == "full" else "--session"
        result = subprocess.check_output([exe, path, f"--json=v{version}", session],
                                         input=("\n".join(commands) + "\n").encode(), timeout=20)
        return ["\n".join(row["text"] for row in answer["lines"]) for answer in map(json.loads, result.splitlines())]

    primary = "calls entry 20"
    msvc = query(msvc_vftable(), [primary])[0]
    assert "MSVC vftable +0x2070 COL +0x2100 math::Shape TypeDescriptor +0x2180" in msvc, msvc
    for broken in (msvc_vftable(locator=0x2108), msvc_vftable(self_rva=0x2108)):
        text = query(broken, [primary])[0]
        assert " -> +0x1090" in text and "MSVC vftable" not in text, text

    runtime = query(msvc_runtime(), [primary])[0]
    assert "MSVC dynamic_cast math::Base (.?AUBase@math@@ +0x2180) to math::Shape" in runtime, runtime
    assert "MSVC RTTI typeid requests the object's dynamic TypeDescriptor" in runtime, runtime
    assert "MSVC throw math::Shape (.?AVShape@math@@ +0x21b0) via ThrowInfo +0x2250" in runtime, runtime
    for option, marker in ((dict(partial=True), "MSVC dynamic_cast"),
                           (dict(provider=b"unknown.dll"), "MSVC "),
                           (dict(malformed_throw=True), "MSVC throw")):
        text = query(msvc_runtime(**option), [primary])[0]
        assert marker not in text, text

    elf = elf_fixture(relative=True, call=True)
    code = rip("48 8D 05", 0x1000, 0x3120) + bytes.fromhex("FF 50 08 C3")
    elf[0x1000:0x1000 + len(code)] = code
    itanium = query(elf, [primary])[0]
    assert "Itanium vtable address point +0x3120 _ZTI5Shape +0x3100 Shape (if locally bound)" in itanium, itanium
    name = b"_ZTV5Shape\0"
    strings = struct.unpack_from("<Q", elf, 0x3828)[0]
    elf[0x2300 + strings:0x2300 + strings + len(name)] = name
    struct.pack_into("<Q", elf, 0x3828, strings + len(name))
    struct.pack_into("<IBBHQQ", elf, 0x2200 + 5 * 24, strings, 0x11, 0, 1, 0x3110, 32)
    struct.pack_into("<9I", elf, 0x2600, 1, 6, 1, 0, 2, 3, 4, 5, 0)
    struct.pack_into("<4Q", elf, 0x3870, 4, 0x2600, 0, 0)
    struct.pack_into("<2Q", elf, 64 + 4 * 56 + 32, 144, 144)
    named = query(elf, [primary])[0]
    assert "_ZTI5Shape +0x3100 _ZTV5Shape Shape" in named, named
    struct.pack_into("<Q", elf, 0x2400 + 16, 8)  # The type-info vptr addend must use the runtime address point.
    invalid = query(elf, [primary])[0]
    assert " -> +0x1080" in invalid and "Itanium vtable" not in invalid, invalid

    rust = rust_dispatch()
    check = "possible Rust dyn Trait vtable +0x2070 (drop=null, size=16, align=8) [0x18] => +0x1080"
    for mode in ("full", "compact"):
        calls, inner, xref = query(rust, [primary, "calls rva:0x1040", "xref rva:0x1080"], mode=mode)
        assert check in calls and "+0x1040 -> +0x1080" in calls, calls
        assert check not in inner and "call [rdx+0x18]" in inner, inner
        assert "indirect-call" not in xref, xref
    drop = query(rust_dispatch(drop=BASE + 0x1090), [primary])[0]
    assert "drop=+0x1090" in drop, drop
    for bad in (dict(align=0), dict(align=3), dict(size=12), dict(size=1 << 63), dict(drop=BASE + 0x2000),
                dict(wrong_receiver=True), dict(unknown_arm=True)):
        text = query(rust_dispatch(**bad), [primary])[0]
        assert "possible Rust dyn Trait" not in text, (bad, text)
        assert (" -> +0x1080" in text) != bad.get("unknown_arm", False), (bad, text)
    assert "possible Rust dyn Trait" not in query(rust, [primary], version=1)[0]
    for offset in (0x70, 0x78, 0x80):  # Null drop, size and alignment must be loader-invariant.
        relocated = rust_dispatch()
        relocations(relocated, offset)
        text = query(relocated, [primary])[0]
        assert " -> +0x1080" in text and "possible Rust dyn Trait" not in text, text

    sysv = elf_rust_dispatch()
    calls, body = query(sysv, [primary, "explain entry 20"])
    check = "possible Rust dyn Trait vtable +0x3180 (drop=null, size=0, align=8) [0x18] => +0x1080"
    assert check in calls and check in body, (calls, body)
    for invalid in (elf_rust_dispatch(writable=True), elf_rust_dispatch(relocated_align=True)):
        calls, body = query(invalid, [primary, "explain entry 20"])
        assert check not in calls and check not in body, (calls, body)

    for between in ("", "45 85 C0 74 03"):
        twice, call, later = two_slots(between=between)
        commands = [primary, "calls rva:0x1040", f"explain rva:0x{call:x}[*]", "xref rva:0x10a0"]
        calls, generic, cases, xref = query(twice, commands)
        assert "+0x1048 -> +0x1080, +0x1090" in calls, calls
        assert f"[possible] +0x{later:x} => +0x10a0, +0x10b0 if reached after +0x1048 returns normally" in calls, calls
        assert "[possible]" not in generic and "call [rsi+0x20]" in generic, generic
        assert "+0x10a0" not in cases and "indirect-call" not in xref, (cases, xref)
        assert calls == query(twice, ["calls entry 1"])[0]
        assert "[possible]" not in query(twice, [primary], version=1)[0]
        probes = commands[1:] + ["asm func:entry 20"]
        for position in range(len(probes) + 1):
            order = probes[:position] + [primary] + probes[position:]
            assert calls == query(twice, order)[position], order

    for changes in (dict(callee="40 B6 00 C3"),                 # Clobber only SIL.
                    dict(callee="45 85 C9 74 03 40 B6 00 C3"),  # A second arm clobbers SIL.
                    dict(callee="FF E2"),                       # Unverified tail.
                    dict(callee="48 89 01 C3"),                  # Store through a possibly escaped stack address.
                    dict(handler=True),                         # Independent exception entry.
                    dict(between="40 B6 00"),                   # The wrapper changes the table after return.
                    dict(between="45 85 C0 74 03 4C 89 CE")):    # One predecessor supplies an unknown table.
        invalid, _, _ = two_slots(**changes)
        text = query(invalid, [primary])[0]
        assert "+0x1048 -> +0x1080, +0x1090" in text and "[possible]" not in text, (changes, text)

    # A RIP-relative store to mutable image data passes the ordinary
    # caller-stack alias audit. A continued pointer read needs a pure leaf.
    store = rip("C6 05", 0x1090, 0x2FFF) + bytes.fromhex("07 C3")
    invalid, _, _ = two_slots(callee=store.hex())
    section = 0x98 + 240 + 2 * 40
    struct.pack_into("<H", invalid, 0x86, 3)
    struct.pack_into("<I", invalid, 0x98 + 56, 0x4000)
    struct.pack_into("<8s6IHHI", invalid, section, b".data", 0x200, 0x3000, 0x200, 0xA00, 0, 0, 0, 0, 0xC0000040)
    invalid.extend(bytes(0x200))
    text = query(invalid, [primary])[0]
    assert "+0x1048 -> +0x1080, +0x1090" in text and "[possible]" not in text, text

    probes = ["asm func:entry 20", "explain entry 20", "calls rva:0x1040", "xref rva:0x1080"]
    expected = query(rust, [primary])[0]
    for position in range(len(probes) + 1):
        commands = probes[:position] + [primary] + probes[position:]
        assert query(rust, commands)[position] == expected, commands


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as temp:
        os.environ["DFA_CACHE"] = str(Path(temp) / "cache")
        run(sys.argv[1], Path(temp))
