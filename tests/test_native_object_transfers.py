"""Static Win64 field queries over explicitly prepared call arguments."""
import json
import os
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from test_native_callsite import run as session
from test_native_export_loop import exported as exported_image
from test_native_query import program
from test_runtime_image import BASE as DUMP_BASE, dump


class Orders:
    """Build a PE with separate leaf and nonvolatile-save unwind entries."""

    def __init__(self):
        self.code = []
        self.unwind = []
        self.next = 0x1000
        self.add("c3")  # executable entry

    def add(self, body, proof=0):
        at = self.next
        code = bytes.fromhex(body) if isinstance(body, str) else body
        self.code.append(code)
        self.unwind.append(proof)
        self.next += (len(code)+15) & ~15
        return at

    def caller(self, *parts, tail=False, valid=True, home=False, wide=False):
        start = self.next
        code = bytearray() if tail else bytearray.fromhex("53 48 83 ec 20")
        if home:
            code = bytearray.fromhex("48 89 4c 24 08 48 83 ec 28")
        if wide:
            assert not home and not tail
            code = bytearray.fromhex("48 83 ec 58")
        sites = []
        for part in parts:
            if isinstance(part, str):
                code.extend(bytes.fromhex(part))
            else:
                site = start+len(code)
                sites.append(site)
                code.append(0xe9 if tail else 0xe8)
                code.extend(struct.pack("<i", part-site-5))
        if wide:
            code.extend(bytes.fromhex("48 83 c4 58 c3"))
        elif not tail:
            code.extend(bytes.fromhex("48 83 c4 28 c3" if home else "48 83 c4 20 5b c3"))
        proof = 20 if wide else 12 if home else 0 if tail else 4
        return self.add(code, proof if valid else None), sites

    def write(self, path):
        data, _ = program(self.code)
        pdata, size = struct.unpack_from("<II", data, 0x98+136)
        raw = len(data)-size
        data.extend(bytes((1, 0, 0, 0, 1, 5, 2, 0, 5, 0x32, 1, 0x30, 1, 9, 1, 0, 9, 0x42, 0, 0)))
        data.extend(bytes((1, 4, 1, 0, 4, 0xa2, 0, 0)))
        # mov scratch,rsp followed by sub rsp,58h or push rbx / sub rsp,50h.
        data.extend(bytes((1, 7, 1, 0, 7, 0xa2, 0, 0, 1, 8, 2, 0, 8, 0x92, 4, 0x30)))
        for offset in (8, 16):
            struct.pack_into("<I", data, 0x98+240+40+offset, len(data)-raw)
        for i, at in enumerate(self.unwind):
            if at is not None:
                struct.pack_into("<I", data, raw+i*12+8, pdata+size+at)
        path.write_bytes(data)


def check_stack_transfers(exe, root):
    """Check both sides of a transfer, including the caller's return-address bias."""
    path = root/"stack_transfers.dll"
    pe = Orders()
    read = "48 8b 44 24 28 8b 40 04 c3"
    fifth = pe.add(read)
    no_unwind = pe.add(read, None)
    eighth = pe.add("48 8b 44 24 40 89 48 08 c3")
    first = pe.add("8b 41 04 c3")
    last = pe.add("48 8b 84 24 00 02 00 00 8b 40 04 c3")
    beyond = pe.add("48 8b 84 24 08 02 00 00 8b 40 04 c3")
    both = pe.add("8b 49 08 " + read)
    two = pe.add("48 8b 54 24 30 8b 52 08 " + read)
    bad = [pe.add(code + read) for code in (
        "c6 44 24 2f 00 ", "85 c9 74 05 c6 44 24 28 00 ", "48 8d 4c 24 28 ", "41 89 12 ")]
    conditional = pe.add("85 c9 74 02 31 d2 " + read)
    temp = "48 83 ec 58 48 8b 8c 24 80 00 00 00 8b 51 04 "
    finish = "89 14 04 48 8b 8c 24 80 00 00 00 89 51 08 48 83 c4 58 c3"
    fixed = pe.add(temp+"b8 04 00 00 00 48 6b c0 07 "+finish, 20)
    variable = pe.add(temp+"44 89 c0 "+finish, 20)
    overlap = pe.add(temp+"b8 80 00 00 00 "+finish, 20)
    indexed = pe.add("8b 04 91 ff c2 8b 04 91 c3")
    helpers_end = pe.next
    cases = {}

    def case(setup, helper, *want, valid=True, tail=False):
        entry, (site,) = pe.caller(setup, helper, valid=valid, tail=tail, wide=not tail)
        cases[entry] = (site, list(want))
        return entry

    store = "48 89 54 24 20 "
    save = "48 89 44 24 20 "
    incoming = "48 8b 84 24 80 00 00 00 "
    source = "*[entry_rsp+0x28]"
    access = "arg2+0x4 read32"
    case(store, fifth, access)
    case("48 89 4c 24 20", fifth, "arg1+0x4 read32")
    case("4c 89 44 24 20", fifth, "arg3+0x4 read32")
    case("48 89 d0 48 0f 45 c2 "+save, fifth, access)
    case("48 89 c8 48 0f 45 c2 "+save, fifth)
    case(store, both, "arg1+0x8 read32", access)
    case(store + "48 89 4c 24 28 ", two, "arg1+0x8 read32", access)
    case("48 8d 42 18 " + save, conditional, "arg2+0x1c read32")
    case("48 8b 42 10 48 8d 40 08 " + save, fifth, "*(arg2+0x10)+0xc read32")
    case(store + "c6 44 24 28 00", fifth, access)
    case("48 89 54 24 28", fifth, access, tail=True)
    case(store, fifth, tail=True)
    case("48 89 94 24 00 02 00 00", last, access, tail=True)
    case("48 89 94 24 08 02 00 00", beyond, tail=True)
    case(incoming + "48 8d 48 18 ", first, source+"+0x1c read32")
    case(incoming + save, fifth, source+"+0x4 read32")
    case(incoming + "48 8b 48 18 ", first, f"*({source}+0x18)+0x4 read32")
    sample = case(incoming + "48 8b 40 18 48 85 c0 74 05 48 89 44 24 38 ", eighth)
    # Only one arm stored a pointer. No evidence may cross that join.
    case("85 c9 74 05 " + store, fifth)
    passed = case(incoming + "48 8b 40 18 48 85 c0 74 0a 48 89 44 24 38 ", eighth,
                  f"*({source}+0x18)+0x8 write32")
    case(store, fixed, access, f"arg2+0x8 write32; copy@+{fixed+12:x}")
    for target in (variable, overlap):
        case(store, target, access)
    case(store, no_unwind)
    case(store, fifth, valid=False)
    for target in bad:
        case(store, target)
    for setup in ("89 54 24 20", "48 89 54 24 18", "48 89 54 24 28",
                  "48 8b 42 10 48 89 42 10 " + save, "48 8b 44 d1 08 " + save,
                  "48 8b 42 10 41 89 12 " + save, "48 8b 42 10 48 89 55 f8 " + save,
                  store+"c6 44 24 27 00", store+"66 89 4c 24 1f", store+"ff d0",
                  store+"48 83 ec 08 48 83 c4 08", store+"41 89 12"):
        case(setup, fifth)
    # The two loads use different values of EDX. Adding another helper
    # must not coalesce their otherwise identical printed operands.
    combo, sites = pe.caller(indexed, "48 8b 4c 24 30 48 89 4c 24 20", fifth, home=True)
    pe.write(path)
    for mode in ("--session", "--session-compact"):
        answer, = session(exe, path, [f"fields {combo:x}"], mode=mode)
        address = f"+0x{sites[0]:x}"
        second_site = "prev" if mode == "--session-compact" else address
        assert [(row["rva"], row["text"]) for row in answer["lines"]] == [
            (indexed, f"arg1[rdx*4]+0x0 read32 via {address}"),
            (indexed+5, f"arg1[rdx*4]+0x0 read32 via {second_site}"),
            (fifth+5, f"arg1+0x4 read32 via +0x{sites[1]:x}")], answer
        # A page must always include its first full site. An inherited
        # site must never redirect @2 to the first field's instruction.
        asm, small, tail = session(exe, path, [f"fields {combo:x}", "asm @2 1",
                                                f"fields {combo:x} 1", "next"], mode=mode)[1:]
        assert asm["lines"][0]["rva"] == indexed+5, asm
        assert small["lines"][0]["text"].endswith("via "+address), small
        expected = {"rva": indexed+5, "text": f"arg1[rdx*4]+0x0 read32 via {address}"}
        if mode == "--session":
            expected["at"] = f"0x{indexed+5:x}"
        assert tail["lines"] == [expected], tail
        entries = list(cases) + list(reversed(cases))
        rows = session(exe, path, [f"fields {ip:x} 64" for ip in entries], mode=mode)
        for ip, row in zip(entries, rows):
            site, expected = cases[ip]
            via = [t["text"] for t in row["lines"] if t["rva"] < helpers_end]
            assert [t.split(" via ")[0] for t in via] == expected, (hex(ip), expected, row)
            if via:
                assert f"+0x{site:x}" in str(row) or "scope_ref" in row, (hex(ip), row)
        cmd = f"fields {passed:x}"
        before, page, more, raw, after, other = session(
            exe, path, [f"explain {passed:x}", cmd+" 1", "next", "asm @1 1", f"explain {passed:x}",
                        f"fields {sample:x}"], mode=mode)
        assert before == after and page["limited"] and len(more["lines"]) == 1, (page, more)
        assert more["lines"][0]["rva"] == raw["lines"][0]["rva"] == eighth+5
        assert all(line["rva"] >= helpers_end for line in other["lines"])


def check_returned_objects(exe, root):
    """The returned address has to survive to a caller-side memory operand."""
    path = root/"returned_objects.dll"
    pe = Orders()
    identity = pe.add("48 89 d0 c3")
    member = pe.add("48 8d 42 08 c3")
    child = pe.add("48 8b 42 18 c3")
    shifted = pe.add("48 83 c2 10 48 8b 42 08 48 83 e8 04 c3")
    home = "48 89 54 24 10 "
    reload = "48 8b 44 24 10 c3"
    saved = pe.add(home+reload)
    fifth = pe.add("48 8b 44 24 28 c3")
    local = pe.add("48 83 ec 58 48 8b 84 24 80 00 00 00 48 83 c4 58 c3", 20)
    invalid = [pe.add(body) for body in (
        "48 89 d0 48 0f 45 c1 c3", "85 c9 74 04 48 89 d0 c3 48 89 c8 c3",
        "48 89 d0 41 89 08 c3", "48 89 d0 b4 00 c3", "89 d0 c3", "48 8d 04 ca c3",
        "65 48 8b 42 18 c3", "67 48 8b 42 18 c3", "48 8b 42 18 48 8b 40 08 c3",
        home+"c6 44 24 17 00 "+reload, "48 8b 44 24 10 c3", "48 8b 44 24 29 c3",
        "48 89 d0 48 8d 61 08 c3", "48 89 d0 c2 08 00", "48 89 d0 cc",
    )]
    invalid.append(pe.add("48 89 d0 c3", None))
    read = "8b 48 04 "
    actual = "arg2+0x4 read32"
    loaded = "*(arg2+0x18)"
    expected = {}

    def case(target, want="", after=read, before="", start=0, ptr=0, base=0, valid=True):
        entry, (site,) = pe.caller(before, target, after, wide=True, valid=valid)
        suffix = f" rax@+0x{site:x}"
        if ptr:
            suffix += f" ptr@+0x{ptr:x}"
        if base:
            suffix += f" base@+0x{entry+base:x}"
        rows = []
        if want:
            rows.append((site+5+start, want+suffix))
        expected[entry] = rows
        return entry, site

    case(identity, actual)
    case(saved, actual)
    # Different paths, the same input, via a join and distinct exits.
    case(pe.add("85 c9 74 05 48 89 d0 eb 03 48 8d 02 c3"), actual)
    case(pe.add("85 c9 74 04 48 89 d0 c3 48 8d 02 c3"), actual)
    case(pe.add("85 c9 74 07 "+home+"eb 05 "+home+reload), actual)
    case(pe.add("48 92 c3"), actual)
    case(pe.add("48 89 d0 48 0f 45 c2 c3"), actual)
    for body in ("85 c9 74 05 48 89 d0 eb 03 48 89 c8 c3",
                 "48 89 d0 85 c9 74 02 b4 00 c3",
                 "48 89 d0 85 c9 74 02 48 91 c3", "48 89 d0 86 c4 c3",
                 home+"85 c9 74 05 c6 44 24 17 00 "+reload,
                 "85 c9 74 05 48 8b 42 18 c3 48 8b 42 18 c3",
                 "48 89 d0 85 c9 74 02 ff e2 c3"):
        case(pe.add(body))
    case(member, "arg2+0xc read32")
    case(member, "arg1+0x14 read32", before="48 8d 51 08")
    case(child, loaded+"+0x4 read32", ptr=child)
    case(shifted, loaded+"+0x0 read32", ptr=shifted+4)
    case(member, loaded+"+0xc read32", before="48 8b 52 18", base=4)
    case(child, "*("+loaded+"+0x18)+0x4 read32", before="48 8b 52 18", base=4, ptr=child)
    case(identity, actual, "48 85 c0 74 03 "+read, start=5)
    case(identity, actual, "48 89 44 24 38 48 85 c0 74 08 48 8b 44 24 38 "+read, start=15)
    case(identity, actual, "49 89 c2 31 c0 41 8b 4a 04", start=5)
    store = "48 89 54 24 20 "
    for target in (fifth, local):
        case(target, actual, before=store)
        case(target, "*[entry_rsp+0x28]+0x4 read32", before="48 8b 94 24 80 00 00 00 "+store)
    for target in invalid:
        case(target, before=store)
    for before in ("", "48 89 54 24 28", "89 54 24 20", store+"c6 44 24 27 00",
                   "85 c9 74 05 "+store, store+"41 89 08"):
        case(fifth, before=before)
    for before in ("48 8b 52 18 41 89 08", "48 8b 52 18 ff d0", "b2 00", "48 0f 45 d1"):
        case(identity, before=before)
    for after in ("", "48 85 c0", "48 8d 48 04", "ff d1 "+read, "b0 00 "+read,
                  "89 c0 "+read, "48 89 44 24 38 c6 44 24 39 00 48 8b 44 24 38 "+read):
        case(identity, after=after)
    case(identity, valid=False)
    shown, (site,) = pe.caller(child, read+"89 48 04 48 89 48 08", wide=True)
    pe.write(path)
    for mode in ("--session", "--session-compact"):
        rows = session(exe, path, [f"fields {ip:x} 64" for ip in expected], mode=mode)
        for (ip, want), row in zip(expected.items(), rows):
            found = [(r["rva"], r["text"]) for r in row["lines"] if " rax@+" in r["text"]]
            assert found == want, (hex(ip), want, row)
        cmds = [f"explain {shown:x}", f"fields {shown:x} 1", "next", "asm @1 1", f"explain {shown:x}"]
        before, first, second, raw, after = session(exe, path, cmds, mode=mode)
        suffix = f" rax@+0x{site:x} ptr@+0x{child:x}"
        assert before == after and first["limited"] and " rax@+" not in str(after)
        assert first["lines"][0]["text"] == f"{loaded}+0x4 read/write32 write@+{site+8:x}"+suffix, first
        assert second["lines"][0]["text"] == loaded+"+0x8 write64"+suffix, second
        assert raw["lines"][0]["rva"] == second["lines"][0]["rva"] == site+11


def check_rsp_copies(exe, root):
    """An entry-RSP copy stays distinct from the adjusted call frame."""
    path = root/"entry_copies.dll"
    pe = Orders()
    cases = {}
    getter = pe.add("48 8b 44 24 28 c3")
    copied = pe.add("49 89 e3 48 83 ec 58 49 8b 43 28 8b 40 04 48 83 c4 58 c3", 28)
    fifth = "*[entry_rsp+0x28]+0x4 read32"
    cases[copied] = [(copied+11, fifth)]
    outer, _ = pe.caller("48 89 54 24 20", copied, wide=True)
    cases[outer] = [(copied+11, "arg2+0x4 read32")]

    def case(prefix, want="", scratch="48 89 e0 ", push=False, valid=True, call=True):
        setup = "53 48 83 ec 50 " if push else "48 83 ec 58 "
        finish = "48 83 c4 50 5b c3" if push else "48 83 c4 58 c3"
        code = bytearray.fromhex(scratch+setup+prefix)
        site = pe.next+len(code)
        if call:
            code.extend(b"\xe8"+struct.pack("<i", getter-site-5))
        code.extend(bytes.fromhex("8b 40 04 "+finish))
        entry = pe.add(code, (36 if push else 28) if valid else None)
        suffix = f" rax@+0x{site:x}" if call else ""
        cases[entry] = [(site+(5 if call else 0), want+suffix)] if want else []

    store = "48 89 50 c8 "
    direct = "48 89 54 24 20 "
    second = "arg2+0x4 read32"
    case(store, second)
    case(store, second, push=True)
    case("49 89 53 c8", second, scratch="49 89 e3 ")
    case("49 89 52 c8", second, scratch="49 89 e2 ")
    case(store+"c6 40 d0 00", second)
    case("48 8b 50 28 "+store, fifth)
    case("48 8b 94 24 80 00 00 00 "+store, fifth, push=True)
    case("48 8b 40 28", fifth, call=False)
    case("48 89 50 10 48 8b 44 24 68", second, push=True, call=False)
    case("48 89 50 28 48 8b 84 24 80 00 00 00", second, call=False)
    case("48 89 d0 48 8b 84 24 80 00 00 00", fifth, call=False)
    case(store, valid=False)
    for sequence in (store+"c6 44 24 27 00", direct+"c6 40 cf 00", store+"c6 40 c8 00",
                     "48 89 50 c0", "48 89 50 d0", "89 50 c8", "65 "+store, "67 "+store,
                     "48 83 c0 08 "+store, "48 89 d0 "+store, "b0 00 "+store, "ff d1 "+store,
                     "85 c9 74 03 48 89 d0 "+store, "85 c9 74 04 "+store):
        case(sequence)
    for sequence in ("c6 40 2f 00 48 8b 40 28", "c6 84 24 80 00 00 00 00 48 8b 40 28",
                     "48 89 44 24 20 ff d1 48 8b 84 24 80 00 00 00", "67 48 8b 40 28",
                     "65 48 8b 40 28", "b0 00 48 8b 40 28"):
        case(sequence, call=False)
    pe.write(path)
    for mode in ("--session", "--session-compact"):
        rows = session(exe, path, [f"fields {ip:x} 64" for ip in cases], mode=mode)
        for (ip, want), row in zip(cases.items(), rows):
            got = [(r["rva"], r["text"]) for r in row["lines"] if " write" not in r["text"]]
            assert got == want, (hex(ip), want, row)


def check_assignments(exe, root):
    """A store may preserve the low bits of an input or a literal."""
    path = root/"assigned_values.dll"
    pe = Orders()
    cases = {}

    def case(instructions, value="", bits=32, position=0, proof=0):
        ip = pe.add(instructions+" c3", proof)
        expected = f"arg1+0x4 write{bits}"
        if value:
            expected += "; store "+value.format(*(f"{ip+i:x}" for i in range(40)))
        cases[ip] = (ip+position, expected)

    case("89 51 04", "arg2")
    case("44 88 49 04", "arg4", 8)
    case("44 89 c0 66 89 41 04", "arg3", 16, 3)
    case("48 89 d0 45 85 c0 74 03 48 89 d0 89 41 04", "arg2", position=11)
    case("48 8b 44 24 28 89 41 04", "*[entry_rsp+0x28]", position=5)
    case("8b 44 24 30 89 41 04", "*[entry_rsp+0x30] load@+{0}", position=4)
    case("89 54 24 10 8b 44 24 10 89 41 04", "arg2", position=8)
    case("c6 41 04 ff", "0xff", 8)
    case("66 c7 41 04 34 80", "0x8034", 16)
    case("48 c7 41 04 00 00 00 80", "0xffffffff80000000", 64)
    case("48 c7 c2 00 00 00 80 48 89 51 04", "0xffffffff80000000 value@+{0}", 64, 7)
    case("ba ff ff ff ff 48 89 51 04", "0xffffffff value@+{0}", 64, 5)
    case("b8 78 56 34 12 89 c2 66 89 51 04", "0x5678 value@+{0}", 16, 7)
    case("31 c0 48 89 41 04", "0x0 value@+{0}", 64, 2)
    case("f3 0f 11 49 04", "entry.xmm1")
    case("c5 f2 10 d3 f3 0f 11 51 04", "entry.xmm3", position=4)
    case("0f 28 d1 f2 0f 11 51 04", "entry.xmm1", 64, 3)
    case("f2 0f 10 44 24 28 f2 0f 11 41 04", "*[entry_rsp+0x28] load@+{0}", 64, 6)
    case("0f 57 c9 f3 0f 11 49 04", "0x0 value@+{0}", position=3)
    case("c5 ed ef ca f2 0f 11 49 04", "0x0 value@+{0}", 64, 4)
    case("89 51 04", proof=None)
    case("88 71 04", bits=8)  # DH is not the low byte of the second input.
    case("89 d0 48 89 41 04", bits=64, position=2)
    case("48 8d 42 08 48 89 41 04", bits=64, position=4)
    case("89 51 04 89 51 04")
    for prefix in (
        "b2 00", "b6 00", "99", "0f 45 d0", "83 c2 01", "85 c0 74 02 31 d2",
        "89 54 24 10 c6 44 24 13 01 8b 54 24 10",
        "89 54 24 10 41 89 00 8b 54 24 10",
        "89 55 10 8b 55 10", "8b 54 24 18", "8b 54 24 29", "65 8b 54 24 28",
        "8b 94 24 08 02 00 00", "85 c0 74 05 c6 44 24 29 01 8b 54 24 28",
        "ba 02 00 00 00 "+"90 "*24,
    ):
        case(prefix+" 89 51 04", position=len(bytes.fromhex(prefix)))
    for prefix in ("f3 0f 59 c9", "0f 57 c8", "c5 fc 77",
                   "0f ae 0c 24", "85 c0 74 03 0f 57 c9", "f3 0f 10 4c 24 08"):
        case(prefix+" f3 0f 11 49 04", position=len(bytes.fromhex(prefix)))
    pe.write(path)
    for mode in ("--session", "--session-compact"):
        rows = session(exe, path, [f"fields {ip:x}" for ip in cases], mode=mode)
        for (ip, want), row in zip(cases.items(), rows):
            got = [(r["rva"], r["text"]) for r in row["lines"] if r["rva"] == want[0]]
            assert got == [want], (hex(ip), want, row)


def check_fixed_values(exe, root):
    """Only give a fixed scalar when all bytes are present and stable."""
    path = root/"rates.dll"
    word = 0x3fc00000
    load, store = "f3 0f 10 05", "f3 0f 11 41 04"
    tag = " (as f32 1.5)"

    def fixture(first=load, last=store, value=word, address=0x2080):
        op = bytes.fromhex(first)
        code = op+struct.pack("<i", address-0x1004-len(op))+bytes.fromhex(last+" c3")
        data = exported_image(code)
        struct.pack_into("<Q", data, 0x480, value)
        return data

    def check(data, value=None, width=32, suffix=""):
        path.write_bytes(data)
        row, = session(exe, path, ["fields 1000"])
        want = f"arg1+0x4 write{width}"
        if value is not None:
            want += f"; store 0x{value:x} load@+1000 data@+2080"+suffix
        assert [r["text"] for r in row["lines"]] == [want], (want, row)

    check(fixture(), word, suffix=tag)
    check(fixture("c5 fa 10 05", "c5 fa 11 41 04"), word, suffix=tag)
    check(fixture("f2 0f 10 05", "f2 0f 11 41 04", 1 << 63), 1 << 63, 64, " (as f64 -0.0)")
    check(fixture(value=0x7f800000), 0x7f800000)  # non-finite, keep exact bits
    check(fixture("8b 05", "89 41 04", word), word)  # integer load, no float hint
    check(fixture("48 8b 05", "48 89 41 04", 0x123456789abcdef0), 0x123456789abcdef0, 64)
    check(fixture(first="65 "+load))
    check(fixture(last="f3 0f 58 c0 "+store))
    check(fixture(address=0x20fe))
    mutable = fixture()
    struct.pack_into("<I", mutable, 0x98+240+40+36, 0xc0000040)
    check(mutable)
    iat = fixture()
    struct.pack_into("<II", iat, 0x98+112+12*8, 0x2080, 8)
    check(iat)
    relocated = fixture()
    struct.pack_into("<II", relocated, 0x98+112+5*8, 0x20c0, 12)
    struct.pack_into("<IIHH", relocated, 0x4c0, 0x2000, 12, 0xa080, 0)
    check(relocated)

    # An unused import directory may contain just a null descriptor
    # and padding. Require the entire range, including the padding.
    for size in (19, 20, 24):
        data = fixture()
        struct.pack_into("<II", data, 0x98+120, 0x20c0, size)
        if size < 20:
            check(data)
        else:
            check(data, word, suffix=tag)
    for at in (0x4c1, 0x4d6):
        changed = data.copy()
        changed[at] = 1
        check(changed)
    check(data[:0x4d5])
    partial = data.copy()
    struct.pack_into("<I", partial, 0x98+240+40+16, 0xd4)
    check(partial)  # last four bytes are only virtual zero fill

    # An absent byte in the word, descriptor or padding cannot be
    # inferred as a zero byte, even with another range right after it.
    path = path.with_suffix(".dmp")
    headers = [(DUMP_BASE, data[:0x200]), (DUMP_BASE+0x1000, data[0x200:0x300])]
    for large in (False, True):
        for cut, gap in ((0x4c7, 0), (0x482, 1), (0x4c0, 24), (0x4d2, 2), (0x4d6, 1)):
            spans = headers + [(DUMP_BASE+0x2000, data[0x400:cut]),
                               (DUMP_BASE+0x2000+cut+gap-0x400, data[cut+gap:0x500])]
            captured = dump([(DUMP_BASE, "Rates.dll")], spans, large=large)
            check(captured, word if not gap else None, suffix=tag)


def check_field_copies(exe, root):
    """Bind a scalar copy to the precise field read, including delegated copies."""
    path = root/"copied_values.dll"
    pe = Orders()
    cases = {}

    def case(body, target="arg1+0x4 write32", read=0):
        ip = pe.add(body+" c3")
        cases[ip] = [] if target is None else [f"{target}; copy@+{ip+read:x}"]
        return ip

    move = case("8b 42 08 89 41 04")
    case("0f b6 42 08 88 41 04", "arg1+0x4 write8")
    case("48 8b 52 10 8b 42 08 89 41 04", read=4)
    case("f3 0f 10 42 08 0f 28 c8 f3 0f 11 49 04")
    case("f2 0f 10 42 08 f2 0f 11 41 04", "arg1+0x4 write64")
    case("8b 42 08 85 c0 74 03 89 41 04")
    case("8b 42 08 89 44 24 10 8b 54 24 10 89 51 04")
    for code in ("8b 42 08 01 d0 89 41 04", "8b 42 08 85 c0 74 02 31 c0 89 41 04",
                 "8b 42 08 48 89 41 04", "48 8b 42 08 89 41 04", "8b 42 08 8b 42 08 89 41 04",
                 "8b 42 08 89 44 24 10 c6 44 24 13 00 8b 54 24 10 89 51 04",
                 "8b 42 08 89 45 fc 8b 55 fc 89 51 04",
                 "f3 0f 10 42 08 f3 0f 58 c0 f3 0f 11 41 04"):
        case(code, None)
    delegated, _ = pe.caller("4c 89 c1 4c 89 ca", move)
    cases[delegated] = [f"arg3+0x4 write32; copy@+{move:x}"]
    store = pe.add("89 51 04 c3")
    const = pe.add("c7 41 04 a7 00 00 00 c3")
    passed, _ = pe.caller("4c 89 c1 4c 89 ca", store)
    unknown, _ = pe.caller("4c 89 c1 31 d2", store)
    literal, _ = pe.caller("4c 89 c1", const)
    pe.write(path)
    for mode in ("--session", "--session-compact"):
        rows = session(exe, path, [f"fields {ip:x}" for ip in cases], mode=mode)
        for (ip, expected), row in zip(cases.items(), rows):
            got = [r["text"].split(" via ")[0] for r in row["lines"] if "; copy@+" in r["text"]]
            assert got == expected and row["lines"], (hex(ip), expected, row)
        rows = session(exe, path, [f"fields {ip:x}" for ip in (passed, unknown, literal, passed)], mode=mode)
        got = [row["lines"][0]["text"].split(" via ")[0] for row in rows]
        assert got == ["arg3+0x4 write32; store arg4", "arg3+0x4 write32",
                       "arg3+0x4 write32; store 0xa7", "arg3+0x4 write32; store arg4"], rows


def check_scalar_fields(exe, root):
    """A float hint requires the loaded bits to reach a numeric operand."""
    path = root/"scalar_fields.dll"
    pe = Orders()
    cases = {}
    single = "f3 0f 10 41 04 "
    double = "f2 0f 10 41 04 "
    scale = "f3 0f 59 c1 "

    def sample(code, bits=32, op="", offset=0, suffix=""):
        ip = pe.add(code+"c3")
        text = f"arg1+0x4 read{bits}"
        if op:
            text += f" f{bits} input to {op} @+{ip+offset:x}"+suffix
        cases[ip] = [(ip, text)]
        return ip

    sample(single+scale, 32, "mulss", 5)
    sample(single+"0f 28 d0 0f 57 c0 f3 0f 58 d1 ", 32, "addss", 11)
    sample("66 0f 6e 41 04 f3 0f 58 c8 ", 32, "addss", 5)
    sample(single+"c5 f2 51 d0 ", 32, "vsqrtss", 5)
    sample(single+"c4 e2 71 99 c2 ", 32, "vfmadd132ss", 5)
    sample(single+"c5 f2 10 d0 0f 57 c0 c5 ea 5c c1 ", 32, "vsubss", 12)
    sample(double+"f2 0f 2c c0 ", 64, "cvttsd2si", 5)
    sample(single+"0f 5a c0 ", 32, "cvtps2pd", 5, " (low lane)")
    sample(double+"66 0f 5a c0 ", 64, "cvtpd2ps", 5, " (low lane)")
    sample(single+"0f 58 c1 ", 32, "addps", 5, " (low lane)")
    sample(single+"85 d2 74 04 "+scale, 32, "mulss", 9)
    sample(single+"90 "*15+scale, 32, "mulss", 20)
    for suffix in (
        "", "c5 fa 51 d1 ", "f3 0f 51 c1 ",  # destination/upper lanes only
        "66 0f 2e c1 ", "66 0f 5a c0 ", "0f 5b c0 ",  # wrong width or integer input
        "0f 57 c0 "+scale, "c5 f5 ef c1 "+scale, "c5 fc 77 "+scale,
        "0f ae 0c 24 "+scale, "85 d2 74 03 0f 57 c0 "+scale, "90 "*16+scale,
        "e8 ff ff 01 00 "+scale,
    ):
        sample(single+suffix)
    sample(double+"0f 5a c0 ", 64)
    again = pe.add("8b 41 04 "+single+scale+"c3")
    cases[again] = [(again, f"arg1+0x4 read32 f32 input to mulss @+{again+8:x} load@+{again+3:x}; other read")]
    direct = pe.add(single+scale+"f3 0f 58 41 04 c3")
    cases[direct] = [(direct, f"arg1+0x4 read32 f32 input to addss @+{direct+9:x}; other read")]
    child = pe.add("48 8b 41 08 f2 0f 58 40 04 c3")
    cases[child] = [(child, "arg1+0x8 read64 ptr"), (child+4, "*(arg1+0x8)+0x4 read64 f64 input to addsd")]
    callee = pe.add("48 8b 44 24 28 f3 0f 10 40 04 f3 0f 5a c8 c3")
    outer, _ = pe.caller("48 89 54 24 20", callee, wide=True)
    cases[outer] = [(callee+5, f"arg2+0x4 read32 f32 input to cvtss2sd @+{callee+10:x}")]
    pe.write(path)
    for mode in ("--session", "--session-compact"):
        rows = session(exe, path, [f"fields {ip:x}" for ip in cases], mode=mode)
        for (ip, expected), row in zip(cases.items(), rows):
            got = [(v["rva"], v["text"]) for v in row["lines"]]
            assert got == expected, (hex(ip), expected, got)


def check_field_comparisons(exe, root):
    """Keep the actual comparison width, bit pattern and operand order."""
    path = root/"checked_items.dll"
    pe = Orders()
    cases = {}
    negative = []

    def sample(code, text, first=0):
        ip = pe.add(code+" c3")
        cases[ip] = [(ip+first, text.format(*(f"{ip+i:x}" for i in range(40))))]

    field = "arg1+0x4 read"
    sample("80 79 04 80", field+"8; cmp 0x80")
    sample("66 83 79 04 80", field+"16; cmp 0xff80")
    sample("83 79 04 ff", field+"32; cmp 0xffffffff")
    sample("48 81 79 04 00 00 00 80", field+"64; cmp 0xffffffff80000000")
    sample("8b 41 04 89 c2 31 c0 83 fa 07", field+"32; cmp 0x7@+{7}")
    sample("8a 41 04 0f b6 d0 81 fa ff 00 00 00", field+"8; cmp 0xff@+{6} (zext32)")
    sample("48 0f be 41 04 48 83 f8 f8",
           field+"8 sign-extended to 64; cmp 0xfffffffffffffff8@+{5} (sext64)")
    sample("0f b7 41 04 0f b7 c0 48 3d 00 80 00 00",
           field+"16 zero-extended to 32; cmp 0x8000@+{7} (zext64)")
    sample("ba 23 00 00 00 3b 51 04", field+"32; cmp 0x23 (left) value@+{0}", 5)
    sample("31 d2 39 51 04", field+"32; cmp 0x0 value@+{0}", 2)
    sample("ba ff ff ff ff 48 39 51 04", field+"64; cmp 0xffffffff value@+{0}", 5)
    sample("48 c7 c2 ff ff ff ff 48 39 51 04", field+"64; cmp 0xffffffffffffffff value@+{0}", 7)
    sample("66 ba 09 80 66 39 51 04", field+"16; cmp 0x8009 value@+{0}", 4)
    sample("8b 41 04 8b 51 04 83 fa 07", field+"32; cmp 0x7@+{6} load@+{3}")
    sample("8b 41 04 83 f8 01 83 f8 01 83 f8 02 83 f8 03 83 f8 04 83 f8 05",
           field+"32; cmp 0x1@+{3} 0x2@+{9} 0x3@+{12} 0x4@+{15} ...")
    sample("8b 41 04 83 f8 01 74 03 83 f8 05", field+"32; cmp 0x1@+{3} 0x5@+{8}")
    sample("8b 41 04 "+"90 "*11+"83 f8 09", field+"32; cmp 0x9@+{14}")
    for code in (
        "8b 41 04 b0 07 83 f8 02", "8b 41 04 66 83 f8 01", "0f b6 41 04 80 fc 09",
        "8b 51 04 99 83 fa 07", "8b 41 04 0f 45 c2 83 f8 05", "0f be 41 04 48 83 f8 01",
        "8b 41 04 85 d2 74 02 31 c0 83 f8 07", "8b 41 04 e8 ff ff 01 00 83 f8 02",
        "8b 41 04 "+"90 "*12+"83 f8 09", "8b 41 04 3b 42 04", "8b 41 04 83 c0 01 83 f8 03",
        "ba 01 00 00 00 b6 20 39 51 04", "83 79 04 01 0f b7 41 05", "8b 49 04 e2 03 83 f9 07",
    ):
        negative.append(pe.add(code+" c3"))
    inner = pe.add("48 8b 44 24 28 48 8b 40 10 83 78 04 05 c3")
    outer, _ = pe.caller("48 89 54 24 20", inner, wide=True)
    cases[outer] = [(inner+5, "arg2+0x10 read64 ptr"), (inner+9, "*(arg2+0x10)+0x4 read32; cmp 0x5")]
    pe.write(path)
    for mode in ("--session", "--session-compact"):
        rows = session(exe, path, [f"fields {ip:x}" for ip in [*cases, *negative]], mode=mode)
        for (ip, expected), row in zip(cases.items(), rows):
            got = [(v["rva"], v["text"]) for v in row["lines"]]
            assert got == expected, (hex(ip), expected, got)
        for ip, row in zip(negative, rows[len(cases):]):
            assert row["lines"] and "; cmp " not in str(row), (hex(ip), row)


def check_register_masks(exe, root):
    """Do not confuse a register calculation with a change to object storage."""
    path = root/"field_masks.dll"
    pe = Orders()
    cases = {}
    negative = []

    def case(body, text):
        ip = pe.add(body+" c3")
        cases[ip] = "arg1+0x4 "+text.format(*(f"{ip+i:x}" for i in range(80)))

    case("8b 41 04 83 e0 f8", "read32; and eax,0xfffffff8@+{3}")
    case("8b 41 04 89 c2 31 c0 80 e2 07", "read32; and dl,0x7@+{7} (low)")
    case("48 8b 41 04 48 83 c8 20", "read64; or rax,0x20@+{4}")
    case("0f b6 41 04 83 f0 20", "read8 zero-extended to 32; xor eax,0x20@+{4} (zext)")
    case("0f be 41 04 83 e0 3f", "read8 sign-extended to 32; and eax,0x3f@+{4} (sext)")
    case("8a 41 04 83 e0 3f", "read8; and eax,0x3f@+{3} (upper bits masked)")
    case("66 8b 41 04 a9 00 40 00 00", "read16; test eax,0x4000@+{4} (upper bits masked)")
    case("8b 41 04 8b 51 04 f6 c2 08", "read32; test dl,0x8@+{6} (low) load@+{3}")
    case("8b 41 04 a8 07 83 f8 08", "read32; test al,0x7@+{3} (low); cmp 0x8@+{5}")
    case("8b 41 04 85 d2 74 02 a8 01", "read32; test al,0x1@+{7} (low)")
    case("8b 41 04 a8 01 a8 01 a8 02 a8 03 a8 04 a8 05",
         "read32; test al,0x1@+{3} (low); test al,0x2@+{7} (low); "
         "test al,0x3@+{9} (low); test al,0x4@+{11} (low) ...")
    for code in (
        "8a 41 04 25 ff 01 00 00", "8a 41 04 83 e0 f8", "8a 41 04 83 c8 3f",
        "8a 41 04 83 f0 3f", "8a 41 04 a9 00 01 00 00", "8b 41 04 f6 c4 01",
        "8b 41 04 b0 00 a8 07", "8b 41 04 85 d2 74 02 31 c0 a8 07",
        "8b 41 04 e8 ff ff 01 00 a8 07", "8b 41 04 01 c8 a8 07",
        "8b 41 04 "+"90 "*12+"a8 01", "8b 41 04 21 d0", "8b 41 04 f7 d0 a8 01",
    ):
        negative.append(pe.add(code+" c3"))
    pe.write(path)
    for mode in ("--session", "--session-compact"):
        rows = session(exe, path, [f"fields {ip:x}" for ip in [*cases, *negative]], mode=mode)
        for (ip, want), row in zip(cases.items(), rows):
            assert [r["text"] for r in row["lines"]] == [want], (hex(ip), want, row)
        for ip, row in zip(negative, rows[len(cases):]):
            assert [r["text"] for r in row["lines"]] in (["arg1+0x4 read8"], ["arg1+0x4 read32"]), (hex(ip), row)


def check(exe, root):
    path = root/"orders.dll"
    pe = Orders()
    price = pe.add("8b 41 0c c3")
    pair = pe.add("8b 41 0c 03 42 10 c3")
    store = pe.add("89 51 0c c3")
    both_args = pe.add("8b 42 0c 89 41 0c c3")
    select = pe.add("45 85 c0 48 0f 45 ca 8b 41 08 c3")
    no_proof = pe.add("8b 41 0c c3", None)
    last = pe.add("90 "*380+"8b 41 0c c3")
    long = pe.add("90 "*381+"8b 41 0c c3")
    local = "8b 41 04 "
    copy = "48 89 d1 "
    save, restore = "48 89 cb ", "48 89 d9 "
    load = "48 8b 49 08 "
    heads = []

    def case(*parts, via=(), **options):
        ip, calls = pe.caller(*parts, **options)
        heads.append((ip, calls, via))
        return ip, calls

    first, (site,) = case(local+copy, price, via=["arg2+0xc read32"])
    case(local+"48 8d 4a 18 ", price, via=["arg2+0x24 read32"])
    case(local+"48 8d 4a f8 ", price, via=["arg2+0x4 read32"])
    case(local+"48 83 c1 08 ", store, via=["arg1+0x14 write32"])
    case(local+copy, price, tail=True, via=["arg2+0xc read32"])
    case(local+"49 89 ca "+copy+"4c 89 d2 ", pair, via=["arg2+0xc read32", "arg1+0x10 read32"])
    case(local+copy, pair, via=["arg2+0xc read32"])  # unchanged RDX is not an explicit argument
    case(save+local+restore+"48 89 da", both_args,
         via=[f"arg1+0xc read/write32 write@+{both_args+3:x}"])
    case(local+copy+"90 "*5, last, via=["arg2+0xc read32"])
    case(local+copy, long)
    case(local+copy, no_proof)
    case(local+copy, price, valid=False)
    case(local+copy+"90 "*6, price)
    case(local+"48 89 c9 ", price)
    case(local+"48 8d 09 ", price)
    case(local+"48 83 c1 00 ", price)
    case(local+"48 89 ca 99 ", pair)  # CDQ implicitly replaces EDX
    for suffix in ("b1 00", "89 d1", "31 c9", "85 d2 74 00", "48 0f 45 c8", "ff d0"):
        case(local+copy+suffix, price)

    # A fresh chain can have unrelated reads in the same caller. Its
    # entire set of links must be unique, ordered and free from writes.
    child = "*(arg1+0x8)"
    case(local+load, price, via=[child+"+0xc read32"])
    case(local+load+"48 83 c1 04", price, via=[child+"+0x10 read32"])
    case(local+load+"48 8b 49 10", store, via=["*("+child+"+0x10)+0xc write32"])
    case(local+load+"41 8b 12", price, via=[child+"+0xc read32"])
    # The helper's first register holds the child, and the next one
    # holds the original first input. The paths must never collide.
    mixed = "48 89 ca "+load
    case(local+mixed, pair, via=[child+"+0xc read32", "arg1+0x10 read32"])
    case(local+mixed+"48 83 c1 04", pair, via=[child+"+0x10 read32", "arg1+0x10 read32"])
    case(local+mixed+"41 89 02", pair, via=["arg1+0x10 read32"])
    case(local+"49 89 d2 49 8b 52 08 4c 89 d1", pair, via=["arg2+0xc read32", "*(arg2+0x8)+0x10 read32"])
    case(local+mixed, select, via=[f"(cmovnz@+0x{select+3:x} ? arg1+0x8 : {child}+0x8) read32"])
    # A previous local field was discovered by reloading an incoming
    # home. The next call has one child argument and no live root inputs.
    read_home = "48 8b 44 24 30 8b 40 04 "
    pass_home = "48 8b 4c 24 30 "+load+"31 d2 45 31 c0 45 31 c9"
    case(read_home+pass_home, price, home=True, via=[child+"+0xc read32"])
    case(read_home+"c6 44 24 37 00 "+pass_home, price, home=True)
    case(local+"48 8b 41 08 "+load, price)
    case(local+"8b 41 0b "+load, price)
    case(local+"48 8b 0c d1 ", price)
    case(local+load+"48 89 ca ", price)
    for suffix in ("41 89 02", "89 42 18", "f3 a4", "b1 00", "ff d0", "85 c0 74 00", "90 "*6):
        case(local+load+suffix, price)

    repeated, sites = pe.caller(save+local, *([restore, price]*7))
    overflow, _ = pe.caller(save+local, *([restore, price]*40))
    combined, both = pe.caller(save+local+restore, price, restore, pair)
    siblings, sibling_sites = pe.caller(save+local+"48 89 da 48 8b 4b 08", pair, "48 89 da 48 8b 4b 18", pair)
    conditional, _ = pe.caller(save+local+"48 89 c8 45 85 c0 48 0f 45 c2 8b 40 08 "+restore, price)
    targets = [pe.add(f"8b 41 {off:02x} c3") for off in range(8, 44, 4)]
    many, _ = pe.caller(save+local, *(v for helper in targets for v in (restore, helper)))
    pe.write(path)

    def run(commands, *args):
        raw = subprocess.check_output([exe, path, "--session", "--gpu=off", *args],
                                      env=dict(os.environ, DFA_CACHE=str(root/"cache")),
                                      input=("\n".join(commands)+"\n").encode(), timeout=30)
        rows = list(map(json.loads, raw.splitlines()))
        assert len(rows) == len(commands) and all("error" not in row for row in rows), rows
        return rows

    answers = run([f"fields {ip:x}" for ip, _, _ in heads])
    for (ip, calls, expected), row in zip(heads, answers):
        lines = [line["text"] for line in row["lines"]]
        assert lines[0] == "arg1+0x4 read32", (hex(ip), row)
        assert [s for s in lines if " via " in s] == [f"{s} via +0x{calls[0]:x}" for s in expected], (hex(ip), row)

    a, b, c = run([f"fields {ip:x} 128" for ip in (repeated, combined, many)])
    assert len(a["lines"]) == 2 and f"at +0x{sites[0]:x} x7" in a["scope"], a
    assert [line["text"] for line in b["lines"]] == [
        "arg1+0x4 read32", f"arg1+0xc read32 via +0x{both[0]:x} x2"], b
    assert "partial: callee budget" in c["scope"] and len(c["lines"]) == 9, c
    d, e = run([f"fields {overflow:x} 128", f"fields {conditional:x} 128"])
    assert "partial: callee budget" in d["scope"] and " x32" in d["scope"] and len(d["lines"]) == 2, d
    assert len(e["lines"]) == 3 and " via " in e["lines"][1]["text"] and "cmovnz@" in e["lines"][2]["text"], e
    # Alternate a mixed transfer and an ordinary cached call to the
    # same target. Each nested path retains its own access and call site.
    f, g, h = run([f"fields {ip:x} 128" for ip in (siblings, combined, siblings)])
    assert f == h and g == b, (f, g, h)
    assert [line["text"] for line in f["lines"] if " via " in line["text"]] == [
        f"*(arg1+0x8)+0xc read32 via +0x{sibling_sites[0]:x}",
        f"arg1+0x10 read32 via +0x{sibling_sites[0]:x} x2",
        f"*(arg1+0x18)+0xc read32 via +0x{sibling_sites[1]:x}"], f

    # The via row belongs to the helper and can be inspected by its own
    # instruction address. It must not change cached bodies or assembly.
    ip = f"{first:x}"
    before, p, q, raw, after, whole = run([f"explain {ip}", f"fields {ip} 1", "next", "asm @1 1",
                                          f"explain {ip}", f"fields {ip}"])
    assert before == after and " via " not in str(before["lines"]), (before, after)
    assert p["lines"]+q["lines"] == whole["lines"] == answers[0]["lines"]
    assert q["lines"][0]["rva"] == price and q["lines"][0]["text"] == f"arg2+0xc read32 via +0x{site:x}", q
    assert raw["lines"][0]["rva"] == price, raw
    again, body = run([f"fields {ip}", f"explain {ip}"])
    assert again == whole and body == before
    project = root/"orders.dfa"
    project.write_text(f"Order+4 u32 id\n{ip} u32 check(Order* a, Order* b)\n", encoding="utf8")
    typed, = run([f"fields {ip}"], "--project="+str(project))
    assert [line["text"] for line in typed["lines"]] == ["a->id +0x4 read32"], typed


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(sys.argv[1]).resolve(), Path(tmp))
        check_stack_transfers(Path(sys.argv[1]).resolve(), Path(tmp))
        check_returned_objects(Path(sys.argv[1]).resolve(), Path(tmp))
        check_rsp_copies(Path(sys.argv[1]).resolve(), Path(tmp))
        check_assignments(Path(sys.argv[1]).resolve(), Path(tmp))
        check_fixed_values(Path(sys.argv[1]).resolve(), Path(tmp))
        check_field_copies(Path(sys.argv[1]).resolve(), Path(tmp))
        check_scalar_fields(Path(sys.argv[1]).resolve(), Path(tmp))
        check_field_comparisons(Path(sys.argv[1]).resolve(), Path(tmp))
        check_register_masks(Path(sys.argv[1]).resolve(), Path(tmp))
    print("[PASS] explicit Win64 object transfers, aliases and paging")
