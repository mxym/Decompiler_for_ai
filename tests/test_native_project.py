"""Persistent declarations must never change the code bytes or invent a field."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from test_native_query import program
from test_native_elf import image as elf
from test_native_macho import image as macho
from cli_views import view_args


def check(exe, root):
    image = root / "books.exe"
    project = root / "账单.dfa"
    env = dict(os.environ, DFA_CACHE=str(root / "cache"))
    bodies = [
        "8b 41 08 0f af 41 0c 2b 41 10 c3",     # subtotal
        "48 8b 01 0f b7 40 04 c3",               # nested tier
        "01 51 14 c7 41 18 03 00 00 00 c3",      # two stores
        "e8 cbffffff c3",                         # calls subtotal
        "8b 41 04 c3",                            # offset mismatch
        "0f b7 41 08 c3",                         # width mismatch
        "48 8b 41 08 c3",                         # wider load
        "e8 0b000000 8b 40 08 c3",                # pointer result from load_bill
        "48 89 c8 c3",                            # load_bill
        "48 89 d1 8b 41 08 c3",                   # unrelated second parameter
        "48 85 d2 74 03 48 89 d1 8b 41 08 c3",   # disagreeing incoming pointers
        "8d 41 07 c3",                            # integer argument (hex-looking label)
    ]
    raw, offsets = program([bytes.fromhex(b) for b in bodies])
    assert offsets == list(range(0x1000, 0x10c0, 0x10))
    image.write_bytes(raw)
    source = """# Mapping reviewed by an analyst
1000 u32 subtotal(Invoice* bill)
1010 u32 read_tier(Invoice* bill)
1020 void post(Invoice* bill, u32 cents)
1030 caller ; 账单入口
1040 u32 untyped(Invoice* bill)
1050 u16 shorter(Invoice* bill)
1060 u64 longer(Invoice* bill)
1070 u32 total()
1080 Invoice* load_bill(Invoice* bill)
1090 u32 replaced(Invoice* bill, u64 other)
10a0 u32 merged(Invoice* bill, u64 other)
10b0 u32 fee(u32 n)
Invoice+0 Customer* buyer
Customer+4 u16 tier
Invoice+0x8 u32 quantity
Invoice+12 u32 price
Invoice+16 u32 rebate
Invoice+20 u32 paid
Invoice+24 u32 state
"""
    project.write_text(source, encoding="utf-8-sig")
    original = project.read_bytes()

    def query(*args, error=False, use=True):
        cmd = [exe, image, *args, "--json=v1"]
        if use:
            cmd.append("--project=" + str(project))
        p = subprocess.run(cmd, env=env, capture_output=True, timeout=30)
        if error:
            assert p.returncode == 3 and not p.stdout, p
            return json.loads(p.stderr)["error"]["message"]
        assert not p.returncode, p
        return json.loads(p.stdout)

    def body(name):
        return "\n".join(x["text"] for x in query("--explain=" + name)["lines"])

    assert body("subtotal") == "return u32(bill->quantity * bill->price - bill->rebate)"
    assert body("read_tier") == "return bill->buyer->tier"
    assert body("post") == "bill->paid += cents\nbill->state = 3\nret"
    assert "project u32 subtotal(Invoice* bill)" in query("--explain=1000")["scope"]
    assert "账单入口" in str(query("--asm=caller")["lines"])
    assert "subtotal" in str(query("--calls=caller")["lines"])
    assert "subtotal" in str(query("--explain=caller", "--detail=full")["lines"])
    assert "rax->quantity" in body("total"), body("total")
    for name in ("shorter", "longer", "untyped", "replaced"):
        assert "quantity" not in body(name), (name, body(name))
    # The evaluator may retain both paths instead of joining them. Only
    # the unchanged argument is an Invoice on the zero branch.
    assert body("merged") == "return (other == 0 ? bill->quantity : mem32[other + 8])"
    assert query("--bytes=subtotal") == query("--bytes=1000", use=False)
    assert query("--xref=subtotal")["lines"] == [{"rva": 0x1030, "text": "call // 账单入口"}]
    assert query("--xref=1000", use=False)["lines"] == [{"rva": 0x1030, "text": "call"}]
    assert query("--asm=func:read_tier")["lines"] == query("--asm=func:1010", use=False)["lines"]
    assert "n + 7" in body("name:fee")
    assert "bill" not in str(query("--explain=1000", use=False))
    assert query("--asm=fee", error=True)
    assert query("--asm=subtotal", use=False, error=True)
    cmd = [exe, image, "--json=v1", "--session", "--project=" + str(project)]
    out = subprocess.check_output(cmd, env=env, timeout=30,
                                  input=b"explain post 1\nnext\nnext\nexplain read_tier\nexplain read_tier\n")
    pages = list(map(json.loads, out.splitlines()))
    assert [p["lines"][0]["text"] for p in pages[:3]] == body("post").splitlines()
    assert pages[3]["lines"] == pages[4]["lines"]
    assert project.read_bytes() == original and image.read_bytes() == raw

    for invalid in ("Invoice+9 u32 overlap", "Invoice+32 u16 price", "1000 other_name", "2000 u32 label()",
                    "10b1 caller", "1001 u32 f(u32 n, u32 n)", "1001 u32 f(u32 a,)", "1001 x y",
                    "9999 nowhere", "1001 ; ", "1001 u32 f(missing)", "Item+0x100000000 u64 n"):
        project.write_text(source + invalid, encoding="utf-8")
        error = query("--asm=entry", error=True)
        assert "project line " + str(len(source.splitlines())+1) in error, (error, invalid)
    project.write_bytes(b"1000 title\n1001 ; \xff")
    assert "project line 2" in query("--asm=entry", error=True)
    project.unlink()
    assert "project" in query("--asm=entry", error=True)

    for data, off in ((elf(), 0x220), (macho(), 0x320)):
        data[off:off+4] = bytes.fromhex("8b 47 08 c3")
        image.write_bytes(data)
        project.write_text("add_tax u32 units(Invoice* bill)\nInvoice+8 u32 qty\n", encoding="utf-8")
        assert body("units") == body("add_tax") == "return bill->qty"
        assert "units" in str(query("--calls=invoice"))
        project.write_text("add_tax invoice", encoding="utf-8")
        assert "conflict" in query("--asm=entry", error=True)


def check_declared_arrays(exe, root):
    # Equivalent aggregate: struct Order { uint64_t key;
    #     struct { uint16_t id, data[4]; } line; };
    # This input has no debug records. The Project supplies its one field layout.
    image = root / "declared-array.exe"
    project = root / "declared-array.dfa"
    env = dict(os.environ, DFA_CACHE=str(root / "array-cache"))
    bodies = ("0f b7 41 0e c3", "0f b7 41 12 c3", "0f b7 41 0f c3",
              "8b 41 0e c3", "0f b6 41 0e c3", "0f b7 44 51 0a c3")
    raw, entries = program([bytes.fromhex(body) for body in bodies])
    image.write_bytes(raw)
    signatures = "".join(f"{entry:x} u32 read_{i}(Order* order, u64 index)\n"
                         for i, entry in enumerate(entries))
    array = "Order+0xa u16 line.data[4]\n"

    def query(mode, entry=entries[0], *, declared=True, error=False):
        cmd = [exe, image, *view_args(mode, f"{entry:x}"), "--json=v1", "--gpu=off"]
        if declared:
            cmd.append("--project=" + str(project))
        p = subprocess.run(cmd, env=env, capture_output=True, timeout=30)
        if error:
            assert p.returncode == 3 and not p.stdout, p
            return json.loads(p.stderr)["error"]["message"]
        assert p.returncode == 0, p
        return json.loads(p.stdout)

    project.write_text(signatures + array, encoding="utf-8")
    bare = query("explain", declared=False)
    assert "line.data" not in str(bare["lines"]), bare
    shown = query("explain")
    assert "project " in shown["scope"] and "order->line.data[2]" in str(shown["lines"]), shown
    assert shown["lines"][0]["rva"] == entries[0], shown
    assert query("fields")["lines"] == [{"rva": entries[0], "text": "order->line.data[2] +0xe read16"}]
    for entry in entries:
        raw_reply = query("asm func:", entry, declared=False)
        assert raw_reply["lines"][0]["rva"] == entry, raw_reply
        assert query("asm func:", entry)["lines"] == raw_reply["lines"]
    for entry in entries[1:]:  # One-past-end, misalignment, other widths, runtime subscript.
        for mode in ("explain", "fields"):
            answer = query(mode, entry)
            assert "line.data" not in str(answer["lines"]), answer

    # Adjacent storage is valid; overlap is checked in both declaration orders.
    project.write_text(signatures + array + "Order+18 u16 neighbor\n", encoding="utf-8")
    assert query("fields")["lines"] == [{"rva": entries[0], "text": "order->line.data[2] +0xe read16"}]
    overlap = "Order+14 u16 overlap\n"
    prefix = "Order+0 u16 line\n"
    for layout, reason in (
        ("Order+10 u16 line.data[0]\n", "invalid fixed scalar array"),
        ("Order+10 u16 line.data[]\n", "invalid fixed scalar array"),
        ("Order+10 u16 line.data[4\n", "expected TYPE NAME[COUNT]"),
        ("Order+10 u16 line..data[4]\n", "invalid fixed scalar array"),
        ("Order+10 u16 line.data[4][2]\n", "invalid fixed scalar array"),
        ("Order+10 u16* line.data[4]\n", "invalid fixed scalar array"),
        ("Order+10 u16 line.data[4294967296]\n", "invalid fixed scalar array"),
        ("Order+10 u16 line.data[4294967295]\n", "invalid field offset"),
        ("Order+4294967290 u16 line.data[4]\n", "invalid field offset"),
        (array + overlap, "overlapping fields"),
        (overlap + array, "overlapping fields"),
        (array + prefix, "conflicting field name"),
        (prefix + array, "conflicting field name"),
    ):
        project.write_text(signatures + layout, encoding="utf-8")
        error = query("explain", error=True)
        assert "project line " in error and reason in error, (layout, error)

    # Use different arithmetic from the DWARF case. A declaration describes
    # storage, not the extension chosen by the caller of the loaded value.
    word = "0f b7 41 0e "
    byte = "0f b6 41 06 "
    cases = (
        ("u32 plus(Word* item)", word + "83 c0 05 c3", "return u16(item->samples[2]) + 5"),
        ("u32 increment(Word* item)", word + "ff c0 c3", "return u16(item->samples[2]) + 1"),
        ("u32 getter(Word* item)", word + "c3", "return u16(item->samples[2])"),
        ("u32 signed_getter(Word* item)", "0f bf 41 0e c3", "return u32(i16(item->samples[2]))"),
        ("u32 unsigned_sum(UWord* item)", word + "83 c0 05 c3", "return item->samples[2] + 5"),
        ("u32 pair(Word* item)", word + "0f b7 51 0c 01 d0 c3", "return mem16[item + 14] + mem16[item + 12]"),
        ("u32 excess(Word* item)", word + "05 01 00 ff 7f c3", "return u32(mem16[item + 14] + 0x7fff0001)"),
        ("u32 conflict(Word* u16)", word + "83 c0 05 c3", "return mem16[u16 + 14] + 5"),
        ("void put(Word* item)", "66 c7 41 0e 07 00 c3", "item->samples[2] = 7\nret"),
        # No new byte-cast inference. Keep the raw byte unless the evaluator
        # supplied an exact cast, and never cast a write destination.
        ("u32 byte_sum(Byte* item)", byte + "83 c0 09 c3", "return mem8[item + 6] + 9"),
        ("u32 byte_getter(Byte* item)", byte + "c3", "return u8(item->flags[2])"),
        ("u32 byte_unsigned(UByte* item)", byte + "83 c0 09 c3", "return item->flags[2] + 9"),
        ("void byte_put(Byte* item)", "c6 41 06 07 c3", "item->flags[2] = 7\nret"),
        # The write to EAX zeroes the high half of RAX. A wider outer
        # conversion alone would wrongly sign-extend a typed i32 name.
        ("u64 widen(Count* item)", "8b 41 10 48 83 c0 07 c3", "return u64(u64(mem32[item + 16]) + 7)"),
        ("u64 extend(Count* item)", "48 63 41 10 c3", "return u64(i32(item->counts[2]))"),
        ("u64 read_wide(Amount* item)", "48 8b 41 10 c3", "return mem64[item + 16]"),
        ("u64 unsigned_widen(UCount* item)", "8b 41 10 48 83 c0 07 c3", "return u64(u64(item->counts[2]) + 7)"),
    )
    raw, sites = program([bytes.fromhex(body) for _, body, _ in cases])
    image.write_bytes(raw)
    layouts = ("Word+10 i16 samples[4]\nUWord+10 u16 samples[4]\n"
               "Byte+4 i8 flags[4]\nUByte+4 u8 flags[4]\n"
               "Count+8 i32 counts[4]\nUCount+8 u32 counts[4]\nAmount+0 i64 totals[4]\n")
    declarations = "".join(f"{site:x} {case[0]}\n" for site, case in zip(sites, cases))
    project.write_text(declarations + layouts, encoding="utf-8")
    for site, (declaration, _, expected) in zip(sites, cases):
        reply = query("explain", site)
        assert reply["lines"] == [{"rva": site, "text": expected}], (declaration, reply)
    for i, evidence in ((0, "samples[2] +0xe read16"), (8, "samples[2] +0xe write16"),
                        (9, "flags[2] +0x6 read8"), (12, "flags[2] +0x6 write8"),
                        (13, "counts[2] +0x10 read32"), (15, "totals[2] +0x10 read64")):
        site = sites[i]
        assert query("fields", site)["lines"] == [{"rva": site, "text": "item->" + evidence}]
        assert query("asm func:", site)["lines"] == query("asm func:", site, declared=False)["lines"]


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(sys.argv[1]).resolve()
        check(exe, Path(tmp))
        check_declared_arrays(exe, Path(tmp))
    print("[PASS] native project declarations, data flow, exact widths and pagination")
