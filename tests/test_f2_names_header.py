"""Exercise name and file-layout evidence without executing fixtures."""

import json
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

from header_fixtures import minimal_elf
from test_native_query import image

DIRS = 0x98 + 112
RDATA = 0x400
RVA = 0x2000


def directory(data, index, address, size):
    struct.pack_into("<II", data, DIRS + 8 * index, address, size)


def pe(size=0x2000):
    data = image()
    data.extend(bytes(size - 0x200))
    section = 0x98 + 240 + 40
    struct.pack_into("<IIII", data, section + 8, size, RVA, size, RDATA)
    struct.pack_into("<I", data, 0x98 + 56, RVA + size)
    return data


def ascii_at(data, offset, value):
    b = value.encode("ascii") + b"\0"
    data[RDATA + offset : RDATA + offset + len(b)] = b
    return RVA + offset


def decorated_names(run):
    def legacy(*parts):
        return "_ZN" + "".join(f"{len(part)}{part}" for part in parts) + "17habcdef0123456789E"

    long_word = "x" * 1140
    cases = {
        "_ZTSN3foo3BarE": "typeinfo name for foo::Bar",
        "_ZTIN3foo3BarE": "typeinfo for foo::Bar",
        "_ZTVN3foo3BarE": "vtable for foo::Bar",
        "_ZZ3foovE4slot": "local data foo()::slot",
        "_Z3foov": "foo",
        "_ZN3foo3barEv": "foo::bar",
        "?demo@@YAHXZ": "demo",
        "_RNvC5crate3run": "crate::run",
        "_RNCNCC5crate00": "crate::{closure}::{closure}",
        legacy("crate", "_$LT$T$u20$as$u20$Trait$GT$", "$u7b$closure$u7d$", "a$u2b$b$u5b$$u5d$"):
            "crate::<T as Trait>::{closure}::a+b[]",
        legacy("crate", "caf$ue9$$u1f980$", "module..name"): "crate::café🦀::module::name",
        legacy("crate", f"$u7b${long_word}$u7d$"): f"crate::{{{long_word}}}",
    }
    malformed = [
        "_RNvC5crate03run", "_RNCNCC5crate0", "_ZTSN3foo3Bar", "_ZTI3Foo@", "_ZTV3Foo.trailing", "_ZZ3fooE4slot", "_ZZ3foovE4slotv",
        legacy("crate", "foo$BAD$"), legacy("crate", "$u110000$"), legacy("crate", "$ud800$"),
        legacy("crate", "$u1b$"), legacy("crate", "$uZZ$"),
        legacy("crate", "good").replace("17h", "16h"), legacy("crate", "good").replace("6789E", "678zE"),
    ]
    data = pe()
    labels = sorted([*cases, *malformed])
    directory(data, 0, RVA, 0x200)
    struct.pack_into("<IIIIII", data, RDATA + 16, 1, len(labels), len(labels),
                     RVA + 0x28, RVA + 0x90, RVA + 0x100)
    offset = 0x200
    for i, label in enumerate(labels):
        struct.pack_into("<I", data, RDATA + 0x28 + 4*i, RVA + 0x1300 + 8*i)
        struct.pack_into("<I", data, RDATA + 0x90 + 4*i, ascii_at(data, offset, label))
        struct.pack_into("<H", data, RDATA + 0x100 + 2*i, i)
        offset += len(label) + 1
    rows = {row.get("raw_name", row["text"]): row
            for row in run(data, "--exports", "--native-limit=64")["lines"]}
    for raw, readable in cases.items():
        assert rows[raw]["raw_name"] == raw and rows[raw]["text"] == readable, (raw, rows[raw])
    for raw in malformed:
        assert rows[raw]["text"] == raw, (raw, rows[raw])
    assert not {row["text"] for row in run(data, "--functions", "--native-limit=30")["lines"]} & {
        cases["_ZZ3foovE4slot"], cases["_ZTVN3foo3BarE"]}


def certificate_ranges(run):
    def record(payload):
        length = 8 + len(payload)
        return struct.pack("<IHH", length, 0x200, 2) + payload + bytes((-length) % 8)

    def triage(data):
        return run(data, "--header")["triage"]

    before = b"PK\x03\x04\0\0\0\0"
    after = b"PK\x05\x06"
    records = record(b"PK\x03\x04PK\x05\x06NODE_SEA_FUSE_NODE_SEA_BLOB") + record(b"one")
    data = image()
    offset = len(data) + len(before)
    directory(data, 4, offset, len(records))
    report = triage(data + before + records + after)
    assert report["overlay_bytes"] == len(before) + len(after), report
    assert report["overlay_ranges"] == [
        {"at": "off:0x600", "bytes": len(before)},
        {"at": f"off:{offset+len(records):#x}", "bytes": len(after)},
    ], report
    assert report["certificate_table"] == {
        "at": f"off:{offset:#x}", "bytes": len(records), "status": "unverified", "entries": 2,
    }, report
    # ZIP framing cannot span the certificate. Its payload can also contain markers.
    assert not {"zip_overlay", "node_sea_marker"}.intersection(report["flags"]), report
    positive = triage(data + before + records + before + after)
    assert "zip_overlay" in positive["flags"], positive

    # A certificate exactly adjacent to the image and EOF leaves no overlay.
    base = len(data)
    directory(data, 4, base, len(records))
    report = triage(data + records)
    assert report["overlay_bytes"] == 0 and not report["overlay_ranges"], report
    for loc, size, payload, status in (
        (base, len(records) + 1, records, "out_of_bounds"),
        (base - 8, len(records), records, "overlaps_image"),
        (base + 1, len(records) - 1, records, "malformed"),
        (base, len(records), struct.pack("<I", len(records) + 1) + records[4:], "malformed"),
        (base, len(records), bytes(4) + records[4:], "malformed"),
        (base, 0, records, "malformed"),
    ):
        directory(data, 4, loc, size)
        report = run(data + payload, "--header")
        assert report["triage"]["certificate_table"]["status"] == status, report
        assert report["triage"]["overlay_bytes"] == len(payload), report
        assert "incomplete file tail classification" in report["coverage"]["unresolved"], report


def entropy_ranges(run):
    high = bytes(range(256)) * 16
    for binary, expected in ((pe(0x8000), (".rdata", "0x4000")),
                             (bytearray(minimal_elf()) + bytes(0x8000 - 0x200), ("LOAD0", "0x2000"))):
        if binary.startswith(b"MZ"):
            offset = 0x2400
        else:
            struct.pack_into("<QQ", binary, 64 + 32, len(binary), len(binary))
            offset = 0x2000
        report = run(binary, "--header")["triage"]
        assert report["local_entropy"]["high_window_count"] == 0, report
        assert report["local_entropy"]["peak_entropy"] < 7.5, report
        assert "high_windows" not in report["local_entropy"], report
        assert "pe_links" not in report, report
        binary[offset : offset + len(high)] = high
        report = run(binary, "--header")["triage"]
        assert report["entropy"] < 7.5, report
        summary = report["local_entropy"]
        assert summary["high_window_count"] == 1 and summary["peak_entropy"] == 8.0, report
        assert "high_windows" not in summary, report
        report = run(binary, "--header", "--detail=full")["triage"]
        assert report["local_entropy"]["high_windows"] == [{
            "at": f"off:{offset:#x}", "bytes": len(high), "entropy": 8.0,
            "region": expected[0], "rva": expected[1],
        }], report

    tail = run(image() + high, "--header", "--detail=full")["triage"]["local_entropy"]
    assert tail["high_windows"] == [
        {"at": "off:0x600", "bytes": len(high), "entropy": 8.0, "region": "overlay"}], tail
    short = run(image() + high[:1023], "--header", "--detail=full")["triage"]["local_entropy"]
    assert not short["high_windows"], short
    sampled = run(image() + bytes(3 << 20), "--header")["triage"]["local_entropy"]
    assert sampled["windows_examined"] < sampled["windows_available"] and not sampled["high_window_count"], sampled


def pe_links(run):
    data = pe()
    directory(data, 0, RVA, 0x180)
    struct.pack_into("<IIIIII", data, RDATA + 16, 10, 3, 0, RVA + 0x28, 0, 0)
    forward = "API-MS-WIN-Core-Test-l1-1-0.#7"
    struct.pack_into("<III", data, RDATA + 0x28, 0x1000,
                     ascii_at(data, 0x50, forward), ascii_at(data, 0xa0, "KERNEL32.Sleep"))

    directory(data, 1, RVA + 0x200, 40)
    normal = ascii_at(data, 0x500, "api-ms-win-core-test-l1-1-0.dll")
    struct.pack_into("<IIIII", data, RDATA + 0x200, RVA + 0x320, 0, 0, normal, RVA + 0x340)
    directory(data, 13, RVA + 0x260, 64)
    delayed = ascii_at(data, 0x550, "EXT-MS-WIN-Core-Test-L1-1-0.DLL")
    struct.pack_into("<IIIIIIII", data, RDATA + 0x260, 1, delayed, 0, RVA + 0x380, RVA + 0x360, 0, 0, 0)
    for offset in (0x320, 0x340, 0x360, 0x380):
        struct.pack_into("<Q", data, RDATA + offset, 0x8000000000000007)

    triage = run(data, "--header")["triage"]
    links = triage["pe_links"]
    assert triage["imports"] == 2 and links["delay_imports"] == 1 and links["complete"], triage
    assert links["forwarded_exports"] == 2 and links["api_set_contract_count"] == 2, links
    assert not {"delay_modules", "forwarders", "api_set_contracts"} & links.keys(), links
    links = run(data, "--header", "--detail=full")["triage"]["pe_links"]
    assert links["forwarders"] == [
        {"ordinal": 11, "target": forward}, {"ordinal": 12, "target": "KERNEL32.Sleep"}], links
    assert links["forwarded_exports"] == 2 and links["api_set_contract_count"] == 2, links
    assert links["delay_modules"] == ["ext-ms-win-core-test-l1-1-0.dll"], links
    assert links["api_set_contracts"] == [
        {"name": "api-ms-win-core-test-l1-1-0", "sources": ["import", "forwarded_export"]},
        {"name": "ext-ms-win-core-test-l1-1-0", "sources": ["delay_import"]},
    ], links

    ordinary = bytearray(data)
    directory(ordinary, 0, 0, 0)
    directory(ordinary, 13, 0, 0)
    summary = run(ordinary, "--header")["triage"]["pe_links"]
    assert summary == {"complete": True, "api_set_contract_count": 1}, summary
    detail = run(ordinary, "--header", "--detail=full")["triage"]["pe_links"]
    assert detail["delay_imports"] == detail["delay_module_count"] == detail["forwarded_exports"] == 0

    # The forwarder NUL is one byte past the directory. The delay table lacks its terminator.
    directory(data, 0, RVA, 0xa0 + len("KERNEL32.Sleep"))
    directory(data, 13, RVA + 0x260, 32)
    ascii_at(data, 0x500, "api-ms-win-unversioned.dll")
    report = run(data, "--header")
    links = report["triage"]["pe_links"]
    assert not links["complete"] and links["delay_imports"] == 0 and links["forwarded_exports"] == 1, links
    assert "incomplete PE link tables" in report["coverage"]["unresolved"], report
    assert links["api_set_contract_count"] == 1 and "api_set_contracts" not in links, links
    report = run(data, "--header", "--detail=full")
    links = report["triage"]["pe_links"]
    assert links["api_set_contracts"] == [
        {"name": "api-ms-win-core-test-l1-1-0", "sources": ["forwarded_export"]}], links
    assert "incomplete PE link tables" in report["coverage"]["unresolved"], report


def main(exe, folder):
    sample = folder / "sample.bin"

    def run(data, *options):
        sample.write_bytes(data)
        result = subprocess.run([exe, sample, "--json=v2", *options], capture_output=True, timeout=30)
        assert result.returncode == 0, (options, result.stdout, result.stderr)
        return json.loads(result.stdout)

    decorated_names(run)
    certificate_ranges(run)
    entropy_ranges(run)
    pe_links(run)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="dfa-f2-") as folder:
        main(Path(sys.argv[1]).resolve(), Path(folder))
