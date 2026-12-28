"""Regression tests for the cross-tool benchmark. No decompiler is required."""

from pathlib import Path
import struct
import tempfile
from types import SimpleNamespace
import unittest

from measure_fields import c_fields, dfa_fields
from measure_session import summary as session_summary
from run_modules import collect, digest, load, prepare, save, spread
from score_modules import code_reference, rate_summary, run, search_reference, stats, targeted_jump
from switch_reference import tables


class Image:
    def __init__(self, text, data=b"", writable=False):
        self.text = text
        self.data = data
        self.writable = writable

    def get_data(self, addr, size):
        return {0x1000: self.text, 0x2000: self.data}[addr][:size]

    def get_section_by_rva(self, addr):
        if addr == 0x2000:
            return SimpleNamespace(Characteristics=0x80000000 if self.writable else 0x40000000)


class ModuleTests(unittest.TestCase):
    def test_balanced_projects(self):
        def row(family, correct, total):
            return dict(family=family, tools={"dfa": {"strict": [correct, total]}})
        rows = [row("a", 900, 900), row("a", 0, 2), row("b", 0, 2), row("c", 0, 0)]
        self.assertEqual(rate_summary(rows, "strict", "dfa"),
                         dict(matched=900, count=904, macro=0.25, projects=2))
        self.assertIsNone(rate_summary(rows[-1:], "strict", "dfa")["macro"])

    def test_targeted_jump(self):
        def found(*lines):
            return targeted_jump({"lines": [dict(rva=pc, text=ins) for pc, ins in lines]},
                                 0x1020, 0x1050)

        self.assertTrue(found((0x1010, "test eax, eax"), (0x1020, "jz +0x1050")))
        self.assertTrue(found((0x1020, "loopne +0x1050")))
        self.assertFalse(found((0x1018, "jnz +0x1050"), (0x1020, "jnz +0x1051")))
        for ins in ("jmp +0x1050", "jnz +0x10501", "call +0x1050", "jmp rax ; jnz +0x1050"):
            self.assertFalse(found((0x1020, ins)))

    def test_queries(self):
        self.assertEqual(spread(range(10), 3), [0, 4, 9])
        self.assertEqual(search_reference(b"aaaa!a\0a\0a\0", ["aa", "absent"]),
                         [{(0, 0), (0, 1), (0, 2), (1, 5), (1, 7)}, set()])
        self.assertEqual(stats(range(1, 21)), (10.5, 19))
        self.assertEqual(stats([]), (None, None))

    def test_first_result_and_paging_are_separate(self):
        rows = [dict(first=i == 0, ms=ms, tokens=i + 2, limited=i == 0, empty=False, error=i == 1)
                for i, ms in enumerate((120, 2, 3))]
        result = session_summary(rows)
        self.assertEqual(result["first_ms"], 120)
        self.assertEqual(result["p95_ms"], 3)
        self.assertEqual(result["wire_tokens"], 9)
        self.assertEqual((result["error"], result["limited"]), (1, 1))
        self.assertIsNone(session_summary(rows[:1])["p95_ms"])

    def test_direct_walk(self):
        # jz to second ret. Skip the bytes after both returns.
        pe = Image(bytes.fromhex("74 02 c3 cc c3 75 f9"))
        self.assertEqual(code_reference(pe, {0x1000: 0x1007}, range(0x1000, 0x1007)),
                         ({0x1000: 2, 0x1002: 1, 0x1004: 1}, {(0x1000, 0x1000, 0x1004)}))

    def test_bounded_table(self):
        text = bytes.fromhex("83 f9 02 77 11 48 8d 15 f4 0f 00 00 48 63 04 8a 48 01 d0 ff e0 c3 c3")
        table = struct.pack("<iii", -4075, -4074, -4075)
        def run_table(data, writable=False):
            return tables(Image(text, data, writable), {0x1000: 0x1000 + len(text)})
        self.assertEqual(run_table(table), {0x1013: [0x1015, 0x1016, 0x1015]})
        self.assertEqual(run_table(table, writable=True), {})
        self.assertEqual(run_table(table[:-1]), {})
        self.assertEqual(run_table(table[:8] + bytes(4)), {})

    def test_field_queries(self):
        expected = {(1, 16, 64, "write"), (1, 16, 64, "read")}
        self.assertEqual(c_fields("int f(longlong *param_1) { param_1[2] += 1; }"), expected)
        self.assertEqual(dfa_fields({"lines": [{"text": "arg1+0x10 read/write64"}]}), expected)
        self.assertEqual(c_fields("int f(int a1, int a2) { a1 = 0; return *(_DWORD *)(a1 + 8); }"), set())
        self.assertEqual(dfa_fields({"lines": [{"text": "*[entry_rsp+0x28]+0x18 read32"},
                                               {"text": "*[entry_rsp+0x40]+0x20 write8 (first pass)"}]}),
                         {(5, 24, 32, "read")})
        self.assertEqual(dfa_fields({"lines": [{"text": "(CF ? arg2+0x8 : arg3+0x4) write32"}]}),
                         {(2, 8, 32, "write"), (3, 4, 32, "write")})
        for slot in ("20", "29"):
            with self.assertRaises(ValueError):
                dfa_fields({"lines": [{"text": f"*[entry_rsp+0x{slot}]+0x4 read32"}]})
        with self.assertRaises(ValueError):
            dfa_fields({"limited": True})

    def test_incomplete_or_changed_capture(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            binary = root / "sample.dll"
            binary.write_bytes(b"mock")
            save(root / "sample.truth.json", dict(binary_sha256=digest(binary)))
            save(root / "groups.json", {"sample": "one"})
            prepare(root, root / "groups.json")
            manifest = root / "manifest.json"
            sample, = load(manifest)
            self.assertEqual(sample["family"], "one")
            with self.assertRaisesRegex(ValueError, "Missing 3 captures"):
                run(manifest, root, root / "scores")
            with self.assertRaisesRegex(ValueError, "Unknown sample"):
                run(manifest, root, root / "scores", only=["other"])
            capture = root / "dfa" / "sample"
            capture.mkdir(parents=True)
            with self.assertRaisesRegex(FileExistsError, "Partial run"):
                collect("dfa", binary, root, sample, root)
            save(capture / "done.json", dict(sample=sample, tool="dfa", launcher_sha256=digest(binary),
                                             artifacts={"row": "invalid"}))
            (capture / "row").write_bytes(b"partial")
            with self.assertRaisesRegex(ValueError, "Stale output"):
                collect("dfa", binary, root, sample, root)
            binary.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "Changed input"):
                collect("dfa", binary, root, sample, root)


if __name__ == "__main__":
    unittest.main()
