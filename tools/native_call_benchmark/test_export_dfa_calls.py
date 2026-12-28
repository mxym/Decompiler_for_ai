"""Verify exported calls against small x64 instruction streams, never executed."""

from collections import Counter
from types import SimpleNamespace
import unittest

from capstone import Cs, CS_ARCH_X86, CS_MODE_64

from export_dfa_calls import CallAnchors, get_function, unique_export_targets


class ConditionalExports(unittest.TestCase):
    # TEST/JZ can leave the condition before either E8. The second call
    # is reachable only after the first. Both jumps land on RET.
    code = "85c0 7412 e8f7000000 85c0 7409 e8ee010000 85c0 7400 c3"
    names = (("valid", 0x1100), ("visit", 0x1200))
    mixed = "if rax && valid(rcx,u32(7)).al && sub_1200(rdi,rdx=r12).eax {"

    def extract(self, line=None, *, names=None, code=None, boundary=None, disagree=False, sources=None):
        data = bytes.fromhex(code or self.code)
        rows = [{"rva": 0x1000, "text": line or self.mixed}]
        if boundary is not None:
            rows.append({"rva": boundary, "text": "eax=0"})
        rows.append({"rva": 0x1000 + len(data) - 1, "text": "ret"})

        def query(entry, limit, skip):
            if limit == 1:
                if disagree and skip == 1:
                    return {"lines": []}
                return {"lines": rows[skip:skip + 1]}
            item = {"rva": entry, "text": "\n".join(r["text"] for r in rows)}
            if sources is not None:
                item["src"] = sources
            return {"lines": [item]}

        anchors = CallAnchors.__new__(CallAnchors)
        anchors.start, anchors.end = 0x1000, 0x2000
        anchors.ranges = {0x1000: 0x1000 + len(data)}
        anchors.export_names = unique_export_targets(self.names if names is None else names)
        anchors.disassembler = Cs(CS_ARCH_X86, CS_MODE_64)
        anchors.disassembler.detail = True
        anchors.pe = SimpleNamespace(get_data=lambda pc, n: data[pc - 0x1000:pc - 0x1000 + n])
        diag = Counter()
        record = get_function(SimpleNamespace(query=query, source_map=sources is not None), anchors, 0x1000, diag)
        self.assertEqual(record[3], "\n".join(r["text"] for r in rows))
        return record[2], record[4], diag

    def test_named_and_addressed_calls_in_either_order(self):
        for first, second, names in (
                ("valid", "sub_1200", 1), ("sub_1100", "visit", 1), ("valid", "visit", 2)):
            with self.subTest(first=first, second=second):
                line = self.mixed.replace("valid", first).replace("sub_1200", second)
                raw, calls, diag = self.extract(line)
                self.assertEqual(raw, [])
                self.assertEqual(calls, [(0x1004, 0x1100, 2, first + "(rcx,u32(7))"),
                                         (0x100d, 0x1200, 2, second + "(rdi,rdx=r12)")])
                self.assertEqual(diag["ordered_conditional_calls"], 2)
                self.assertEqual(diag["named_export_attribution"], names)

    def test_repeated_name_has_distinct_sites(self):
        line = "L1000: if (!eax || !valid(rsi).al || !valid(rdi).al) goto L1016"
        raw, calls, _ = self.extract(line, code=self.code.replace("e8ee01", "e8ee00"))
        self.assertEqual(raw, [])
        self.assertEqual(calls, [(0x1004, 0x1100, 1, "valid(rsi)"),
                                 (0x100d, 0x1100, 1, "valid(rdi)")])

    def test_preserve_snapshots_and_explicit_addresses(self):
        for raw_term in ("call(valid,ecx=7)", "call(+0x1100,ecx=7)"):
            raw, calls, _ = self.extract(f"if (!{raw_term}.al || visit(rdi).eax) ret")
            self.assertEqual(raw, [(0x1004, 0x1100, "snapshot")])
            self.assertEqual(calls, [(0x100d, 0x1200, 1, "visit(rdi)")])
        raw, calls, diag = self.extract("if (valid(rcx).al /* +0x1100 */ && visit(rax).eax) ret")
        self.assertEqual(calls, [(0x1004, 0x1100, 1, "valid(rcx)"),
                                 (0x100d, 0x1200, 1, "visit(rax)")])
        self.assertEqual(diag["named_export_attribution"], 1)

    def test_requires_unique_names_and_addresses(self):
        line = self.mixed.replace("sub_1200", "visit")
        for names in ((), self.names + (("alias", 0x1100),), self.names + (("valid", 0x1300),)):
            with self.subTest(names=names):
                self.assertEqual(self.extract(line, names=names)[:2], ([], []))
        for label in ("module!valid", "owner::valid", "valid_extra"):
            self.assertEqual(self.extract(line.replace("valid", label))[:2], ([], []))

    def test_reject_unproved_order_and_pages(self):
        for options in (
                dict(code=self.code.replace("7412", "7409")),  # bypass the first call
                dict(code=self.code.replace("7409", "74f7")),  # back edge
                dict(code=self.code.replace("e8ee010000", "ffd0909090")),  # indirect transfer
                dict(code=self.code.replace("e8ee010000", "e8ef010000")),  # wrong target
                dict(boundary=0x100d), dict(disagree=True)):
            with self.subTest(options=options):
                raw, calls, diag = self.extract(**options)
                self.assertEqual((raw, calls), ([], []))
                self.assertEqual(diag["unverified_multiple_calls"], 1)

    def test_mapped_call_on_a_reordered_or_folded_row(self):
        for line in ("valid(rcx)", "while !eax || valid(rcx).al {",
                     "if r8d && valid(rcx).al {", "edx=5; valid(rcx)"):
            with self.subTest(line=line):
                sources = [[0x1004, 0x1009], [0x1000], [0x1016]]
                raw, calls, diag = self.extract(line, boundary=0x1000, sources=sources)
                self.assertEqual(raw, [])
                self.assertEqual(calls, [(0x1004, 0x1100, 1, "valid(rcx)")])
                self.assertEqual(diag["source_calls"], 1)

    def test_mapped_calls_reject_ambiguous_or_invalid_coordinates(self):
        for group in ([], [0x1000], [0x1004, 0x100d], [0x1004, 0x1005],
                      [0x1004, 0x1004], [0x100d], [0x1004, 0x1017],
                      [0x1004, 0x1000], [None], 0x1004):
            with self.subTest(group=group):
                raw, calls, diag = self.extract("valid(rcx)", sources=[group, []])
                self.assertEqual((raw, calls), ([], []))
                self.assertEqual(diag["unverified_source_call"], 1)
        self.assertEqual(self.extract("valid(rcx)", sources=[[0x1004]])[:2], ([], []))
        indirect = self.code.replace("e8ee010000", "ffd0909090")
        self.assertEqual(self.extract("valid(rcx)", code=indirect,
                                      sources=[[0x1004, 0x100d], []])[:2], ([], []))

    def test_mapped_conflicting_rows_do_not_choose_an_answer(self):
        raw, calls, diag = self.extract("valid(rcx)\nvalid(rdx)",
                                        sources=[[0x1004], [0x1004], []])
        self.assertEqual((raw, calls), ([], []))
        self.assertEqual(diag["overlapping_source_calls"], 1)

    def test_reject_nonsequential_expressions(self):
        for form in ("valid(visit(rcx))", "valid(rcx)+visit(rdx)",
                     "r8d ? valid(rcx) : visit(rdx)", "valid(rcx) /* && */ + visit(rdx)",
                     "valid(rcx) && visit(rdx) ? 1 : 0",
                     "valid(rcx) && visit(rdx) && visit(valid(rcx))",
                     "valid(sub_1100(rcx)) && visit(rdx)"):
            with self.subTest(form=form):
                self.assertEqual(self.extract(f"if ({form}) ret")[:2], ([], []))
        self.assertEqual(self.extract("if (valid(rcx) && visit(rdx)) valid(r8)")[:2], ([], []))


if __name__ == "__main__":
    unittest.main()
