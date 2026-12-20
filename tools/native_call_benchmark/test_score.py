import unittest
from collections import Counter

from capstone import Cs, CS_ARCH_X86, CS_MODE_64

from export_dfa_calls import CallAnchors, get_function, named_export_forms, same_row, unique_export_targets
from measure_call_lookup import in_group, origin_literal
from measure_call_values import values

from score import arguments, call_status, display_integer, display_key, score, visible_forms


class VisibleCallTests(unittest.TestCase):
    def test_focused_values(self):
        site = dict(target=0x1000, params=[["integer", 8], ["integer", 4]],
                    stratum="integer", consistent_registers=True)

        def parse(text):
            return values({"lines": [{"text": text}]}, 0x1010, site, {})

        self.assertEqual(parse("sub_1000(rcx,edx=7)"), {1: ("expression", 7)})
        self.assertEqual(parse("call +0x1000 [ecx=6] [prior edx=0@+0x100b]"),
                         {0: ("physical", 6), 1: ("physical", 0)})
        self.assertEqual(parse("if call(+0x1000,rdx=7).eax { [prior rcx=2@+0x1008]"),
                         {0: ("physical", 2), 1: ("physical", 7)})
        self.assertEqual(parse("call(+0x1000,rcx=rsi).eax /* in edx=1 */"), {1: ("physical", 1)})
        for bad in ("call +0x1000 [rdx=rcx] [prior edx=7@+0x1008]", "call +0x1000 [dl=1]",
                    "call +0x1000 /* edx=1 */", 'call +0x1000 [rcx=image+4 /* "[edx=7]" */]',
                    "call +0x2000 [edx=1]", "call +0x1000 [edx=2] && call +0x1000 [edx=3]",
                    "call +0x1000 [rdx=mem32[rcx]]", "sub_1000(edx=5,rcx=4)"):
            self.assertEqual(parse(bad), {}, bad)

    def test_lookup_groups(self):
        for group in ("strict", "stack"):
            self.assertFalse(in_group(None, group))
            self.assertFalse(in_group(dict(stratum="integer", strict_registers=False), group))
            self.assertFalse(in_group(dict(stratum="variadic"), group))
            self.assertEqual(in_group(dict(stratum="integer", strict_registers=True), group), group == "strict")
            self.assertEqual(in_group(dict(stratum="stack", strict_registers=False), group), group == "stack")

    def test_origin_slot(self):
        site = dict(params=[["integer", 8]] * 2, expected_registers=[2, 1],
                    registers={"1": {"constant": 0xffffffff}})

        def check(text, n=2, scope="known predecessor path", truncated=False):
            return origin_literal(site, n, [{"text": text}], scope, truncated)

        self.assertEqual(check("mov edx, -1"), "correct")
        self.assertEqual(check("mov rdx, -1"), "wrong")
        self.assertEqual(check("mov ecx, -1"), "unresolved")
        self.assertEqual(check("mov edx, -1", truncated=True), "unresolved")
        self.assertEqual(check("mov edx, -1", scope="partial"), "unresolved")
        self.assertIsNone(check("xor r8d, r8d", n=3))
        self.assertIsNone(check("xor ecx, ecx", n=1))
        site["registers"]["1"]["constant"] = 0
        self.assertEqual(check("xor edx, edx"), "correct")
        self.assertEqual(check("sub rdx, rdx"), "correct")
        self.assertEqual(check("xor edx, ecx"), "unresolved")

    def test_negated_anonymous_call(self):
        self.assertEqual(
            visible_forms("if (!sub_1540(image+0x32049,rdx,r8).al) {"),
            ([], [(0x1540, 3, "sub_1540(image+0x32049,rdx,r8)")]),
        )

    def test_projected_result_retains_address(self):
        self.assertEqual(
            visible_forms("esi=Invoice::tax(u8(3),rdx).eax /* +0x1000 */"),
            ([], [(0x1000, 2, "Invoice::tax(u8(3),rdx)")]),
        )

    def test_annotations_are_incomplete(self):
        self.assertEqual(visible_forms("call +0x20 -> item [rcx=1] [in rdx]"),
                         ([(0x20, "physical_evidence")], []))
        self.assertEqual(visible_forms("eax=call(+0x20,rcx=1).eax /* in rdx */"),
                         ([(0x20, "physical_evidence")], []))

    def test_symbolic_operators_keep_their_own_arguments(self):
        for name in ("Box::operator==", "operator++", "View<...>::iterator::operator[]",
                     "Fn::operator()", "operator new[]", "Flags::operator<<=", "Ptr::operator->*",
                     "Pair::operator,", "Num::operator<=>", "Bit::operator!"):
            with self.subTest(name=name):
                call = name + "(rbx,u32(pair(3,4)))"
                self.assertEqual(visible_forms(call + ".al /* +0x1020 */"), ([], [(0x1020, 2, call)]))
                self.assertEqual(arguments(call), ["rbx", "u32(pair(3,4))"])
                anchored = "+0x1020 -> " + call
                self.assertEqual(visible_forms(anchored), ([], [(0x1020, 2, anchored)]))
                self.assertTrue(same_row("call +0x1020 -> "+name+" [rcx=7]", "call +0x1020 [rcx=7]"))
                self.assertFalse(same_row("call +0x1020 -> "+name+" [rcx=7]", "call +0x1020 [rcx=8]"))
        for invalid in ("flags==(rcx)", "myoperator++(rcx)", '"operator==(rcx)"', "/* operator++(rdx) */"):
            self.assertEqual(visible_forms(invalid + " /* +0x1020 */"), ([], []))
        self.assertEqual(visible_forms("Value::operator==(rcx,rdx)"), ([], []))

    def test_arguments_ignore_nested_comma_and_callee_cast(self):
        self.assertEqual(arguments('((int (*)(int, int))f)(g(1, 2), "x,y")'),
                         ["g(1, 2)", '"x,y"'])

    def test_address_like_text_in_literal_is_ignored(self):
        self.assertEqual(visible_forms('rax="sub_60(3) or call +0x120"'), ([], []))
        self.assertEqual(display_key('f("x, y", /* metadata */ x)'), 'f ( "x, y" , x )')

    def test_explicit_integer_casts_have_an_exact_value(self):
        self.assertEqual(display_integer("u32(0)"), 0)
        self.assertEqual(display_integer("u8(-2)"), 254)
        self.assertEqual(display_integer("i8(255)"), -1)
        self.assertEqual(display_integer("u16(i8(255))"), 65535)
        self.assertEqual(display_integer("(uint16_t)(__int8)255"), 65535)
        self.assertEqual(display_integer("edx=i8(255)", 64), 0xFFFFFFFF)
        self.assertIsNone(display_integer("dl=0", 64))
        self.assertIsNone(display_integer("u32(1 + 2)", 64))

    def test_inconsistent_locations_are_not_reported_as_wrong_arity(self):
        row = dict(target=0x1000, stratum="integer",
                   consistent_registers=False, params=[["integer", 8]] * 3)
        record = "ok", {}, {0x2020: [(0x1000, ["rcx", "rdx"], "sub_1000(rcx,rdx)")]}, {}, {}
        self.assertEqual(call_status(record, 0x2020, row, "dfa")[0],
                         "visible_differs_from_source_count")

    def test_same_arity_does_not_hide_swapped_literals(self):
        caller, site, target = 0x2000, 0x2020, 0x1000
        truth = {str(site): dict(caller=caller, target=target, stratum="integer",
                                consistent_registers=True, strict_registers=True,
                                params=[["integer", 8]] * 2, expected_registers=[2, 1],
                                registers={"2": {"constant": 17}, "1": {"constant": 29}})}
        cases = (
            ("ns::Adjust<...>(17,29) /* +0x1000 */", {"correct": 2}),
            ("sub_1000(17,29)", {"correct": 2}),
            ("sub_1000(29,17)", {"wrong": 2}),
            ("sub_1000(dl=17,29)", {"wrong_slot": 1, "correct": 1}),
        )
        for body, constants in cases:
            with self.subTest(body=body):
                raw, completed = visible_forms(body)
                result = score(truth, {caller: ["ok", raw, body,
                                                [(site, callee, count, expression)
                                                 for callee, count, expression in completed]]}, "dfa")
                self.assertEqual(result["constants"]["historical_strict"], constants)
                kind = "wrong_slot_order" if constants.get("wrong_slot") else "correct"
                self.assertEqual(result["calls"]["historical_strict"], {kind: 1})


class NamedExportTests(unittest.TestCase):
    def test_exact_complete_and_machine_forms(self):
        names = {"measure": 0x1100}
        self.assertEqual(named_export_forms("if (!measure(rcx,rdx).eax) {", names),
                         ([], [(0x1100, 2, "measure(rcx,rdx)")]))
        self.assertEqual(named_export_forms("call measure [rcx=1] [in rdx]", names),
                         ([(0x1100, "physical_evidence")], []))
        self.assertEqual(named_export_forms("call measure", names), ([(0x1100, "raw")], []))
        self.assertEqual(named_export_forms("measure(rcx,rdx)", {}), ([], []))

    def test_aliases_and_nonisolated_names(self):
        names = unique_export_targets([("measure", 0x1100), ("measure_other", 0x1200),
                                       ("alias", 0x1200), ("collision", 0x1300), ("collision", 0x1400)])
        self.assertEqual(names, {"measure": 0x1100})
        for line in ('measure_extra(rcx)', 'module!measure(rcx)', 'call measure.extra',
                     'rax="measure(rcx)"', '/* call measure */', 'measure(rcx); measure(rdx)',
                     'call measure; call unrelated', 'measure(\nrcx)', '/* measure(rcx)'):
            with self.subTest(line=line):
                self.assertEqual(named_export_forms(line, names), ([], []))

    def test_named_claim_requires_matching_unique_machine_call(self):
        class Image:
            def __init__(self, code):
                self.code = bytes.fromhex(code)

            def get_data(self, rva, size):
                return self.code[rva - 0x1000:rva - 0x1000 + size]

        class Pages:
            def query(self, entry, limit, skip):
                rows = [{"rva": 0x1000, "text": "measure(rcx)"}, {"rva": 0x100a, "text": "ret"}]
                return {"lines": rows[skip:skip + limit], "limited": False}

        anchors = CallAnchors.__new__(CallAnchors)
        anchors.start, anchors.end = 0x1000, 0x2000
        anchors.ranges = {0x1000: 0x100b}
        anchors.disassembler = Cs(CS_ARCH_X86, CS_MODE_64)
        anchors.disassembler.detail = True
        for code, names, expected in (
            ("e8fb0000009090909090c3", {"measure": 0x1100}, [(0x1000, 0x1100, 1, "measure(rcx)")]),
            ("e8fb000000e8f6000000c3", {"measure": 0x1100}, []),
            ("e8fb0000009090909090c3", {"measure": 0x1200}, []),
            ("e8fb0000009090909090c3", {}, []),
        ):
            with self.subTest(code=code, names=names):
                anchors.pe = Image(code)
                anchors.export_names = names
                record = get_function(Pages(), anchors, 0x1000, Counter())
                self.assertEqual(record[4], expected)


if __name__ == "__main__":
    unittest.main()
