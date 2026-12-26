import unittest
from collections import Counter
from types import SimpleNamespace

from capstone import Cs, CS_ARCH_X86, CS_MODE_64
from elftools.dwarf.structs import DWARFStructs

from export_dfa_calls import CallAnchors, get_function, named_export_forms, same_row, unique_export_targets
from frame_arguments import frame_setters, literal_setters, score_frame
from ground_truth import DWARFExprParser, operand_evidence, stack_types
from measure_call_lookup import (frame_queries, in_group, origin_literal, register_literal, register_score,
                                 score_stack, stack_query)
from measure_call_values import (extra_direct, measure_extra, measure_sources, source_references,
                                 target_scores, values, vector_origin)
from operand_values import explicit_bits, extra_values, stack_origin, audit_operands

from score import arguments, call_status, display_integer, display_key, index_record, score, visible_forms


class VisibleCallTests(unittest.TestCase):
    def test_source_tasks(self):
        site = {"stratum": "stack", "params": [("integer", 8), ("float", 4),
                                               ("integer", 4), ("integer", 8), ("integer", 8)],
                "registers": {"2": {"register": 3}, "1": {"register": 6},
                              "8": {"register": 8}, "9": {"address": 0x140002000}}}
        self.assertEqual(source_references(site, "register"), {0: "rbx"})
        self.assertEqual(source_references(site, "address"), {3: 0x140002000})
        site["registers"]["8"] = {"address": 0x140002000}
        self.assertEqual(source_references(site, "address"), {3: 0x140002000})
        site["stratum"] = "variadic"
        self.assertFalse(source_references(site, "register"))

    def test_source_costs(self):
        def ask(line, kind, reference):
            row = {"slots": [], "pc": 0x1234, "target": 0x1100}
            commands = []
            answer = {"lines": [{"rva": row["pc"], "text": line}]}
            measure_sources(lambda _, cmd: commands.append(cmd), row, answer, {}, kind, reference, 0x140000000)
            return row["slots"], commands

        refs = {0: "rbx", 1: "r12", 2: "r14", 3: "rdi"}
        self.assertEqual(ask("sub_1100(rbx,u32(r12d),r8,entry.rcx)", "register", refs),
                         ([[1, "direct", "match"], [2, "direct", "match"], [3, "origin", "requested"],
                           [4, "direct", "expression"]], ["origin rva:1234,r8"]))
        self.assertEqual(ask("call +0x1100 [in cl=r14b] [prior rdx=r12@+0x1230]", "register",
                             {0: "rbx", 1: "r12"}),
                         ([[1, "direct", "different"], [2, "direct", "match"]], []))
        self.assertEqual(ask("call +0x1100 [in rdx=image+0x3000] [prior rdx=image+0x4000@+0x122a]",
                             "address", {1: 0x140003000}),
                         ([[2, "origin", "requested"]], ["origin rva:1234,rdx"]))
        self.assertEqual(ask("call +0x1100 [prior rdx=image+0x4000@+0x122a]", "address", {1: 0x140004000}),
                         ([[2, "direct", "match"]], []))
        self.assertEqual(ask("sub_1100([image+0x4000])", "address", {0: 0x140004000}),
                         ([[1, "origin", "requested"]], ["origin rva:1234,rcx"]))

    def test_operand_audit_separate_from_arity(self):
        site = {"params": [("integer", 8), ("float", 4), ("integer", 8), ("integer", 8),
                           ("integer", 8), ("integer", 4)]}
        args = ["rcx", "xmm0.f64", "r8", "r9", "mem32[rsp+40]", "mem32[rsp+32]=1"]
        rows = [(0x1000, args, "")] * 2
        self.assertEqual(list(audit_operands(rows, site)), [
            (1, ["xmm_position", "xmm_precision"]), (4, ["stack_narrow", "stack_position"]),
            (5, ["stack_position"])])
        args[1], args[4], args[5] = "f32(1)", "u32(17)", "xmm3.f32"
        site["stack_types"] = {"32": ("integer", 4)}
        self.assertEqual(list(audit_operands(rows, site)), [(1, []), (4, [])])
        args[0] = "xmm0.f64"
        self.assertEqual(dict(audit_operands(rows, site))[0], ["xmm_type"])

    def test_stack_float_audit(self):
        site = {"params": [("integer", 8)] * 6 + [("float", 8), ("float", 4)],
                "stack_types": {"32": ("float", 4)}}
        args = ["rcx", "rdx", "r8", "r9", "f32(1)", "f64(0)", "f32(-0.0)", "f32(0.1)"]
        self.assertEqual(list(audit_operands([(0x1000, args, "")], site)), [
            (4, []), (5, ["stack_type"]), (6, ["stack_precision"]), (7, [])])

    def test_last_register_writer(self):
        decoder = Cs(CS_ARCH_X86, CS_MODE_64)
        decoder.detail = True

        def writes(tail, labels=()):
            code = bytes.fromhex("ba ff ff ff ff " + tail)
            return literal_setters(list(decoder.disasm(code, 0x1000)), labels)

        self.assertEqual(writes("45 31 c0"), {1: 0xffffffff, 2: 0})
        self.assertEqual(writes("48 c7 c2 ff ff ff ff"), {1: (1 << 64) - 1})
        self.assertEqual(writes("29 d2"), {1: 0})
        self.assertEqual(writes("31 c9", {0x1005}), {0: 0})
        for tail in ("b6 00", "48 99", "89 c2", "ff d0", "75 00"):
            self.assertEqual(writes(tail), {}, tail)

    def test_selected_register_literal(self):
        def select(*lines, index=1):
            answer = {"lines": [{"rva": 0x1020, "text": line} for line in lines]}
            return register_literal(answer, 0x1000, {}, index)

        self.assertEqual(select("sub_1000(rcx,edx=7)"), ("expression", 7))
        self.assertEqual(select("sub_1000(rcx,0)"), ("expression", 0))
        self.assertIsNone(select("sub_1000(rcx,-1)"))
        self.assertIsNone(select("sub_1000(rcx,0x10000000000000000)"))
        self.assertEqual(select("sub_1000(rcx,rdx=-1)"), ("expression", (1 << 64) - 1))
        self.assertEqual(select("call +0x1000 [edx=-1]"), ("physical", 0xffffffff))
        self.assertEqual(select("call +0x1000 [in edx=7]"), ("physical", 7))
        self.assertEqual(select("call +0x1000 [prior r9d=4@+0x1010]", index=3), ("physical", 4))
        self.assertIsNone(select("sub_1000(rcx,1)", "sub_1000(rcx,1)"))
        for line in ("sub_1000(edx=1,2)", "sub_1000(rcx,ecx=1)", "sub_1000(rcx,rdx)",
                     "sub_1000(rcx,dl=1)", "sub_1000(7)", "sub_1001(rcx,7)",
                     "call +0x1000 [edx=7,dh=0]", "call +0x1000 [dx=1]",
                     "call +0x1000 [edx=7] [prior rdx=1@+0x1010]",
                     "sub_1000(rcx,7); sub_1000(rcx,7)"):
            self.assertIsNone(select(line), line)

    def test_register_reference_width(self):
        direct = ("physical", 0xffffffff)
        site = dict(params=[["integer", 4]], expected_registers=[2], registers={"2": {"constant": -1}})
        self.assertEqual(register_score(site, 1, direct), "correct")
        self.assertEqual(register_score(site, 2, direct), "no_reference")
        self.assertEqual(register_score(dict(site, registers={}), 1, direct), "no_reference")
        for kind, width, result in (("integer", 8, "wrong"), ("float", 4, "no_reference")):
            self.assertEqual(register_score(dict(site, params=[[kind, width]]), 1, direct), result)

    def test_adjacent_identical_calls_have_distinct_sites(self):
        op = "sub_400(rcx,7)"
        sites = [0x20, 0x25, 0x2a]
        claims = [(pc, 0x400, 2, op) for pc in sites]
        for body, valid in (("\n".join([op] * 3), True),
                            (op + "; " + op + "\n" + op, True),
                            (op + "\n" + op, False),
                            (op + "\n" + op + "\nx" + op, False),
                            (op + "\n" + op + "\n/* " + op + " */", False)):
            _, _, visible, hidden, _ = index_record(("ok", [], body, claims), "dfa")
            self.assertEqual(list(visible), sites if valid else [], body)
            self.assertEqual(list(hidden), [] if valid else sites, body)

    def test_stack_and_typed_operands(self):
        def arg(location, value):
            return SimpleNamespace(tag="DW_TAG_call_site_parameter", attributes={
                "DW_AT_location": SimpleNamespace(value=list(bytes.fromhex(location))),
                "DW_AT_call_value": SimpleNamespace(value=list(bytes.fromhex(value))),
            })

        rows = [arg("61", "a4 01 04 00 00 00 80"),  # XMM0, negative zero
                arg("77 20", "31"), arg("77 28", "33"), arg("77 28", "34"),
                arg("77 c0 00", "32"),  # signed LEB128 +64
                arg("77 18", "35"), arg("77 21", "36"), arg("76 20", "37"),
                arg("77 30 06", "38"), arg("77 38", "31 32 22")]
        parser = DWARFExprParser(DWARFStructs(True, 32, 8, dwarf_version=5))
        regs, other, stack = operand_evidence(SimpleNamespace(iter_children=lambda: iter(rows)), parser)
        self.assertEqual(regs, {17: {"typed_bytes": "00000080"}})
        self.assertEqual(len(other), len(rows)-1)
        self.assertEqual(stack, {32: {"constant": 1}, 64: {"constant": 2}, 56: {}})

    def test_extra_call_values(self):
        site = dict(target=0x1000, params=[["float", 4], ["integer", 4], ["integer", 8],
                                         ["integer", 8], ["integer", 4], ["float", 8]],
                    stratum="float", registers={"17": {"typed_bytes": "00000080"}},
                    stack_at_rsp={"32": {"constant": -1}, "40": {"typed_bytes": "000000000000f03f"}})
        todo = extra_values(site)
        self.assertEqual(todo, {0: 0x80000000, 4: 0xffffffff, 5: 0x3ff0000000000000})
        self.assertEqual(extra_values(dict(site, stratum="variadic")), {})
        self.assertNotIn(0, extra_values(dict(site, other_locations=[[0x61]])))
        self.assertEqual(extra_values(dict(site, registers={"17": {"typed_bytes": "0000"}})),
                         {4: 0xffffffff, 5: 0x3ff0000000000000})
        self.assertEqual(explicit_bits("f32(-0.0)"), (32, 0x80000000))
        for bad in ("1", "f32(1+2)", "f64(1e999)", "f32(nan)", "f32(1e39)", "u32(eax)"):
            self.assertIsNone(explicit_bits(bad))

        def answer(line):
            return {"lines": [{"text": line}]}

        def probe(line, request=None):
            row = {"pc": 0x1010, "file": "a", "target": 0x1000, "slots": []}
            measure_extra(request, row, answer(line), site, {}, todo)
            return row

        physical = ("call +0x1000 [edx=4] [prior xmm0.f32=-0.0@+0x1002,"
                    "mem64[rsp+32]=0xffffffff@+0x1004,mem64[rsp+40]=0x3ff0000000000000@+0x1008]")
        row = probe(physical)
        self.assertEqual(row["slots"], [[i, "physical", "correct"] for i in (1, 5, 6)])
        doubled = physical.replace("[edx=4]", "[xmm0=0,mem32[rsp+32]=1]")
        self.assertEqual(extra_direct(answer(doubled), 0x1010, site, {}), {5: ("physical", 64, todo[5])})
        changed = probe("sub_1000(f32(0),4,r8,r9,u8(255),f64(1))")
        self.assertEqual([status for _, _, status in changed["slots"]], ["wrong", "narrow", "correct"])
        self.assertEqual(probe("sub_1000(f64(0),4,r8,r9,u32(0),f64(1))")["slots"][0][-1], "wide")
        self.assertEqual(extra_direct(answer("sub_1000(f32(-0.0))"), 0x1010, site, {}), {})
        reply = dict(answer("movss xmm0,mem ; image+0x2010 = -0.0"),
                     scope="xmm0.f32; known predecessor path")
        self.assertIsNone(vector_origin(dict(reply, limited=True), "xmm0.f32", 32))
        self.assertIsNone(vector_origin(reply, "xmm1.f32", 32))

        def ask(row, command):
            self.assertEqual(command, "origin rva:1010,xmm0.f32")
            return reply

        followed = probe("call +0x1000", ask)
        self.assertEqual(followed["slots"], [[1, "origin", "correct"], [5, "stack", "unresolved"],
                                              [6, "stack", "unresolved"]])
        metrics = target_scores([row, row, dict(followed, file="b")])
        self.assertEqual(metrics["xmm"]["direct"], 0.5)
        self.assertEqual(metrics["xmm"]["correct"], 1)
        self.assertEqual(metrics["stack_float"]["correct"], 0.5)

    def test_selected_stack_position(self):
        def answer(line):
            return {"lines": [{"text": line}]}

        site = dict(stratum="stack", params=[["integer", 4]] * 5 + [["integer", 8]],
                    registers={}, stack_at_rsp={"32": {"constant": 7}, "40": {"constant": -1}})
        row = dict(pc=0x2100, target=0x92, slot=5, status="correct", ns=[])
        result = stack_query(self.fail, row, answer("sub_92(a,b,c,d,u32(7))"), {}, 32)
        self.assertEqual(result, ("expression", 7, True))
        score_stack(row, site, result)
        self.assertEqual(row["stack_value"], "correct")
        row["status"] = "under_arity"
        score_stack(row, site, result)
        self.assertEqual(row["stack_value"], "unresolved")
        result = stack_query(self.fail, row, answer("call +0x92 [mem64[rsp+32]=0x100000009]"), {}, 32)
        self.assertEqual(result, ("physical", 9, True))
        score_stack(row, site, result)
        self.assertEqual(row["stack_value"], "wrong")

        def ask(command):
            self.assertEqual(command, "origin rva:2100,mem64[rsp+40]")
            return dict(answer("u64(-1)"), scope="mem64[rsp+40]; known predecessor path; branch")

        row["slot"] = 6
        for line in ("sub_92(a,b,c,d,u64(7),u32(8))", "call +0x92 [mem64[rsp+32]=9]",
                     "call +0x92 [mem64[rsp+40]=1,mem64[rsp+40]=2]", "call +0x91 [mem64[rsp+40]=1]"):
            result = stack_query(ask, row, answer(line), {}, 64)
            self.assertEqual(result, ("origin", (1 << 64) - 1, False))
            score_stack(row, site, result)
            self.assertEqual(row["stack_value"], "path")
        score_stack(row, dict(site, stack_at_rsp={}), result)
        self.assertEqual(row["stack_value"], "no_reference")
        score_stack(row, dict(site, stack_types={"40": ["integer", 4]}), result)
        self.assertFalse(row["has_slot"])

    def test_stack_follow_store(self):
        def run(lines, follow=True, unresolved=True):
            commands = []
            row = dict(slot=5, pc=0x2000, target=0x1000, ns=[])

            def ask(command):
                commands.append(command)
                if len(commands) == 1:
                    return dict(lines=lines, scope="earlier source unresolved" if unresolved else "")
                if len(commands) == 2:
                    return dict(lines=[dict(text="mov r12d, 7")], limited=True)
                return dict(lines=[dict(text="entry rcx")])

            score = stack_query(ask, row, {}, {}, 32, follow)
            return commands, row, score

        store = dict(rva=0x1ff0, text="mov [rsp+0x20], r12d")
        commands, row, score = run([store])
        self.assertEqual(commands, ["origin rva:2000,mem32[rsp+32]", "origin rva:1ff0,r12d", "next"])
        self.assertEqual(row["follow_store"], "r12d")
        self.assertEqual(row["source_rows"], 3)
        self.assertEqual(score, run([store], follow=False)[2])
        self.assertIsNone(score[1])
        for commands, row, _ in (run([store], False), run([store], unresolved=False), run([store, store]),
                                 run([dict(store, text="mov [rsp+0x20], xmm0")]),
                                 run([dict(store, text="mov [rsp+0x20], r12d ; from +0x1010")])):
            self.assertEqual(len(commands), 1)
            self.assertNotIn("follow_store", row)

    def test_concrete_stack_width_and_origin(self):
        def formal(location):
            type_die = SimpleNamespace(tag="DW_TAG_base_type", offset=10, attributes={
                "DW_AT_encoding": SimpleNamespace(value=7), "DW_AT_byte_size": SimpleNamespace(value=4)})
            return SimpleNamespace(tag="DW_TAG_formal_parameter", offset=20,
                                   get_DIE_from_attribute=lambda _: type_die, attributes={
                                       "DW_AT_location": SimpleNamespace(value=location), "DW_AT_type": type_die})

        parser = DWARFExprParser(DWARFStructs(True, 32, 8, dwarf_version=5))
        children = [formal([0x91, 0x28]), formal([0x91, 0x20]), formal([0x91, 0x20]),
                    formal([0x91, 0x30, 0x06]), formal(721)]
        target = SimpleNamespace(attributes={"DW_AT_frame_base": SimpleNamespace(value=[0x9c])},
                                 iter_children=lambda: iter(children))
        self.assertEqual(stack_types(target, parser, {32, 40, 48}), {40: ("integer", 4)})
        target.attributes.clear()
        self.assertEqual(stack_types(target, parser, {40}), {})
        site = dict(target=0x1000, params=[["integer", 8]] * 6, stratum="stack",
                    stack_types={"40": ["integer", 4]}, stack_at_rsp={"40": {"constant": -1}})
        self.assertEqual(extra_values(site), {5: 0xffffffff})
        operand = "mem32[rsp+40]"
        reply = dict(scope=operand + "; known predecessor path", lines=[{"text": "u32(0xffffffff) ; from +0x1000"}])
        self.assertEqual(stack_origin(reply, operand, 32), (0xffffffff, True))
        for extra in (dict(limited=True), dict(lines=reply["lines"] * 2), dict(scope=operand + "; 2 possible stores"),
                      dict(lines=[{"text": "u64(0xffffffff)"}]), dict(lines=[{"text": "u32(0) ; old"}])):
            self.assertEqual(stack_origin(dict(reply, **extra), operand, 32), (None, False))

        def query(row, command):
            self.assertEqual(command, "origin rva:1090,mem32[rsp+40]")
            return reply

        for scope, expected in (("", "correct"), ("; partial: unresolved indirect jump", "path")):
            reply["scope"] = operand + "; known predecessor path" + scope
            row = dict(pc=0x1090, slots=[])
            measure_extra(query, row, {"lines": []}, site, {}, extra_values(site), True)
            self.assertEqual(row["slots"], [[6, "stack_origin", expected]])
            self.assertEqual(row["concrete_slots"], [6])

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
                     "Pair::operator,", "Num::operator<=>", "Bit::operator!",
                     "Box::operator< <...>", "ns::Box::operator<< <...>", "operator> <...>",
                     "ns::operator==[abi:tag17]<...>", "Box::operator[]<...>",
                     "ns::get[abi:cxx11]", "get[abi:a][abi:b]<...>"):
            with self.subTest(name=name):
                call = name + "(rbx,u32(pair(3,4)))"
                self.assertEqual(visible_forms(call + ".al /* +0x1020 */"), ([], [(0x1020, 2, call)]))
                self.assertEqual(arguments(call), ["rbx", "u32(pair(3,4))"])
                anchored = "+0x1020 -> " + call
                self.assertEqual(visible_forms(anchored), ([], [(0x1020, 2, anchored)]))
                self.assertTrue(same_row("call +0x1020 -> "+name+" [rcx=7]", "call +0x1020 [rcx=7]"))
                self.assertFalse(same_row("call +0x1020 -> "+name+" [rcx=7]", "call +0x1020 [rcx=8]"))
        for invalid in ("flags==(rcx)", "myoperator++(rcx)", '"operator==(rcx)"', "/* operator++(rdx) */",
                        "x << <...>(rcx)", "x <...>(rcx)", "operator<< <v>(rcx)",
                        "p[index](rcx)", "f[abi:](rcx)", "operator==[other:tag](rcx)"):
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


class FrameLookupTests(unittest.TestCase):
    def test_use_only_shown_slots(self):
        def select(line):
            requests = []

            def ask(command):
                requests.append(command)
                return {"lines": []}

            row = {"target": 0x1200, "ns": []}
            slots, _ = frame_queries(ask, row, 0x1000, {"lines": [{"text": line}]}, {})
            return slots, requests

        self.assertEqual(select("sub_1200(rdi,rsp+48,edi,xmm3.f32)"),
                         ({0: None, 1: 48}, ["origin rva:1000,rcx"]))
        self.assertEqual(select("call +0x1200 [rcx=rbp=rsp+32,edx=2] [in r9]"),
                         ({0: 32, 3: None}, ["origin rva:1000,r9"]))
        self.assertEqual(select("call +0x1200 [r8=rsp+0x38,rdx=[rsp+40]]"),
                         ({2: 56}, []))
        for line in ("call +0x1200", "call +0x1200 [r8=rdi,r8=rsi]",
                     "if (sub_1200(rdi) || sub_1200(rsi)) ret", "sub_1300(rsi)"):
            self.assertEqual(select(line), ({}, []))

    def test_location_and_overwrites(self):
        decoder = Cs(CS_ARCH_X86, CS_MODE_64)
        decoder.detail = True

        def slots(tail="", labels=()):
            code = bytes.fromhex("48 8d 5c24 38 " + tail + " 48 89 da")
            return frame_setters(list(decoder.disasm(code, 0x1000)), labels)

        expected = {1: (56, 0x1000)}
        self.assertEqual(slots(), expected)
        self.assertEqual(slots("48 8d 4c24 20"), {**expected, 0: (32, 0x1005)})
        for tail in ("30 ff", "b3 00", "66 89 c3", "89 cb", "48 83 ec 10", "55", "ff d0", "75 00"):
            self.assertEqual(slots(tail), {}, tail)
        self.assertEqual(slots(labels={0x1005}), {})
        self.assertEqual(score_frame(expected, {1: 56}, {}), {1: "direct"})
        self.assertEqual(score_frame(expected, {1: 48}, {}), {1: "wrong"})
        row = {"rva": 0x1000, "text": "lea rbx, [rsp+0x38]"}
        self.assertEqual(score_frame(expected, {1: None}, {1: [row]}), {1: "via_origin"})
        self.assertEqual(score_frame(expected, {}, {0: [row]}), {1: "unresolved"})
        self.assertEqual(score_frame({}, {0: 32}, {}), {0: "no_reference"})


class OrderedCallTests(unittest.TestCase):
    condition = "if (!eax || !sub_1100(ecx=3).eax || !sub_1100(ecx=5).eax) goto L1016"
    # Each conditional exit goes to the same return. The calls are at +4 and +13.
    code = "85c0 7412 e8f7000000 85c0 7409 e8ee000000 85c0 7400 c3"

    def extract(self, line=None, code=None, boundary=None):
        data = bytes.fromhex(code or self.code)
        rows = [{"rva": 0x1000, "text": line or self.condition}]
        if boundary is not None:
            rows.append({"rva": boundary, "text": "eax=0"})
        rows.append({"rva": 0x1000 + len(data) - 1, "text": "ret"})
        pages = SimpleNamespace(query=lambda entry, limit, skip: {"lines": rows[skip:skip + limit]})
        anchors = CallAnchors.__new__(CallAnchors)
        anchors.start, anchors.end = 0x1000, 0x2000
        anchors.ranges = {0x1000: 0x1000 + len(data)}
        anchors.export_names = {}
        anchors.disassembler = Cs(CS_ARCH_X86, CS_MODE_64)
        anchors.disassembler.detail = True
        anchors.pe = SimpleNamespace(get_data=lambda rva, size: data[rva - 0x1000:rva - 0x1000 + size])
        report = Counter()
        record = get_function(pages, anchors, 0x1000, report)
        return record[2], record[4], report

    def test_two_invocations_are_separate(self):
        for line in (self.condition, "if eax && sub_1100(ecx=3).eax && sub_1100(ecx=5).eax {"):
            raw, visible, report = self.extract(line)
            self.assertEqual(raw, [])
            self.assertEqual(visible, [(0x1004, 0x1100, 1, "sub_1100(ecx=3)"),
                                       (0x100d, 0x1100, 1, "sub_1100(ecx=5)")])
            self.assertEqual(report["ordered_conditional_calls"], 2)
        raw, visible, _ = self.extract(self.condition.replace("sub_1100(ecx=3)", "call(+0x1100,ecx=3)"))
        self.assertEqual(raw, [(0x1004, 0x1100, "snapshot")])
        self.assertEqual(visible, [(0x100d, 0x1100, 1, "sub_1100(ecx=5)")])

    def test_ambiguous_chains_receive_no_credit(self):
        for options in (dict(line="if (sub_1100(sub_1100(ecx))) ret"),
                        dict(line="if (eax ? sub_1100(ecx) : sub_1100(ebx)) ret"),
                        dict(line="if (sub_1100(ecx)) sub_1100(edx)"),
                        dict(boundary=0x100d),
                        dict(code=self.code.replace("7412", "7409")),  # can skip first call
                        dict(code=self.code.replace("7409", "74f7")),  # back edge
                        dict(code=self.code.replace("e8ee000000", "e8ed000000")),
                        dict(code=self.code.replace("e8ee000000", "ffd0909090")),
                        dict(code=self.code.replace("7400 c3", "7405 e8e5000000 c3"))):
            with self.subTest(options=options):
                raw, visible, report = self.extract(**options)
                self.assertEqual((raw, visible), ([], []))
                self.assertEqual(report["unverified_multiple_calls"], 1)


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
