"""Known x64 function bodies, inspected as bytes through the public CLI."""
import json
import struct
import subprocess


def check_explain_cases(exe, directory, program):
    third = "48 b8 abaaaaaaaaaaaaaa 48 f7 e1 "
    seventh = "48 b8 9324499224499224 48 f7 e1 "
    hundredth = "48 b8 c3f5285c8fc2f528 "
    samples = {
        "update": "53 55 56 57 8b 01 83 c0 07 89 02 5f 5e 5d 5b c3",
        "alias": "8b 01 01 c0 89 02 c3",
        "jump_to_update": "75 02 8b 01 83 c0 07 89 02 c3",
        "call_to_update": "8b 01 83 c0 07 89 02 39 d2 e8 f4 ff ff ff c3",
        "guard": "85 c9 74 02 89 11 c3",
        "guard_side_entry": "75 04 85 c9 74 02 89 11 c3",
        "guard_live_flags": "85 c9 74 02 89 11 11 c0 c3",
        "forward_jump": "89 02 01 d0 eb 02 90 90 89 01 c3",
        "back_edge": "89 02 01 d0 eb 02 11 c8 eb fc",
        "loop_align": "89 11 31 c0 90 0f 1f 00 ff c0 39 d0 72 fa 89 01 c3",
        "loop_landing": "85 c9 75 02 89 11 90 90 ff c0 39 d0 72 fa 89 01 c3",
        "loop_long": "89 11 31 c0 " + "90 "*36 + "ff c0 39 d0 72 fa 89 01 c3",
        "shift_by_cl": "89 02 01 d0 d3 e2 11 c8 c3",
        "read_flags": "89 02 01 d0 9c 59 c3",
        "call_flags": "89 02 01 d0 ff d1 c3",
        "call_clear": "89 02 01 d0 e8 01000000 c3 53 48 83 ec 20 48 83 c4 20 5b c3",
        "call_read": "89 02 01 d0 e8 01000000 c3 11 c0 c3",
        "call_preserve": "89 02 01 d0 e8 03000000 11 c8 c3 89 d0 c3",
        "call_partial": "89 02 01 d0 e8 03000000 11 c8 c3 ff c0 c3",
        "call_partial_clear": "89 02 01 d0 e8 03000000 11 c8 c3 f8 c3",
        "call_unknown": "89 02 01 d0 e8 01000000 c3 ff e1",
        "load_branch": "44 8b 41 08 45 85 c0 74 03 89 51 04 c3",
        "load_mask": "44 8b 41 08 41 f7 c0 04000000 74 03 89 51 04 c3",
        "load_sign": "44 0f be 41 08 45 85 c0 78 03 89 51 04 c3",
        "load_after": "44 8b 41 08 45 85 c0 74 03 89 51 04 44 89 c0 c3",
        "load_alias": "44 8b 41 08 45 85 c0 74 04 44 88 41 04 c3",
        "load_address": "44 8b 41 08 45 85 c0 74 04 41 89 50 04 c3",
        "load_high": "8b 41 08 85 c0 74 03 88 61 04 31 c0 c3",
        "load_implicit": "8b 4a 08 85 c9 74 02 d3 e0 c3",
        "load_call": "44 8b 41 08 45 85 c0 74 02 ff d2 c3",
        "load_alt": "75 04 44 8b 41 08 45 85 c0 74 03 89 51 04 c3",
        "load_result": "8b 41 08 85 c0 74 03 89 51 04 c3",
        "lower_signed": "81 fa 60 79 fe ff 7c 03 89 51 04 c3",
        "lower_unsigned": "83 fa fd 72 03 89 51 04 c3",
        "unknown_exit": "89 02 01 d0 ff e1",
        "unused_flags": "89 02 85 c9 83 39 01 c3",
        "zero_extend": "89 02 89 d2 c3",
        "padding": "89 02 90 0f 1f 00 f3 90 90 90 f3 0f 1e fa c3",
        "pad_target": "75 01 90 90 90 c3",
        "invalid_opcode": "89 02 0f b9 c0 31 c0 c3",
        "far_return": "89 c8 83 c0 01 cb",
        "min_store": "39 d1 0f 47 ca 41 89 08 c3",
        "min_landing": "85 c0 74 02 89 01 39 d1 41 89 d0 44 0f 46 c1 45 89 01 c3",
        "min_interrupted": "85 c0 74 04 89 01 39 d1 41 89 d0 44 0f 46 c1 45 89 01 c3",
        "max_scheduled": "4c 39 ca 49 89 d2 4d 0f 4c d1 4c 89 11 c3",
        "min_side_entry": "75 02 39 d1 0f 47 ca 41 89 08 c3",
        "select_flags": "39 d1 0f 47 ca 11 d0 41 89 08 c3",
        "select_memory": "39 d1 0f 47 08 41 89 08 c3",
        "set_mask": "f7 c1 04 00 00 00 0f 95 02 c3",
        "set_flags": "39 d1 0f 92 c1 11 c0 41 89 08 c3",
        "unary": "8b 01 f7 d8 41 ff 00 89 02 c3",
        "single_pad": "89 02 0f 1f 44 00 00 89 01 c3",
        "rotate32": "89 c8 89 d1 d3 c0 c3",
        "funnel64": "48 89 c8 44 89 c1 48 0f ad d0 c3",
        "funnel16_mask": "66 89 c8 44 89 c1 83 e1 0f 66 0f ad d0 0f b7 c0 c3",
        "byte_only": "88 c8 c3",
        "byte_widened": "88 c8 0f b6 c0 c3",
        "byte_merge": "89 c8 88 d0 c3",
        "implicit_product": "89 d1 f7 e9 31 c9 c3",
        "signed_less": "31 c0 39 d1 0f 9c c0 c3",
        "signed_limit": "31 c0 81 f9 f3 01 00 00 0f 9f c0 c3",
        "signed_byte": "31 c0 80 f9 80 0f 9f c0 c3",
        "signed_mask": "31 c0 85 d1 0f 9c c0 c3",
        "signed_wide": "31 c0 89 c9 48 39 d1 0f 9c c0 c3",
        "extend_sign": "0f bf c1 c3",
        "shift_sign": "89 c8 c1 f8 08 c3",
        "stock": "89 d0 85 c9 0f 95 c2 85 c0 0f 9f c0 0f b6 c0 21 d0 c3",
        "stock_signed": "89 d0 85 c9 0f 9f c2 85 c0 0f 9f c0 0f b6 c0 21 d0 c3",
        "eligible": "83 fa 04 0f 9f c0 45 85 c0 0f 95 c2 21 c2 31 c0 83 f9 11 0f 9f c0 21 d0 c3",
        "range_check": "39 d1 0f 93 c2 31 c0 41 39 c8 0f 93 c0 21 d0 c3",
        "compare_signed": "31 c0 39 d1 0f 9c c2 0f 9f c0 0f b6 d2 29 d0 c3",
        "mixed_bool": "85 c9 0f 95 c0 85 d2 0f 95 c2 09 d0 31 c9 45 85 c0 0f 9f c1 21 c8 c3",
        "or_byte": "85 c9 0f 95 c0 85 d2 0f 95 c2 08 d0 0f b6 c0 c3",
        "or_high": "85 c9 0f 95 c0 85 d2 0f 95 c2 08 f0 0f b6 c0 c3",
        "set_dirty": "b8 00 01 00 00 85 c9 0f 95 c0 c3",
        "and_dirty": "85 c9 0f 95 c0 85 d2 0f 95 c2 21 d0 c3",
        "or_dirty": "31 c0 85 c9 0f 95 c0 85 d2 0f 95 c2 09 d0 c3",
        "or_flags": "85 c9 0f 95 c0 85 d2 0f 95 c2 09 d0 0f 94 c0 0f b6 c0 c3",
        "eager_bool": "44 8b 01 45 85 c0 0f 9f c1 31 c0 85 d2 0f 95 c0 21 c8 c3",
        "mask_not_bool": "31 c0 85 c9 0f 95 c0 21 d0 c3",
        "add_bool": "31 c0 85 c9 0f 95 c0 85 d2 0f 95 c2 0f b6 d2 01 d0 c3",
        "xor_bool": "31 c0 85 c9 0f 95 c0 85 d2 0f 95 c2 0f b6 d2 31 d0 c3",
        "tenths": "ba cd cc cc cc 89 c8 48 0f af c2 48 c1 e8 23 c3",
        "percent": "0f af ca 48 69 c1 1f 85 eb 51 48 c1 e8 25 c3",
        "tenths_word": "0f b7 c1 69 c0 cd cc 00 00 c1 e8 13 c3",
        "tenths_mem": "ba cd cc cc cc 8b 01 48 0f af c2 48 c1 e8 23 c3",
        "tenths_widen": "ba cd cc cc cc 89 c8 48 0f af c2 48 c1 e8 23 48 c1 e0 21 c3",
        "tenths_rhs": "ba cd cc cc cc 89 c8 48 0f af c2 48 c1 e8 23 44 0f af c0 44 89 c0 c3",
        "near_reciprocal": "ba ce cc cc cc 89 c8 48 0f af c2 48 c1 e8 23 c3",
        "product_overflow": "ba cd cc cc cc 48 89 c8 48 0f af c2 48 c1 e8 23 c3",
        "product_low": "ba cd cc cc cc 89 c8 48 0f af c2 c1 e8 03 c3",
        "product_bound": "81 e2 cd cc cc cc 89 c8 48 0f af c2 48 c1 e8 23 c3",
        "product_signed": "89 c8 48 69 c0 cd cc cc cc 48 c1 e8 23 c3",
        "product_sar": "ba cd cc cc cc 89 c8 48 0f af c2 48 c1 f8 23 c3",
        "signed_tenths": "48 63 c1 c1 f9 1f 48 69 c0 67 66 66 66 48 c1 f8 22 29 c8 c3",
        "signed_thirds": "48 63 c1 c1 f9 1f 48 69 c0 56 55 55 55 48 c1 e8 20 29 c8 c3",
        "signed_rounded": "83 c1 05 48 63 c1 c1 f9 1f 48 69 c0 67 66 66 66 48 c1 f8 22 29 c8 c3",
        "wrong_sign": "48 63 c1 c1 fa 1f 48 69 c0 67 66 66 66 48 c1 f8 22 29 d0 c3",
        "changed_input": "48 63 c1 83 c1 01 c1 f9 1f 48 69 c0 67 66 66 66 48 c1 f8 22 29 c8 c3",
        "exact_scale": "48 63 c1 c1 f9 1f 48 69 c0 00 00 00 40 48 c1 f8 20 29 c8 c3",
        "high_scale": "48 63 c1 c1 f9 1f 48 69 c0 68 66 66 66 48 c1 f8 22 29 c8 c3",
        "logical_high": "48 63 c1 c1 f9 1f 48 69 c0 67 66 66 66 48 c1 e8 22 29 c8 c3",
        "wide_correction": "48 63 c1 c1 f9 1f 48 69 c0 67 66 66 66 48 c1 f8 22 48 29 c8 c3",
        "no_correction": "48 63 c1 48 69 c0 67 66 66 66 48 c1 f8 22 c3",
        "leaf": "89 c8 83 c0 01 c3",
        "subtotal": "8b 41 08 0f af 41 0c 2b 41 10 c3",
        "tier": "48 8b 01 0f b7 40 04 c3",
        "surcharge": "0f bf 41 12 c3",
        "payment": "01 51 14 c7 41 18 03 00 00 00 c3",
        "store_tier": "48 8b 01 66 89 50 04 c3",
        "store_weight": "f3 0f 11 49 28 c3",
        "store_props": "89 51 04 44 88 41 14 4c 89 49 20 c3",
        "shared_ptr": "48 8b 51 18 0f b7 42 04 0f b6 52 07 01 d0 c3",
        "optional_ptr": "31 c0 48 8b 51 18 48 85 d2 74 02 8b 02 c3",
        "two_reads": "8b 41 08 03 41 08 c3",
        "read_order": "44 8b 41 0c 8b 41 04 44 29 c0 c3",
        "unused_read": "8b 41 08 8b 41 0c c3",
        "locked_add": "f0 01 51 14 c3",
        "store_segment": "65 89 51 04 c3",
        "store_address32": "67 89 51 04 c3",
        "store_reused_pointer": "48 8b 01 48 89 40 04 c3",
        "framed_get": "55 48 89 e5 48 8b 01 0f b7 40 04 5d c3",
        "framed_store": "55 48 8b ec 01 51 14 5d c3",
        "entry_store": "f3 0f 1e fa 89 51 04 c3",
        "framed_stack": "55 48 89 e5 8b 44 24 28 5d c3",
        "framed_base": "55 48 89 e5 8b 45 28 5d c3",
        "unbalanced": "55 48 89 e5 8b 41 04 5e c3",
        "skip_restore": "55 48 89 e5 8b 41 04 85 d2 74 01 5d c3",
        "band": "55 48 89 e5 8b 49 0c b8 01000000 83 f9 0a 72 0b 83 f9 14 b8 03000000 83 d8 00 5d c3",
        "carry_wrap": "83 f9 01 b8 ffffffff 83 d0 00 c3",
        "carry_changed": "83 f9 01 b8 04000000 83 c2 01 83 d8 00 c3",
        "remainder": "b8 00000000 29 d1 0f 43 c1 c3",
        "balance": "ba 00000000 8b 01 2b 41 04 0f 42 c2 c3",
        "subtract_sign": "89 c8 29 d0 41 0f 48 c0 c3",
        "subtract_less": "89 c8 29 d0 41 0f 4c c0 c3",
        "borrow_mask": "39 d1 19 c0 83 e0 ef 83 c0 19 c3",
        "borrow_low": "83 f9 64 19 c0 24 77 05 96000000 c3",
        "borrow_high": "83 f9 64 19 c0 34 ff c3",
        "borrow_wide": "39 d1 48 19 c0 48 83 e0 ef 48 83 c0 19 c3",
        "borrow_narrow": "39 d1 19 c0 48 c1 e8 20 c3",
        "borrow_compare": "31 c0 39 ca 0f 92 c0 39 d1 83 d8 00 c3",
        "borrow_neg": "f7 d9 19 c0 83 e0 05 c3",
        "borrow_unknown": "19 c0 83 e0 05 c3",
        "borrow_other": "39 d1 19 d0 83 e0 05 c3",
        "borrow_partial": "39 d1 19 c0 20 d4 c3",
        "cmov_reads": "8b 41 10 85 d2 0f 45 41 0c c3",
        "branch_reads": "8b 01 85 c0 74 0d 8b 41 04 85 c0 74 06 8b 41 08 83 e0 01 c3",
        "branch_unconditional": "31 c0 85 d2 74 0a 8b 41 04 45 85 c0 74 02 31 c0 c3",
        "checked_three": "48 85 c9 74 12 48 83 79 10 00 74 0b 48 83 79 08 00 74 04 8b 41 18 c3 31 c0 c3",
        "checked_true": "48 85 c9 74 09 f6 41 08 03 75 03 31 c0 c3 b8 01000000 c3",
        "checked_false": "48 85 c9 74 0c 80 79 04 02 75 06 b8 01000000 c3 31 c0 c3",
        "checked_gt_one": "48 85 c9 74 0c 80 79 04 02 75 06 b8 03000000 c3 31 c0 c3",
        "checked_unlike": "48 85 c9 74 0f 80 79 04 02 75 03 8b 01 c3 b8 02000000 c3 31 c0 c3",
        "checked_mixed": "48 85 c9 74 15 85 d2 74 0b 80 79 04 02 0f 94 c0 0f b6 c0 c3 b8 01000000 c3 31 c0 c3",
        "checked_bitwise": "48 85 c9 74 12 31 c0 80 39 00 0f 95 c0 80 79 04 00 0f 95 c2 20 d0 c3 31 c0 c3",
        "checked_early_read": "8b 41 08 85 d2 74 0a 83 f8 05 0f 94 c0 0f b6 c0 c3 31 c0 c3",
        "checked_flags_sub": "89 d0 83 e8 01 78 09 3b 51 04 73 04 8b 41 08 c3 31 c0 c3",
        "checked_flags": "48 85 c9 74 0b f6 41 04 08 76 05 0f b6 41 08 c3 31 c0 c3",
        "signed_index": "89 d0 48 98 8b 04 81 c3",
        "signed_cwde": "66 89 c8 98 c3",
        "signed_cbw": "88 c8 66 98 0f b7 c0 c3",
        "short_cdqe": "66 89 c8 48 98 c3",
        "short_cwde": "88 c8 98 c3",
        "cdqe_flags": "89 c8 85 d2 48 98 49 0f 45 c0 c3",
        "paired_cdq": "89 c8 99 c3",
        "cmov_mask": "89 c8 83 e0 08 0f 45 c2 c3",
        "cmov_byte": "89 d0 84 c9 0f 44 c1 c3",
        "guard_cmov": "31 c0 48 85 c9 74 09 8b 41 10 85 d2 0f 45 41 0c c3",
        "guard_repeat": "48 85 c9 75 03 31 c0 c3 8b 01 01 c0 c3",
        "guard_dropped": "31 c0 48 85 c9 74 05 8b 41 04 31 c0 c3",
        "cmp_sign": "31 c0 80 79 04 00 0f 98 c0 c3",
        "cmp_overflow": "31 c0 80 79 04 01 0f 98 c0 c3",
        "sign_and": "39 d1 0f 9c c0 41 c1 e8 1f 44 21 c0 c3",
        "two_bits": "39 d1 0f 9c c0 41 c1 e8 1e 44 21 c0 c3",
        "partial_or": "39 d1 0f 9c c0 41 c1 e8 1f 44 09 c0 c3",
        "credit": "31 c0 39 d1 0f 92 c0 41 83 f8 01 83 d8 ff c3",
        "add_overflow": "31 c0 01 d1 0f 92 c0 c3",
        "carry_adc": "89 c8 39 d1 83 d0 02 c3",
        "carry_regs": "89 c8 39 d1 44 11 c0 c3",
        "nested_reads": "31 c0 48 85 c9 74 12 44 8b 41 08 44 39 01 76 09 8b 41 10 85 d2 41 0f 45 c0 c3",
        "backward_return": "31 c0 48 85 c9 75 01 c3 8b 01 85 c0 74 f9 8b 41 04 c3",
        "read_cycle": "31 c0 48 85 c9 74 06 8b 01 85 c0 74 fa c3",
        "div3_64": third+"48 89 d0 48 d1 e8 c3",
        "affine_div3": third+"48 d1 ea 48 8d 44 11 e0 c3",
        "affine_div5": "48 b8 cdcccccccccccccc 48 f7 e1 48 c1 ea 02 48 8d 44 11 17 c3",
        "affine_wrong_multiplier": "48 b8 acaaaaaaaaaaaaaa 48 f7 e1 48 d1 ea 48 8d 44 11 e0 c3",
        "affine_rdx_overwrite": third+"48 d1 ea ba 05 00 00 00 48 8d 44 11 e0 c3",
        "affine_low_product": third+"48 d1 ea 48 8d 44 02 e0 c3",
        "affine_other_base": third+"48 d1 ea 49 8d 44 10 e0 c3",
        "affine_flags": third+"41 0f 92 c0 48 d1 ea 48 8d 44 11 e0 c3",
        "affine_addr32": third+"48 d1 ea 67 48 8d 44 11 e0 c3",
        "div7_64": seventh+"48 29 d1 48 d1 e9 48 8d 04 0a 48 c1 e8 02 c3",
        "div100_64": hundredth+"48 c1 e9 02 48 f7 e1 48 89 d0 48 c1 e8 02 c3",
        "mod3_64": third+"48 89 d0 48 83 e2 fe 48 d1 e8 48 01 c2 48 89 c8 48 29 d0 c3",
        "mod7_64": seventh+("48 89 c8 48 29 d0 48 d1 e8 48 01 d0 48 c1 e8 02 "
                           "48 8d 14 c5 00000000 48 29 c2 48 89 c8 48 29 d0 c3"),
        "off_by_one": "48 b8 acaaaaaaaaaaaaaa 48 f7 e1 48 89 d0 48 d1 e8 c3",
        "other_input": third+"48 89 d0 48 83 e2 fe 48 d1 e8 48 01 c2 4c 89 c0 48 29 d0 c3",
        "missing_shift": hundredth+"48 f7 e1 48 89 d0 48 c1 e8 02 c3",
        "biased_average": seventh+"48 29 d1 48 d1 e9 48 8d 44 0a 01 48 c1 e8 02 c3",
        "mul_low_used": third+"48 01 d0 48 d1 e8 c3",
        "scaled_sum": "48 8d 04 49 48 89 c2 48 c1 e2 05 48 8d 44 10 32 c3",
        "scaled_cut": "48 8d 04 49 89 c2 48 c1 e2 05 48 8d 44 10 32 c3",
        "product_sign": "48 63 c1 48 69 c8 67 66 66 66 48 89 ca 48 c1 ea 3f 48 c1 f9 22 01 d1 89 c8 c3",
        "product_top2": "48 63 c1 48 69 c8 67 66 66 66 48 89 ca 48 c1 ea 3e 48 c1 f9 22 01 d1 89 c8 c3",
    }
    bodies = {name: bytes.fromhex(text) for name, text in samples.items()}
    # Reach a modeled interrupt and span three rich-decoding windows.
    huge = bytes.fromhex("cd 2e") + b"\x90" * 8200 + bytes.fromhex("89 11 c3")
    image, starts = program([*bodies.values(), huge])
    path = directory / "explain bodies.exe"
    path.write_bytes(image)
    addr = dict(zip(samples, starts))
    huge_addr = starts[-1]

    def session(commands):
        out = subprocess.check_output([exe, path, "--session"], input=("\n".join(commands) + "\n").encode(), timeout=30)
        return [json.loads(line) for line in out.splitlines()]

    def query(name, *options):
        return json.loads(subprocess.check_output([exe, path, f"--explain={name:x}", "--json", *options], timeout=30))

    def content(answer):
        return "\n".join(line["text"] for line in answer["lines"])

    forced = dict(zip(samples, session([f"decompile {at:x}" for at in addr.values()]), strict=True))
    # Warming the flow cache before a rich query must not change labels,
    # partial coverage or decoded operands, even after cache slot reuse.
    warm = session([cmd for at in addr.values() for cmd in (f"calls {at:x}", f"decompile {at:x}")])
    for name, answer in zip(samples, warm[1::2], strict=True):
        assert answer == forced[name], (name, answer, forced[name])
    text = {name: content(ans) for name, ans in forced.items()}
    assert "eax = mem32[rcx] + 7;" in text["update"]
    # Unary IMUL consumes an implicit accumulator, not a two-operand update.
    assert "ecx = edx;\nedx:eax = smulwide(eax, ecx);" in text["implicit_product"]
    assert text["alias"].count("mem32[rcx]") == 1 and "eax += eax;" in text["alias"]
    for name in ("jump_to_update", "call_to_update"):
        assert "eax = mem32[rcx];" in text[name] and "eax += 7;" in text[name], text[name]
    assert text["guard"] == "if (ecx != 0) mem32[rcx] = edx;\nret();"
    assert "goto L" in text["guard_side_entry"] and "\nmem32[rcx] = edx;" in text["guard_side_entry"]
    assert "flags = test32" in text["guard_live_flags"] and "adc eax, eax" in text["guard_live_flags"]
    assert "eax += edx;" in text["forward_jump"] and "goto L" not in text["forward_jump"]
    for name in ("back_edge", "shift_by_cl", "read_flags", "call_flags", "unknown_exit",
                 "call_read", "call_preserve", "call_partial", "call_unknown"):
        assert "asm { add eax, edx }" in text[name], (name, text[name])
    for name in ("call_clear", "call_partial_clear"):
        assert "eax += edx;" in text[name], (name, text[name])
    for name in ("load_branch","load_mask"):
        assert "r8d" not in text[name] and text[name].count("mem32[rcx+8]")==1, (name,text[name])
        assert forced[name]["lines"][0]["rva"]==addr[name]
    assert "i8(mem8[rcx+8])" in text["load_sign"],text["load_sign"]
    for name in ("load_after","load_alias","load_address","load_call","load_alt"):
        assert "r8d = mem32[rcx+8]" in text[name],(name,text[name])
    for name in ("load_implicit","load_high","load_result"):
        assert " = mem32[" in text[name],(name,text[name])
    assert "i32(edx) >= -0x186a0" in text["lower_signed"],text["lower_signed"]
    assert "u32(edx) >= 0xfffffffd" in text["lower_unsigned"],text["lower_unsigned"]
    assert "test32" not in text["unused_flags"] and "mem32[rcx]" in text["unused_flags"]
    assert "rdx = u32(edx);" in text["zero_extend"]
    assert "2 NOPs, 4 bytes" in text["padding"] and "2 NOPs, 2 bytes" in text["padding"]
    before, aligned, landing, long_run = session([f"explain {addr[k]:x} 50" for k in
                                                ("loop_align","loop_align","loop_landing","loop_long")])
    assert before == aligned and "2 NOPs" in text["loop_align"]
    assert "NOPs" not in content(aligned) and "while (" in content(aligned), aligned
    assert "2 NOPs" in content(landing) and "36 NOPs" in content(long_run), (landing,long_run)
    pos = content(aligned).splitlines().index("do {")
    loop, anchor = session([f"explain {addr['loop_align']:x} 1 {pos}","asm @1 1"])
    assert content(loop)=="do {" and anchor["lines"][0]["rva"]==addr["loop_align"]+8, (loop,anchor)
    assert "pause" in text["padding"] and "endbr64" in text["padding"]
    assert f"L{addr['pad_target'] + 3:x}:" in text["pad_target"] and "2 NOPs" in text["pad_target"]
    assert "ud1" in text["invalid_opcode"] and "xor" not in text["invalid_opcode"]
    address = addr["invalid_opcode"] + 2
    raw, = session([f"asm {address:x} 4"])
    assert len(raw["lines"]) == 1 and raw["lines"][0]["rva"] == address and "ud1" in content(raw)
    batch, = session([f"function-asm {address:x},{address:x}"])
    for item in batch["functions"]:
        assert "ud1" in content(item["answer"]) and "xor" not in content(item["answer"])
    assert "return u32" not in text["far_return"] and "asm { ret" in text["far_return"]
    assert "arg1" in text["leaf"]
    # Accessors keep the exact width, pointer depth, and number of reads.
    assert content(query(addr["subtotal"])) == "return u32(mem32[arg1 + 8] * mem32[arg1 + 12] - mem32[arg1 + 16])"
    assert content(query(addr["surcharge"])) == "return u32(i16(mem16[arg1 + 18]))"
    for name in ("tier", "framed_get"):
        assert content(query(addr[name])) == "return mem16[mem64[arg1] + 4]"
    assert text["shared_ptr"] == "v1 = mem64[arg1 + 24];\nreturn mem16[v1 + 4] + mem8[v1 + 7];"
    assert text["optional_ptr"] == "v1 = mem64[arg1 + 24];\nreturn (v1 == 0 ? 0 : mem32[v1]);"
    assert text["two_reads"].count("mem32[arg1 + 8]") == 2
    assert text["read_order"] == "v1 = mem32[arg1 + 12];\nreturn u32(mem32[arg1 + 4] - v1);"
    assert text["unused_read"].count("mem32[rcx+") == 2
    assert "mem16[mem64[arg1] + 4] = u16(arg2);" in text["store_tier"]
    assert "f32[arg1 + 40] = arg2;" in text["store_weight"]
    assert text["store_props"] == ("mem32[arg1 + 4] = u32(arg2);\nmem8[arg1 + 20] = u8(arg3);\n"
                                   "mem64[arg1 + 32] = arg4;\nret();")
    assert text["framed_store"] == "mem32[arg1 + 20] += u32(arg2);\nret();"
    assert text["entry_store"] == "mem32[arg1 + 4] = u32(arg2);\nret();"
    assert forced["entry_store"]["lines"][0]["rva"] == addr["entry_store"] + 4
    entry_asm, = session([f"function-asm {addr['entry_store']:x}"])
    assert entry_asm["lines"][0] == {"rva": addr["entry_store"], "text": "endbr64"}
    for name in ("locked_add", "store_segment", "store_address32", "store_reused_pointer",
                 "framed_stack", "framed_base", "unbalanced", "skip_restore"):
        assert "arg" not in text[name], (name, text[name])
    # A single load dominates both unsigned comparisons. SBB uses the
    # carry from CMP, including at equality, and ADC wraps modulo 2**32.
    assert text["band"] == "v1 = mem32[arg1 + 12];\nreturn (v1 < 10 ? 1 : (v1 < 20 ? 2 : 3));"
    assert "return (u32(arg1) < 1 ? 0 : 0xffffffff);" in text["carry_wrap"]
    assert "sbb eax" in text["carry_changed"] and "return " not in text["carry_changed"]
    assert content(query(addr["remainder"])) == "return (u32(arg1) >= u32(arg2) ? u32(arg1 - arg2) : 0)"
    assert text["balance"] == "v1 = mem32[arg1];\nv2 = mem32[arg1 + 4];\nreturn (v1 < v2 ? 0 : u32(v1 - v2));"
    # 0x80000000 - 1 sets OF but clears SF. CMOVS and CMOVL differ.
    assert "i32(arg1 - arg2) < 0 ? u32(arg3)" in text["subtract_sign"]
    assert "i32(arg1) < i32(arg2) ? u32(arg3)" in text["subtract_less"]
    assert content(query(addr["borrow_mask"])) == "return (u32(arg1) < u32(arg2) ? 8 : 25)"
    # AND/XOR on AL keep the upper 24 bits of EAX. The negative mask
    # in the first case is 0xffffff77, whose sum with 150 wraps to 13.
    assert "return (u32(arg1) < 100 ? 13 : 150);" in text["borrow_low"]
    assert "return (u32(arg1) < 100 ? 0xffffff00 : 255);" in text["borrow_high"]
    assert "return u64(u32(arg1) < u32(arg2) ? 8 : 25);" in text["borrow_wide"]
    assert "u64((u32(arg1) < u32(arg2) ? 0xffffffff : 0)) >> 32" in text["borrow_narrow"]
    assert "return u32((u32(arg2) < u32(arg1)) - (u32(arg1) < u32(arg2)));" in text["borrow_compare"]
    assert "return (0 < u32(arg1) ? 5 : 0);" in text["borrow_neg"]
    for name in ("borrow_unknown", "borrow_other", "borrow_partial"):
        assert "return " not in text[name] and "sbb" in text[name], (name, text[name])
    assert "return ((arg1 & 8) != 0 ? u32(arg2) : 0);" in text["cmov_mask"]
    assert "return (u8(arg1) == 0 ? u32(arg1) : u32(arg2));" in text["cmov_byte"]
    # CMOV reads both fields before selecting. In contrast a branch can
    # skip a field read entirely, but never one before its own predicate.
    assert text["cmov_reads"] == ("v1 = mem32[arg1 + 16];\nv2 = mem32[arg1 + 12];\n"
                                  "return (u32(arg2) != 0 ? v2 : v1);")
    assert text["branch_reads"] == ("v1 = mem32[arg1];\nreturn (v1 != 0 && mem32[arg1 + 4] != 0 "
                                    "? mem32[arg1 + 8] & 1 : 0);")
    # The field load must be after the outer guard but before the inner
    # condition. Both CMOV source loads must also stay inside the guard.
    assert text["branch_unconditional"] == ("if (u32(arg2) == 0) return 0;\nv1 = mem32[arg1 + 4];\n"
                                             "return (u32(arg3) == 0 ? v1 : 0);")
    assert text["guard_cmov"] == "if (arg1 == 0) return 0;\n"+text["cmov_reads"]
    assert text["guard_repeat"] == "if (arg1 == 0) return 0;\nv1 = mem32[arg1];\nreturn u32(v1 + v1);"
    assert text["guard_dropped"].count("[rcx+4]")==1 and "return " not in text["guard_dropped"]
    assert "return (i8(mem8[arg1 + 4]) < 0);" in text["cmp_sign"]
    assert "return " not in text["cmp_overflow"] and "sets al" in text["cmp_overflow"]
    assert "return i32(arg1) < i32(arg2) && i32(arg3) < 0;" in text["sign_and"]
    assert all("return " not in text[k] for k in ("two_bits","partial_or"))
    assert "return u32((u32(arg1) < u32(arg2)) + (u32(arg3) >= 1));" in text["credit"]
    assert "return (u32(arg1 + arg2) < u32(arg1));" in text["add_overflow"]
    assert "return u32(arg1 + 2 + (u32(arg1) < u32(arg2)));" in text["carry_adc"]
    assert "return u32(arg1 + arg3 + (u32(arg1) < u32(arg2)));" in text["carry_regs"]
    assert text["nested_reads"] == ("if (arg1 == 0) return 0;\nv1 = mem32[arg1 + 8];\nv2 = mem32[arg1];\n"
                                    "if (v2 <= v1) return 0;\nv3 = mem32[arg1 + 16];\n"
                                    "return (u32(arg2) != 0 ? v1 : v3);")
    assert "return (arg1 != 0 && mem32[arg1] != 0 ? mem32[arg1 + 4] : 0);" in text["backward_return"]
    assert "while (" in text["read_cycle"] and "return " not in text["read_cycle"]
    for d in (3, 7, 100):
        assert f"return u64(arg1) / {d};" in text[f"div{d}_64"]
    for d in (3, 7):
        assert f"return u64(arg1) % {d};" in text[f"mod{d}_64"]
    for k, div, bias in (("affine_div3", 3, "- 32"), ("affine_div5", 5, "+ 23")):
        expected = f"return u64(u64(arg1) + u64(arg1) / {div} {bias})"
        ordinary = content(query(addr[k]))
        assert ordinary == expected, (k, ordinary)
        asm, = session([f"function-asm {addr[k]:x}"])
        assert [r["rva"] for r in asm["lines"]] == [
            addr[k] + i for i in (0, 10, 13, 16 if div==3 else 17, 21 if div==3 else 22)
        ], asm
    for k in ("affine_wrong_multiplier", "affine_rdx_overwrite", "affine_low_product",
              "affine_other_base", "affine_flags", "affine_addr32"):
        assert ("umulwide(" in text[k] or "asm { mul " in text[k]) and "return " not in text[k], (k, text[k])
    assert "setb r8b" in text["affine_flags"], text["affine_flags"]
    # At 2**64-2 the near reciprocal rounds one integer above floor(x/3).
    for name in ("off_by_one", "other_input", "missing_shift", "biased_average", "mul_low_used"):
        assert "umulwide(" in text[name] and "return " not in text[name], text[name]
    assert "return u64(arg1 * 99 + 50);" in text["scaled_sum"]
    assert "u32(arg1 * 3)" in text["scaled_cut"] and " * 99" not in text["scaled_cut"]
    assert "return u32(i32(arg1) / 10);" in text["product_sign"]
    assert " / 10" not in text["product_top2"] and " >> 62" in text["product_top2"]
    assert ("arg1 != 0 && mem64[arg1 + 16] != 0 && mem64[arg1 + 8] != 0 "
            "? mem32[arg1 + 24] : 0") in text["checked_three"]
    assert "return arg1 == 0 || (mem8[arg1 + 8] & 3) != 0;" in text["checked_true"]
    assert "return arg1 != 0 && mem8[arg1 + 4] == 2;" in text["checked_false"]
    assert "return arg1 != 0 && (u32(arg2) == 0 || mem8[arg1 + 4] == 2);" in text["checked_mixed"]
    # Different exits and non-boolean payloads must retain their values.
    assert "return (arg1 != 0 && mem8[arg1 + 4] == 2 ? 3 : 0);" in text["checked_gt_one"]
    assert "return (arg1 == 0 ? 0 : (mem8[arg1 + 4] != 2 ? 2 : mem32[arg1]));" in text["checked_unlike"]
    assert "&& ((mem8[arg1] != 0) & (mem8[arg1 + 4] != 0));" in text["checked_bitwise"]
    assert text["checked_early_read"] == "v1 = mem32[arg1 + 8];\nreturn u32(arg2) != 0 && v1 == 5;"
    assert "i32(arg2 - 1) >= 0 && u32(arg2) < mem32[arg1 + 4]" in text["checked_flags_sub"]
    assert "arg1 != 0 && (mem8[arg1 + 4] & 8) != 0 ? mem8[arg1 + 8] : 0" in text["checked_flags"]
    # The accumulator extension uses the source width, leaves flags
    # unchanged and cannot invent unknown register bits.
    assert "return mem32[arg1 + u64(i32(arg2)) * 4];" in text["signed_index"]
    assert "return u32(i16(arg1));" in text["signed_cwde"]
    assert "return u16(i8(arg1));" in text["signed_cbw"]
    assert "return (u32(arg2) != 0 ? arg3 : u64(i32(arg1)));" in text["cdqe_flags"]
    for name in ("short_cdqe", "short_cwde", "paired_cdq"):
        assert "return " not in text[name]
    raw_index, = session([f"function-asm {addr['signed_index']:x}"])
    assert "cdqe" in content(raw_index) and "arg" not in content(raw_index)
    payment = addr["payment"]
    a, b, c, raw, again, fragment = session([f"explain {payment:x} 1", "next", "next", f"function-asm {payment:x}",
                                             f"explain {payment:x}", f"explain {payment:x} 12 0 {payment+3:x}"])
    assert [row["lines"][0]["rva"] for row in (a, b, c)] == [payment, payment+3, payment+10]
    assert [a["next_skip"], b["next_skip"], c["limited"]] == [1, 2, False]
    assert content(again) == "\n".join(map(content, (a, b, c))) == "mem32[arg1 + 20] += u32(arg2)\nmem32[arg1 + 24] = 3\nret"
    assert "add [rcx+0x14], edx" in content(raw) and "arg" not in content(raw)
    assert "fragment" in fragment["scope"] and "arg" not in content(fragment)
    assert "return (i32(arg1) < i32(arg2));" in text["signed_less"]
    assert "return (i32(arg1) > 499);" in text["signed_limit"]
    assert "return (i8(arg1) > -128);" in text["signed_byte"]
    assert "return (i32(arg1 & arg2) < 0);" in text["signed_mask"]
    assert "return (i64(u32(arg1)) < i64(arg2));" in text["signed_wide"]
    assert "return u32(i16(arg1));" in text["extend_sign"]
    assert "return u32(i32(arg1) >> 8);" in text["shift_sign"]
    # With arg1=0xffffffff and a positive cost, only the unsigned quantity passes.
    assert content(query(addr["stock"])) == "return i32(arg2) > 0 && u32(arg1) != 0"
    assert "return i32(arg2) > 0 && i32(arg1) > 0;" in text["stock_signed"]
    assert "return i32(arg1) > 17 && u32(arg3) != 0 && i32(arg2) > 4;" in text["eligible"]
    assert "return u32(arg3) >= u32(arg1) && u32(arg1) >= u32(arg2);" in text["range_check"]
    # Two SETcc instructions use the same CMP, and MOVZX preserves its 0/1 result.
    assert "return u32(i32(arg1) <=> i32(arg2));" in text["compare_signed"]
    assert "return (u32(arg1) != 0 || u32(arg2) != 0) && i32(arg3) > 0;" in text["mixed_bool"]
    assert "return u32(arg1) != 0 || u32(arg2) != 0;" in text["or_byte"]
    # Unwritten high bits can affect both a wider result and its zero flag.
    for name in ("or_high", "set_dirty", "and_dirty", "or_dirty", "or_flags"):
        assert "return " not in text[name], (name, text[name])
    assert "return (u32(arg2) != 0) & (i32(mem32[arg1]) > 0);" in text["eager_bool"]
    assert "return (u32(arg1) != 0) & arg2;" in text["mask_not_bool"]
    assert "return (u32(arg1) != 0) + (u32(arg2) != 0);" in text["add_bool"]
    assert "return (u32(arg1) != 0) ^ (u32(arg2) != 0);" in text["xor_bool"]
    # Integer division rounds before any following product. The original
    # 32-bit multiplication wraps before the widened percentage calculation.
    assert "return u32(arg1) / 10;" in text["tenths"]
    assert "return u32(arg1 * arg2) / 100;" in text["percent"]
    assert "return u16(arg1) / 10;" in text["tenths_word"]
    assert "return u32(mem32[arg1]) / 10;" in text["tenths_mem"]
    assert "u64(u32(arg1) / 10) << 33" in text["tenths_widen"]
    assert "arg3 * (u32(arg1) / 10)" in text["tenths_rhs"]
    assert "return u32(i32(arg1) / 10);" in text["signed_tenths"]
    assert "return u32(i32(arg1) / 3);" in text["signed_thirds"]
    assert "return u32(i32(arg1 + 5) / 10);" in text["signed_rounded"]
    # The /3 proof reaches its upper bound at INT32_MIN. Conversely, an
    # exact 1/4 scale plus the sign correction returns 0 for -4, not -1.
    for name in ("near_reciprocal", "product_overflow", "product_low", "product_bound", "product_signed",
                 "product_sar", "wrong_sign", "changed_input", "exact_scale", "high_scale", "logical_high",
                 "wide_correction", "no_correction"):
        assert " * " in text[name] and " >> " in text[name] and " / " not in text[name], (name, text[name])
    compact = query(addr["tenths"])
    assert content(compact) == "return u32(arg1) / 10" and "assumes Win64 arguments" in compact["scope"]
    assert "return rotl32(arg1, arg2)" in text["rotate32"],text["rotate32"]
    assert "return fshr64(arg2, arg1, arg3)" in text["funnel64"],text["funnel64"]
    assert "return fshr16(" in text["funnel16_mask"] and "arg3" in text["funnel16_mask"],text["funnel16_mask"]
    assert "return " not in text["byte_only"] and "al = cl" in text["byte_only"],text["byte_only"]
    assert "return u8(arg1)" in text["byte_widened"],text["byte_widened"]
    assert all(part in text["byte_merge"] for part in ("return ", "arg1", "0xffffff00", "u8(arg2)")),text["byte_merge"]
    assert "ecx = min(u32(ecx), u32(edx));" in text["min_store"],text["min_store"]
    assert "r8d = min(u32(ecx), u32(edx));" in text["min_landing"],text["min_landing"]
    assert "cmovbe" in text["min_interrupted"] and "min(" not in text["min_interrupted"],text["min_interrupted"]
    assert "r10 = max(i64(rdx), i64(r9));" in text["max_scheduled"],text["max_scheduled"]
    select, evidence = session([f"decompile {addr['min_landing']:x} 1 1", "asm @1 3"])
    assert "min(" in content(select) and select["lines"][0]["rva"]==addr["min_landing"]+6, select
    assert [line["text"].split()[0] for line in evidence["lines"]]==["cmp","mov","cmovbe"], evidence
    for name in ("min_side_entry","select_flags","select_memory"):
        assert "min(" not in text[name] and "cmovnbe " in text[name],(name,text[name])
    assert "mem8[rdx] = ((ecx & 4) != 0);" in text["set_mask"],text["set_mask"]
    assert "setb cl" in text["set_flags"] and "adc eax, eax" in text["set_flags"],text["set_flags"]
    assert "eax = -eax;" in text["unary"] and "mem32[r8]++;" in text["unary"],text["unary"]
    assert "nop" not in text["single_pad"] and "mem32[rcx]" in text["single_pad"],text["single_pad"]

    first, middle, last = (query(addr["update"], "--native-limit=2", f"--native-skip={n}") for n in (0, 2, 4))
    assert [first["next_skip"], middle["next_skip"], last["limited"]] == [2, 4, False]
    assert [a["lines"][0]["rva"] for a in (first, middle, last)] == [addr["update"], addr["update"] + 9, addr["update"] + 15]
    assert "\n".join(content(a) for a in (first, middle, last)) == content(query(addr["update"]))

    where = addr["guard_side_entry"] + 6
    labels = session([f"asm {where:x} 1", f"asm L{where:x}: 1", f"asm L{where:x} 1"])
    assert labels[0] == labels[1] == labels[2]
    a = query(huge_addr, "--native-limit=1")
    assert "interrupt transfer" in a["scope"] and "budget" not in a["scope"]
    assert a["next_skip"] == 1 and "resume_from" not in a
    page = query(huge_addr, "--native-limit=1", "--native-skip=1")
    assert "4095 NOPs" in content(page) and page["next_skip"] == 2
    assert "[rcx]=edx" in content(query(huge_addr))
    resume = f"0x{huge_addr+4097:x}"
    b = query(huge_addr, "--from=" + resume)
    assert int(b["resume_from"], 16) == huge_addr + 8193 and "4096 NOPs" in content(b)
    c = query(huge_addr, "--from=" + b["resume_from"])
    assert "fragment" in c["scope"] and "resume_from" not in c and "[rcx]=edx" in content(c)
    leaf = addr["leaf"]
    fragment = query(leaf, f"--from={leaf + 2:x}")
    assert "fragment" in fragment["scope"] and "arg1" not in content(fragment)
    commands = [f"explain {huge_addr:x} 1", f"explain {huge_addr:x} 12 0 {resume}",
                f"decompile {leaf:x}", f"explain {leaf:x} 12 0 {leaf + 2:x}", f"explain {leaf:x}",
                f"explain {huge_addr:x} 12 0 {b['resume_from']}", f"explain {huge_addr:x} 1"]
    assert session(commands) == [a, b, forced["leaf"], fragment, query(leaf), c, a]
    for bad in (leaf - 1, leaf + len(bodies["leaf"]), huge_addr):
        failure, = session([f"explain {leaf:x} 1 0 {bad:x}"])
        assert "error" in failure, failure

    # An arm beyond the rich window appears in ordinary pagination.
    arm = b"\x90" * 4200 + b"\xc3"
    fork = bytes.fromhex("0f 84") + struct.pack("<i", len(arm)) + arm + bytes.fromhex("89 11 c3")
    image, (start,) = program([fork])
    path.write_bytes(image)
    target = start + 6 + len(arm)
    fork_page = query(start)
    assert f"L{target:x}:" in content(fork_page) and "[rcx]=edx" in content(fork_page)
    assert f"jz L{target:x}" in content(fork_page), fork_page
    assert "resume_from" not in fork_page and not fork_page["limited"]
    tail = content(query(start, f"--from=0x{target:x}"))
    assert "[rcx]=edx" in tail or "mov [rcx], edx" in tail, tail

    # Both arms join the same unique store. A page boundary falls inside
    # each long NOP run. Changing page size must preserve every logical row.
    arm = b"\x90" * 4400 + bytes.fromhex("c7 01 11 00 00 00")
    other = b"\x90" * 4200 + bytes.fromhex("c7 01 22 00 00 00")
    body = (b"\x0f\x84" + struct.pack("<i",len(arm)+5) + arm + b"\xe9" +
            struct.pack("<i",len(other)) + other + bytes.fromhex("c7 01 33 00 00 00 c3"))
    image, (start,) = program([body])
    path.write_bytes(image)
    for mode in ("explain","decompile"):
        full, = session([f"{mode} {start:x} 128"])
        lines = content(full).splitlines()
        assert not full["limited"] and all(sum("="+v in s.replace(" ","") for s in lines)==1 for v in ("17","34","51")), lines
        for landing in (start+6+len(arm)+5, start+6+len(arm)+5+len(other)):
            assert any(f"goto L{landing:x}" in line or f"jz L{landing:x}" in line for line in lines), lines
            assert any(f"L{landing:x}:" in line for line in lines), lines
        pages = session([f"{mode} {start:x} 2"] + ["next"]*((len(lines)-1)//2))
        assert [s for page in pages for s in content(page).splitlines()]==lines
        frag, = session([f"{mode} {start:x} 6 0 {start+6:x}"])
        assert "fragment" in frag["scope"] and "resume_from" in frag
    for query_mode in ("explain","decompile","branch","origin","guards"):
        where = f"{start:x},rcx" if query_mode=="origin" else f"{start:x}"
        bad, = session([f"{query_mode} {where} 1 0 {start+1:x}"])
        assert "inside a decoded instruction" in bad.get("error",""),bad

    # An out-of-window successor can consume the same flags. Fold a TEST
    # only if both continuations kill them, including on a backward edge.
    for backwards in (False, True):
        for preserved in (False, True):
            use = bytes.fromhex("0f 94 c2 c3" if preserved else "31 d2 c3")
            pad = b"\x90"*4300
            if backwards:
                code = b"\xeb" + bytes([len(use)]) + use + pad + bytes.fromhex("85 c9 0f 84")
                code += struct.pack("<i", 2-len(code)-4) + b"\xc3"
                delta = 2
            else:
                code = bytes.fromhex("85 c9 0f 84") + struct.pack("<i",len(pad)+3) + b"\x31\xd2" + pad + b"\xc3"
                delta = len(code)
                code += use
            image, (start,) = program([code])
            path.write_bytes(image)
            answer, raw = session([f"explain {start:x} 32", f"function-asm {start:x} 5 {4303 if backwards else 0}"])
            rendered = content(answer)
            assert ("test ecx, ecx" in rendered)==preserved, answer
            assert ("if (!ecx)" in rendered)==(not preserved), answer
            assert f"L{start+delta:x}:" in rendered, answer
            assert f"jz +0x{start+delta:x}" in content(raw), raw

    # The first decoded window sees a value on one exit. The other path
    # passes through its end and returns without ever defining EAX.
    early = bytes.fromhex("89 11 85 d2 75 04 8b 41 08 c3")
    later = bytes.fromhex("89 41 04 44 8b 42 10 44 89 41 0c 44 89 41 18 c3")
    image, (start,) = program([early + b"\x90"*4091 + later])
    path.write_bytes(image)
    for mode in ("explain", "decompile"):
        full, = session([f"{mode} {start:x} 32"])
        body_text = content(full)
        assert "return " not in body_text and "result?" not in full["scope"], full
        assert "eax=" in body_text.replace(" ", "") and body_text.count("ret")==2, full
        if mode=="explain":
            assert "[rcx+12]=r8d=[rdx+16]" in body_text, full
        else:
            assert "r8d = mem32[rdx+16];\nmem32[rcx+12] = r8d;" in body_text, full
        pages = session([f"{mode} {start:x} 1"] + ["next"]*(len(body_text.splitlines())-1))
        assert "\n".join(map(content,pages))==body_text and not pages[-1]["limited"], pages

    # The recorded extent is large but the reachable instruction count fits
    # in one window. Reusing a listing must keep full-function semantics.
    single = bytes.fromhex("85 c9 74 04 89 11 89 02 8b 41 08 c3")
    ordinary = []
    for padding in (0, 256*1024):
        image, (start,) = program([single + b"\xcc"*padding])
        path.write_bytes(image)
        commands = [f"explain {start:x}", f"decompile {start:x}", f"fields {start:x}"]
        direct = session(commands)
        assert direct == session([f"calls {start:x}", *commands])[1:]
        ordinary.append(direct)
    assert ordinary[0] == ordinary[1], ordinary

    # A gap in .pdata can leave the entry inferred even when the continuation
    # itself has a runtime entry. Every advertised resume point is usable.
    image, (start,) = program([b"\x90" * 4100 + bytes.fromhex("89 11 c3")])
    directory_raw, = struct.unpack_from("<I", image, 0x98 + 240 + 40 + 20)
    struct.pack_into("<I", image, directory_raw, start + 4096)
    path.write_bytes(image)
    inferred = query(start)
    assert "inferred extent" not in inferred["scope"] and "partial:" in inferred["scope"], inferred
    assert int(inferred["resume_from"], 16) == start + 4096
    continued = query(start, "--from=" + inferred["resume_from"])
    assert "fragment" in continued["scope"] and "resume_from" not in continued
    assert "[rcx]=edx" in content(continued) or "mov [rcx], edx" in content(continued)
    single, batch, cached = session(["function-asm entry 1 4095", "function-asm entry,entry 1 4095",
                                     "function-asm entry,entry 1 4095"])
    assert single["resume_from"] == inferred["resume_from"] and batch == cached
    assert all(item["answer"] == single for item in batch["functions"])
    # A return immediately before the next entry has no fall-through.
    image[0x200 + 4095] = 0xc3
    path.write_bytes(image)
    single, batch = session(["function-asm entry 1 4095", "function-asm entry,entry 1 4095"])
    assert content(single) == "ret" and "resume_from" not in single
    assert all(item["answer"] == single for item in batch["functions"])

    # At the full-graph limit, keep a usable instruction address in the JSON.
    budget = 1 << 20
    # A REX prefix changes which pointer the store uses. Reading its second
    # byte as an opcode also decodes cleanly, with a different destination.
    tail_code=bytes.fromhex("41 89 00")*10 + b"\xc3"
    image, (start,) = program([bytes.fromhex("89 11")*budget + tail_code + bytes.fromhex("41 89 01 90 c3")])
    path.write_bytes(image)
    tail=start+2*budget
    single=f"function-asm entry 4 {budget-4}"
    batch=f"function-asm entry,entry 4 {budget-4}"
    for commands in ([single,batch],[batch,batch,single]):
        for result in session(commands):
            for page in ([item["answer"] for item in result["functions"]] if "functions" in result else [result]):
                assert not page["limited"] and int(page["resume_from"],16)==tail and page["lines"][-1]["rva"]==tail-2
    for mode in ("explain","decompile"):
        first,last = session([f"{mode} {start:x} 1", f"{mode} {start:x} 3 0 {tail:x}"])
        assert "1048576" in first["scope"] and int(first["resume_from"],16)==tail and first["limited"]
        assert last["lines"][0]["rva"]==tail and "fragment" in last["scope"] and "resume_from" not in last
        where=tail+15
        bad,valid,again=session([f"{mode} {start:x} 2 0 {where+1:x}",f"{mode} {start:x} 2 0 {where:x}",
                                 f"{mode} {start:x} 2 0 {where+1:x}"])
        assert all("inside a decoded instruction" in x.get("error","") for x in (bad,again)),(bad,again)
        assert "r8" in content(valid) and "unverified" not in valid["scope"],valid
        # No path continues across RET. Neither decoding order nor repeating
        # a guess makes either of these conflicting interpretations verified.
        gap=tail+len(tail_code)
        guesses=session([f"{mode} {start:x} 2 0 {x:x}" for x in (gap+1,gap,gap+1)])
        assert all("starting instruction boundary unverified" in x.get("scope","") for x in guesses),guesses

    # A higher-priority executable mapping starts inside this function.
    # Decoding directly from the entry's span would silently read the NOPs.
    image, (start,) = program([bytes.fromhex("89 11") + b"\x90" * 12 + b"\xc3"])
    header = 0x98 + 240
    image[header + 40:header + 120] = image[header:header + 80]
    image[header:header + 40] = bytes(40)
    struct.pack_into("<H", image, 0x86, 3)
    overlay = bytes.fromhex("b8 2a 00 00 00 c3")
    struct.pack_into("<IIII", image, header + 8, len(overlay), start + 2, len(overlay), len(image))
    struct.pack_into("<I", image, header + 36, 0x60000020)
    image += overlay
    path.write_bytes(image)
    overlap, single, batch = session([f"decompile {start:x}", f"function-asm {start:x}", f"function-asm {start:x},{start:x}"])
    assert [item["answer"] for item in batch["functions"]] == [single, single]
    assert "eax = 42;" in content(overlap) and "NOPs" not in content(overlap), overlap

    # Each body saves/restores registers so the automatic view includes pseudo-C.
    cases = {
        "pointer": "48 8b 01 48 8b 40 10 48 89 02",
        "pointer32": "48 8b 01 8b 40 10 89 02",
        "address32": "48 8b 01 67 48 8b 40 10",
        "stack_pointer": "48 8b 21 48 8b 64 24 10",
        "index_alias": "48 8b 01 48 8b 44 00 08 48 89 02",
        "segments": "65 48 8b 01 64 48 8b 40 10 48 89 02",
        "copy": "8b 01 89 02 b8 2a 00 00 00",
        "copy_addr": "4c 8d 41 10 4c 89 02",
        "copy_trunc": "44 8d 41 01 44 89 02",
        "copy_signed": "44 0f be 41 03 44 89 02",
        "copy_branch": "44 8b 01 44 89 02 85 c9 74 03 45 31 c0",
        "copy_branch_live": "44 8b 01 44 89 02 85 c9 74 03 44 89 01",
        "copy_alias": "4c 8d 41 08 4d 89 00",
        "nested_zero": "4c 8b 01 45 0f b6 40 0c 44 89 02",
        "nested_signed": "4c 8b 01 41 0f be 50 08",
        "nested_store": "4c 8b 01 41 c6 40 0c 01",
        "nested_store_alias": "4c 8b 01 45 88 40 0c",
        "nested_index_alias": "4c 8b 01 43 8b 04 40",
        "nested_branch": "75 03 4c 8b 01 41 8b 50 04",
        "nested_read": "4c 8b 01 41 8b 50 04 4c 89 01",
        "nested_result": "48 8b 11 8b 42 04",
        "nested_partial": "4c 8b 01 41 8b 50 04 41 b0 03 4c 89 01",
        "cmp_loaded_right": "44 0f b7 41 0a 44 39 c2 7f 03 89 51 04",
        "cmp_loaded_left": "44 0f be 41 08 41 39 d0 72 03 89 51 04",
        "cmp_loaded_test": "44 0f b6 41 08 44 85 c2 74 03 89 51 04",
        "cmp_lea": "44 8d 41 ff 41 83 f8 03 77 03 89 51 04",
        "cmp_address": "4c 8d 41 04 4c 39 c2 72 03 89 51 04",
        "cmp_loaded_live": "44 0f b7 41 0a 44 39 c2 7f 03 89 51 04 44 89 01",
        "cmp_loaded_partial": "44 0f b7 41 0a 66 44 39 c2 7f 03 89 51 04",
        "cmp_loaded_partial_live": "44 0f b7 41 0a 66 44 39 c2 7f 03 89 51 04 44 89 01",
        "cmp_loaded_memory": "44 0f b7 41 0a 44 39 02 7f 03 89 51 04",
        "cmp_loaded_duplicate": "44 0f b7 41 0a 45 39 c0 75 03 89 51 04",
        "cmp_loaded_alt": "75 05 44 0f b7 41 0a 44 39 c2 7f 03 89 51 04",
        "cmp_loaded_nested": "85 d2 74 0a 44 8d 41 f9 41 83 f8 01 76 04 89 11 eb 02 89 0a",
        "cmp_loaded_chain": "44 0f b7 41 0a 44 39 c2 7f 09 83 79 08 00 74 03 89 51 04",
        "scale_shl": "c1 e2 04",
        "scale_shr": "c1 ea 04",
        "scale_sar": "c1 fa 04",
        "scale_move": "89 ca c1 ea 03",
        "scale_bit": "44 0f b6 41 08 41 83 e0 0f",
        "scale_product": "4c 63 c0 4d 6b c0 38",
        "scale_address": "44 8d 42 01 41 c1 e0 04",
        "scale_negative": "6b c1 f9",
        "scale_wide": "48 69 c1 feffffff",
        "scale_memory": "48 6b 41 08 ff",
        "scale_source": "8b 02 d1 f8",
        "scale_one": "d1 e8",
        "scale_zero": "c1 e8 20",
        "scale_cl": "d3 e8",
        "scale_carry": "c1 e8 04 11 d0",
        "scale_overflow": "6b c1 03 70 02 89 02",
        "scale_branch": "c1 e8 03 74 02 89 02",
        "scale_entry": "75 02 89 ca c1 ea 03",
        "scale_alias": "44 0f b6 41 08 45 01 c0",
        "scale_other": "89 d0 6b c1 09",
        "scale_unsupported": "66 c1 e8 05",
        "scale_sp": "48 8b 21 48 c1 ec 03",
        "scale_static": "48 8b 05 f9ffffff 48 c1 e8 04",
        "scale_cond": "c1 e8 01 74 02 11 d0",
        "chain_pack": "c1 e1 10 09 d1",
        "chain_product": "6b c2 0f 44 01 d8",
        "chain_field": "8b 41 08 c1 e0 0c 05 0088ffff",
        "chain_sign": "29 d0 c1 f8 02",
        "chain_zero": "01 d0 c1 e8 02",
        "chain_signed_load": "0f be 41 08 c1 e8 03 09 d0",
        "chain_wide": "48 63 c2 48 6b c0 38 48 01 c8",
        "chain_base": "48 8d 44 92 fc",
        "chain_address32": "67 48 8d 44 52 fc",
        "chain_negative": "48 83 e8 f8",
        "chain_min": "48 05 00000080",
        "chain_memory": "c1 e1 10 0b 0a",
        "chain_alias": "c1 e1 10 01 c9",
        "chain_partial": "d1 e1 66 09 d1",
        "chain_narrow": "66 83 c1 02 66 09 d1",
        "chain_entry": "74 03 c1 e1 10 09 d1",
        "chain_flags": "c1 e1 10 01 d1 72 02 89 0a",
        "chain_bound": "c1 e1 10 09 d1 31 c1",
        "chain_static": "8b 05 faffffff c1 e0 10 09 d0",
        "consumed": "44 8b 01 44 01 c2 45 31 c0",
        "consumed_live": "44 8b 01 44 01 c2 44 89 01 45 31 c0",
        "consumed_flags": "44 8b 01 44 01 c2 11 d0 45 31 c0",
        "vectors": "0f 29 74 24 20 0f 29 7c 24 30 44 0f 29 44 24 40",
        "vector_gap": "0f 29 74 24 20 0f 29 7c 24 40",
        "vector_entry": "75 05 0f 29 74 24 20 0f 29 7c 24 30",
        "vector_fill": "0f 11 01 0f 11 41 10 0f 11 41 20 0f 11 41 30",
        "vector_copy": "0f 10 01 f3 0f 7f 42 10 66 0f 6f 49 20 0f 29 0a",
        "vector_zero": "66 0f ef c0 0f 57 c9 66 0f 57 d2",
        "vector_pack": "66 48 0f 6e c1 66 0f 6c c1 0f 11 02",
        "vector_high": "66 48 0f 6e c1 0f 16 42 08 0f 17 01",
        "vector_alias": "66 48 0f 6e c1 66 0f 6c c0",
        "vector_other": "75 05 66 48 0f 6e c1 66 0f 6c c1",
        "vector_raw": "0f ef c0 66 0f 6c 0a c5 f9 ef c0",
        "scalar32": "f3 0f 10 41 04 f3 0f 10 c8 f3 0f 11 4a 0c f3 0f 58 ca f3 0f 11 4a 10",
        "scalar64": "f2 44 0f 10 41 08 f2 44 0f 11 c1 f2 0f 11 4a 10",
        "scalar_int": "66 0f 6e c1 66 0f 7e 02 66 0f 6e 4a 04 66 0f 7e c8",
        "scalar_raw": "0f 6e c1 a5 f3 a5 c5 fa 10 01 c5 fa 11 02",
        "fill": "48 89 11 48 89 51 08 48 89 51 10 48 89 51 18",
        "zero": "c7 41 08 00000000 c7 41 04 00000000 c7 01 00000000",
        "different": "89 11 89 51 04 44 89 41 08",
        "side_entry": "75 02 89 11 89 51 04 89 51 08",
        "update_run": "83 c0 03 "*320,
        "fp_run": "f2 0f 58 c1 "*12,
        "changed": "83 c0 03 83 c0 03 83 c0 04",
        "read_run": "03 01 "*5,
        "still_read": "8b 01 89 02 01 c3 b8 2a 00 00 00",
        "partial_write": "8b 01 89 02 b0 2a",
        "call": "8b 01 89 02 ff d3 b8 2a 00 00 00",
        "address_read": "8b 01 89 02 8b 00 31 c0",
        "store_address": "48 8b 01 48 89 00 31 c0",
        "store_entry": "75 02 8b 01 89 02 31 c0",
        "byte_alias": "8a 21 88 22 8a d0 31 c0",
        "width": "c6 01 01 c7 02 02 00 00 00 0f b6 01",
        "update_width": "01 01 03 12 83 01 07",
        "select_byte": "44 3a 01 0f 44 c2",
        "select_word": "66 44 39 01 48 0f 44 c2",
        "select_dword": "44 3b 01 0f 44 c2",
        "mask": "85 01 74 02 89 11",
        "zero_mask": "85 01 75 02 89 11",
        "stack": "41 57 41 56 41 55 41 54 56 57 5f 5e 41 5c 41 5d 41 5e 41 5f",
        "and": "85 c9 74 07 83 3a 00 74 02 89 01",
        "three": "85 c9 74 0b 85 d2 74 07 83 3a 00 74 02 89 01",
        "block": "85 c9 74 05 89 01 89 51 04",
        "guard_rip": "85 c9 74 06 89 05 10 00 00 00",
        "long_chain": "85 c9 74 16 85 d2 74 12 85 c0 74 0e 85 db 74 0a 85 f6 74 06 85 ff 74 02 89 01",
        "cmp_sign": "39 d1 78 02 89 01",
        "parity": "85 c9 7b 02 89 01",
        "guard_asm": "85 c9 74 02 d1 c1",
        "or": "85 c9 74 05 85 d2 74 01 c3 89 01",
        "cmp_entry": "75 04 85 c9 74 07 83 3a 00 74 02 89 01",
        "block_entry": "75 06 85 c9 74 05 89 01 89 51 04",
        "flags": "85 c9 74 07 83 3a 00 74 02 89 01 11 c0",
        "numbers": "48 83 c0 f8 11 c8 c1 c0 05 81 e1 00 00 f0 ff 11 c8",
    }
    image, starts = program([bytes.fromhex("53 55 56 57 " + b + " 5f 5e 5d 5b c3") for b in cases.values()])
    path.write_bytes(image)
    addr = dict(zip(cases, starts))
    result = iter(session([f"{mode} {ip:x} 128" for ip in starts
                           for mode in ("explain", "decompile", "function-asm", "explain")]))
    auto, full, asm = {}, {}, {}
    for name in cases:
        first, explicit, raw, repeated = (next(result) for _ in range(4))
        assert first == repeated and first["scope"].startswith("pseudo-C"), (name, first)
        auto[name], full[name], asm[name] = map(content, (first, explicit, raw))

    assert "rax=[[rcx]+16]\n[rdx]=rax" in auto["pointer"]
    # Memory loads clear the remaining XMM lanes. Register moves and
    # stores transfer just the selected low lane. MMX, strings and VEX
    # retain their own instructions.
    assert "xmm0={f32[rcx+4]}\nxmm1.f32=xmm0.f32\n[rdx+12]=xmm1.f32" in auto["scalar32"]
    assert "xmm8={f64[rcx+8]}\nxmm1.f64=xmm8.f64\n[rdx+16]=xmm1.f64" in auto["scalar64"]
    assert "xmm0 = {f32[rcx+4],0,0,0};" in full["scalar32"] and "xmm8 = {f64[rcx+8],0};" in full["scalar64"]
    assert "f32[rdx+12] = xmm1.f32;" in full["scalar32"] and "f64[rdx+16] = xmm1.f64;" in full["scalar64"]
    assert "xmm0={ecx}\n[rdx]=xmm0.lo32\nxmm1={mem32[rdx+4]}\neax=xmm1.lo32" in auto["scalar_int"]
    assert "xmm0 = {ecx,0,0,0};" in full["scalar_int"] and "xmm1 = {mem32[rdx+4],0,0,0};" in full["scalar_int"]
    for name, op in (("scalar32","movss"),("scalar64","movsd"),("scalar_int","movd")):
        assert op in asm[name] and "asm {" not in full[name], (name,asm[name],full[name])
    for op in ("movd mm0", "movsd", "vmovss"):
        assert op in full["scalar_raw"], full["scalar_raw"]
    assert "xmm0={" not in auto["scalar_raw"] and ".lo32" not in auto["scalar_raw"]
    assert "rax = mem64[mem64[rcx]+16];\nmem64[rdx] = rax;" in full["pointer"]
    assert "eax=[[rcx]+16]" in auto["pointer32"]
    assert "rax=[rcx]\nrax=[u32(eax+16)]" in auto["address32"]
    assert "rsp=[rcx]\nrsp=[rsp+16]" in auto["stack_pointer"]
    assert "rax=[rcx]\nrax=[rax+rax+8]" in auto["index_alias"]
    assert "rax=[fs.base+([gs.base+(rcx)]+16)]" in auto["segments"]
    assert "mem32[rdx]=[rcx]\neax=42" in auto["copy"]
    assert "mem64[rdx]=rcx+16" in auto["copy_addr"]
    assert "mem32[rdx]=u32(rcx+1)" in auto["copy_trunc"]
    assert "mem32[rdx]=i8([rcx+3])" in auto["copy_signed"]
    assert "mem32[rdx]=[rcx]" in auto["copy_branch"]
    assert "[rdx]=r8d=[rcx]" in auto["copy_branch_live"]
    assert "r8=rcx+8\n[r8]=r8" in auto["copy_alias"]
    assert "r8d=u8([[rcx]+12])" in auto["nested_zero"]
    assert "edx = i8(mem8[mem64[rcx]+8]);" in full["nested_signed"]
    assert "mem8[[rcx]+12]=1" in auto["nested_store"]
    assert "mem8[mem64[rcx]+12] = 1;" in full["nested_store"]
    assert "rdx=[rcx]\neax=[rdx+4]" in auto["nested_result"]
    for name in ("nested_store_alias", "nested_index_alias", "nested_branch", "nested_read", "nested_partial"):
        assert "r8=[rcx]\n" in auto[name], (name, auto[name])
    for name in ("copy_signed", "nested_signed", "nested_store"):
        anchor = addr[name]+4
        one, raw = session([f"explain {addr[name]:x} 1 1", f"function-asm {addr[name]:x} 1 5"])
        assert one["lines"][0]["rva"] == anchor and content(one) == auto[name].splitlines()[1]
        assert raw["lines"][0]["rva"] > anchor and "r8" in content(raw), (name, raw)
    assert "i32(edx) <= i32(u16(mem16[rcx+10]))" in full["cmp_loaded_right"]
    assert "u32(i8([rcx+8])) >= u32(edx)" in auto["cmp_loaded_left"]
    assert "if (edx & u8([rcx+8]))" in auto["cmp_loaded_test"]
    assert "if (u32(rcx-1) <= 3)" in auto["cmp_lea"]
    assert "if (u64(rdx) >= u64(rcx+4))" in auto["cmp_address"]
    assert ("if (edx && u32(rcx-7) <= 1) {\n [rdx]=ecx\n} else {\n [rcx]=edx\n}"
            in auto["cmp_loaded_nested"]), auto["cmp_loaded_nested"]
    assert "i32(u16([rcx+10])) && mem32[rcx+8]" in auto["cmp_loaded_chain"], auto["cmp_loaded_chain"]
    # DX consumes the entire original word after MOVZX. Only the live
    # variant still needs the upper half of R8D after this comparison.
    case = auto["cmp_loaded_partial"]
    assert "i16(dx) <= i16(mem16[rcx+10])" in case and case.count("[rcx+10]") == 1, case
    for suffix in ("live", "partial_live", "memory", "duplicate", "alt"):
        case = auto["cmp_loaded_"+suffix]
        assert "r8d=u16([rcx+10])" in case and case.count("[rcx+10]") == 1, case
    assert "edx<<=4" in auto["scale_shl"] and "edx>>=4" in auto["scale_shr"]
    assert "edx=i32(edx)>>4" in auto["scale_sar"] and "edx=u32(ecx)>>3" in auto["scale_move"]
    assert "r8d=u8([rcx+8]) & 15" in auto["scale_bit"]
    assert "r8 = u64(i32(eax)) * 56;" in full["scale_product"]
    assert "r8d=u32(rdx+1)<<4" in auto["scale_address"]
    assert "eax = ecx * -7;" in full["scale_negative"] and "rax = rcx * -2;" in full["scale_wide"]
    assert "rax = mem64[rcx+8] * -1;" in full["scale_memory"]
    assert "eax=i32([rdx])>>1" in auto["scale_source"] and "eax>>=1" in auto["scale_one"]
    assert "eax>>=3\nif (eax)" in auto["scale_branch"]
    assert "if (ZF) edx=ecx\nedx>>=3" in auto["scale_entry"]
    assert "r8d=u8([rcx+8])\nr8d+=r8d" in auto["scale_alias"]
    assert "eax=edx\neax=ecx*9" in auto["scale_other"]
    assert "rsp=[rcx]\nrsp>>=3" in auto["scale_sp"]
    for suffix in ("zero", "cl", "carry", "overflow", "unsupported", "cond"):
        assert "asm {" in full["scale_"+suffix], (suffix, full["scale_"+suffix])
    site = addr["scale_static"]
    merged, raw = session([f"decompile {site:x} 1 1", f"function-asm {site:x} 1 5"])
    assert merged["lines"][0]["rva"] == site+4 and f"mem64[image+0x{site+4:x}]" in content(merged), merged
    assert raw["lines"][0]["rva"] == site+11 and "shr rax" in content(raw), raw
    assert "ecx=(ecx<<16)|edx" in auto["chain_pack"]
    assert "eax=(edx*15)+r11d" in auto["chain_product"]
    assert "eax=(u32([rcx+8])<<12)-0x7800" in auto["chain_field"]
    assert "eax=i32(eax-edx)>>2" in auto["chain_sign"]
    assert "eax=u32(eax+edx)>>2" in auto["chain_zero"]
    assert "eax=(u32(i8([rcx+8]))>>3)|edx" in auto["chain_signed_load"]
    assert "rax=(u64(i32(edx))*56)+rcx" in auto["chain_wide"]
    assert "rax=rdx*5-4" in auto["chain_base"]
    assert "rax=u32(edx*3-4)" in auto["chain_address32"]
    assert "rax+=8" in auto["chain_negative"] and "rax-=0x80000000" in auto["chain_min"]
    assert "ecx<<=16\necx|=[rdx]" in auto["chain_memory"]
    assert "ecx<<=16\necx+=ecx" in auto["chain_alias"]
    assert "ecx<<=1\ncx|=dx" in auto["chain_partial"] and "cx+=2\ncx|=dx" in auto["chain_narrow"]
    assert "ecx<<=16\necx|=edx" in auto["chain_entry"]
    assert "asm { add ecx, edx" in full["chain_flags"]
    assert "ecx=(ecx<<16)|edx\necx^=eax" in auto["chain_bound"]
    site = addr["chain_static"]
    merged, raw = session([f"decompile {site:x} 1 1", f"function-asm {site:x} 1 6"])
    assert merged["lines"][0]["rva"] == site+4 and f"mem32[image+0x{site+4:x}]" in content(merged), merged
    assert raw["lines"][0]["rva"] == site+13 and "or eax" in content(raw), raw
    assert "edx+=[rcx]\nr8d=0" in auto["consumed"] and "r8d=[rcx]" not in auto["consumed"]
    assert "r8d = mem32[rcx];\nedx += r8d;" in full["consumed"]
    assert "r8d=[rcx]\nedx+=r8d" in auto["consumed_live"] and "[rcx]=r8d" in auto["consumed_live"]
    assert "add edx, r8d" in auto["consumed_flags"] and "adc eax, edx" in auto["consumed_flags"]
    assert "movaps [rsp+32]..[rsp+64],xmm6..xmm8" in auto["vectors"]
    assert full["vectors"].count("aligned128[") == 3 and asm["vectors"].count("movaps ") == 3
    assert "xmm6..xmm7" not in auto["vector_gap"] and "xmm6..xmm7" not in auto["vector_entry"]
    assert "movups [rcx]..[rcx+48],xmm0" in auto["vector_fill"]
    assert "xmm0=[rcx]\n[rdx+16]=xmm0\nxmm1=aligned128[rcx+32]\naligned128[rdx]=xmm1" in auto["vector_copy"]
    assert "xmm0 = mem128[rcx];\nmem128[rdx+16] = xmm0;" in full["vector_copy"]
    assert "xmm0=0\nxmm1=0\nxmm2=0" in auto["vector_zero"]
    assert "xmm0={rcx,xmm1.lo64}\n[rdx]=xmm0" in auto["vector_pack"]
    assert "xmm0 = {rcx,0};\nxmm0.hi64 = xmm1.lo64;" in full["vector_pack"]
    assert "xmm0={rcx,mem64[rdx+8]}\n[rcx]=xmm0.hi64" in auto["vector_high"]
    assert "xmm0={rcx,0}\nxmm0.hi64=xmm0.lo64" in auto["vector_alias"]
    assert "xmm0={rcx,0}" in auto["vector_other"] and "xmm0.hi64=xmm1.lo64" in auto["vector_other"]
    assert full["vector_raw"].count("asm { ")==3
    assert "mem64[rcx]..[rcx+24]=rdx" in auto["fill"] and full["fill"].count(" = rdx;")==4
    assert "mem32[rcx+8]..[rcx]=0" in auto["zero"]
    # A list must spell out the different final value. An interior entry
    # makes even an identical-value range unsafe to combine.
    assert "[rcx+0..8]=edx,edx,r8d" in auto["different"] and full["different"].count("mem32") == 3
    assert "mem32[rcx]..[rcx+8]=edx" not in auto["different"] and ".." not in auto["side_entry"]
    assert "repeat 320 { eax+=3 }" in auto["update_run"]
    assert "repeat 12 { xmm0.f64+=xmm1.f64 }" in auto["fp_run"]
    assert "repeat" not in auto["changed"] and "repeat" not in auto["read_run"]
    for mode, name in (("explain", "vectors"), ("decompile", "vectors"), ("explain", "consumed")):
        ip = addr[name]
        first, second = session([f"{mode} {ip:x} 1 1", f"{mode} {ip:x} 1 2"])
        expected = auto[name] if mode == "explain" else full[name]
        assert [content(first), content(second)] == expected.splitlines()[1:3]
        assert first["lines"][0]["rva"] == ip + 4 and first["next_skip"] == 2
    for name in ("still_read", "partial_write", "call", "address_read"):
        assert "[rdx]=eax=[rcx]" in auto[name], (name, auto[name])
        assert "eax = mem32[rcx];\nmem32[rdx] = eax;" in full[name], (name, full[name])
    assert "rax=[rcx]\n[rax]=rax" in auto["store_address"]
    # The load is conditional. The store still runs on both paths.
    assert "if (ZF) eax=[rcx]\n[rdx]=eax" in auto["store_entry"]
    assert "if (ZF) eax = mem32[rcx];\nmem32[rdx] = eax;" in full["store_entry"]
    assert "ah=[rcx]\n[rdx]=ah" in auto["byte_alias"]
    assert "mem8[rcx]=1\nmem32[rdx]=2\neax=u8([rcx])" in auto["width"]
    assert "[rcx]+=eax\nedx+=[rdx]\nmem32[rcx]+=7" in auto["update_width"]
    assert "r8b == mem8[rcx]" in auto["select_byte"],auto["select_byte"]
    assert "mem16[rcx] == r8w" in auto["select_word"],auto["select_word"]
    assert "r8d == [rcx]" in auto["select_dword"],auto["select_dword"]
    assert "if ([rcx] & eax) [rcx]=edx" in auto["mask"]
    assert "if (!([rcx] & eax)) [rcx]=edx" in auto["zero_mask"]
    assert "r15..r12,rsi,rdi" in auto["stack"] and "r12..r15,rdi,rsi" in auto["stack"]
    assert "r15, r14, r13, r12" in full["stack"] and "r12, r13, r14, r15" in full["stack"]
    assert "if (ecx != 0 && mem32[rdx] != 0) mem32[rcx] = eax;" in full["and"]
    assert "if (ecx && edx && mem32[rdx]) [rcx]=eax" in auto["three"]
    assert "if (ecx) {\n [rcx]=eax\n [rcx+4]=edx\n}" in auto["block"]
    assert f"if (ecx) [image+0x{addr['guard_rip'] + 30:x}]=eax" in auto["guard_rip"]
    target = addr["long_chain"] + 30
    assert f"!ebx) goto L{target:x}\nif (esi && edi) [rcx]=eax\nL{target:x}:" in auto["long_chain"]
    assert "flags = cmp32(ecx, edx);\nif (!SF) mem32[rcx] = eax;" in full["cmp_sign"]
    assert "flags = test32(ecx, ecx);\nif (PF) mem32[rcx] = eax;" in full["parity"]
    assert "if (ecx) rol ecx, 1" in auto["guard_asm"]
    assert "if (ecx != 0) {\n  asm { rol ecx, 0x01 }\n}" in full["guard_asm"], full["guard_asm"]
    target = addr["or"] + 13
    assert "if (!ecx || !edx) {\n [rcx]=eax\n pop rdi,rsi,rbp,rbx\n ret\n}\nret" in auto["or"]
    assert f"if (ecx == 0 || edx == 0) goto L{target:x};\nret();\nL{target:x}:" in full["or"]
    # The outside entry bypasses the ECX test. Only the true arm may read [rdx].
    assert "if (!ZF || ecx) {\n if (mem32[rdx]) [rcx]=eax\n}" in auto["cmp_entry"], auto["cmp_entry"]
    assert f"L{addr['cmp_entry'] + 10:x}:" in full["cmp_entry"]
    assert f"if (ZF) {{\n if (!ecx) goto L{addr['block_entry']+15:x}\n [rcx]=eax\n}}\n[rcx+4]=edx" in auto["block_entry"]
    assert "test ecx, ecx\nif (ecx) {\n cmp dword ptr [rdx], 0\n if (!ZF) [rcx]=eax\n}\nadc eax, eax" in auto["flags"]
    assert "add rax, -8" in auto["numbers"] and "and ecx, 0xfff00000" in auto["numbers"]
    assert "rol eax, 5" in auto["numbers"] and "rol eax, 0x05" in asm["numbers"]

    # A merged condition starts at its first comparison. The close brace
    # points to the join instruction, even when it begins a new page.
    first, brace, raw = session([f"explain {addr['and']:x} 1 1", f"explain {addr['block']:x} 1 4",
                                 f"asm {addr['and'] + 4:x} 4"])
    assert first["lines"][0]["rva"] == raw["lines"][0]["rva"] == addr["and"] + 4
    assert "test ecx, ecx" in content(raw)
    assert brace["lines"] == [{"rva": addr["block"] + 13, "text": "}"}]
