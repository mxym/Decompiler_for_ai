# Explain: retain an already proven full predicate after MOVZX

## Reproduction

Compile `int near_zero(int32_t x) { return x > -50 && x < 92; }` with GCC 14 at `-O1`, `-O2`, and `-Os`; check the emitted opcodes before passing the fixture to the static CPU analyzer. No target execution is needed. At `-O1` the exact body is `83 c7 31 81 ff 8c 00 00 00 0f 96 c0 0f b6 c0 c3`: ADD EDI,49; CMP EDI,140; SETBE AL; MOVZX EAX,AL; RET. Query the same entry in Explain and Decompile, both ordinary and compact, and retain the raw assembly for comparison. The predicate is `u32(arg1 + 49) <= 140`, including at the signed 32-bit endpoints: addition wraps and the comparison is unsigned.

## Change

Explain previously selected five assembly rows even though Decompile already proved the full predicate. Accept the existing short-predicate display gate on a complete, straight-line, read-free leaf when the already-evaluated RAX value is a 64-bit-available comparison bounded by 1, and its final contiguous instructions are SETcc AL, MOVZX EAX,AL and a plain near RET without an alternate entry. MOVZX defines the 32-bit destination and its architectural high half is cleared; SETcc AL alone cannot prove this. No new decoder pass, evaluator rule, length threshold change, or prototype inference.

## Verification

- Exact candidate CPU build, CLI SHA-256 prefix `89dc3d1e`: 52/52 passed, zero skipped; JUnit SHA-256 prefix `97b6fe8f`.
- Ordinary and compact `-O1` Explain: five raw rows to one predicate row, matching the existing Decompile expression. No expression, raw instruction, or code-range change. `-O2` and `-Os` were already correct and stayed byte-identical, as did Decompile and assembly.
- Registered negative controls include SETcc without widening, a different source byte, an intervening AL write, and a subsequent consumer of OF.
- Four natural libgfortran/MPFR controls stayed byte-identical in both modes. The measured improvement is in compiler-generated fixtures only; no new natural-library coverage or latency benefit was demonstrated.
