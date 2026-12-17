# Preserve a delayed floating-point branch relation in Explain

## Reproduction

In the stripped glibc `libm.so.6` (SHA256 `6d567d53e895273ca14a1f9dc164fc6c8d39aed2f60aa46a733c2784228915f3`), run `dfa LIBM --explain=4f120 --json --gpu=off`. Also issue `explain 4f120` in `--session` and `--session-compact`. This is `fminimum_num`, real FDE [0x4f120,0x4f192). A second UCOMISD at +4f12a compares XMM0.low64 against XMM1.low64; +4f12e MOVAPD writes unrelated XMM2; +4f132 JA tests the original CF/ZF. JP +4f134 and JNE +4f136 still consume PF and ZF from that comparison.

The old ordinary page retained the comparison and register copy but rendered the JA fallthrough as `CF || ZF`. New normal Explain describes that same decision as `!(xmm0.f64 > xmm1.f64)`; compact uses the equivalent tighter typography. This includes less, equal and unordered, unlike `<=`. The comparison instruction remains present at its original position. The expression describes the old comparison's outcome if it completed normally; it does not move or repeat the hardware instruction, imply that NaN signals never trap, or change later PF/ZF tests.

## Scope and implementation

Only an already selected plain Explain condition may be changed, during final text append. The planner, cached row, assembly-vs-pseudo cost estimates, grouping and pagination use the original text. The verifier requires complete owned SysV ELF code without resume, fragment, uncertain transfers or tables. Both predecessors must be adjacent legacy instructions: a register-register scalar compare plus one full XMM copy writing neither source. The actual branch, shape and polarity are checked; an incoming edge that bypasses the compare, another flag writer, a memory compare, inline action, alternate entry or unknown evidence leaves the old answer unchanged. Raw and detailed modes do not use this presentation step. V0, which participated in ordinary pre-selection rendering, was superseded before publication. There is no dependency on direct-call navigation.

## Validation

- Real `fminimum_num` first and repeat only change the intended guard in both session modes; `next`, raw instruction output, and detailed Decompile are unchanged. Existing `fminimum` and `fmaximum_num`, a Qhull operand-overwrite example and a LittleCMS example remain byte-identical across the tested queries.
- Independent static fixture checker exercised original PF/ZF observers, operand overwrites, a fresh flag writer, a direct edge bypassing the compare, memory compare, and less/equal/greater/unordered truth conditions. It compared complete output, not only presence of an annotation.
- The new `native_predicates` test uses checked-in synthetic ELF fixture builders and ordinary temporary files, not installed libraries. It covers low64 and low32 positive copy shapes, both operand overwrites, a flag overwrite, and an alternate edge into the copy, in ordinary and compact sessions. It checks the original raw opcodes and RVAs, retained SETP/SETZ, and equality after raw/detailed queries. On the published base, the candidate with the registered test passes the 52 registered CPU tests (0 skipped). JUnit SHA256: `fee331a35ad02adb239d53c9c94dea4a4eb15507e0c8436b5f8cd591dcd8d258` (Linux GCC14 Release; local build-only GCC14 compatibility shim, excluded from this change).

All checks analyze bytes statically; analyzed targets were not run. This is one more explicit, preserved floating-point branch relation, not a new argument-recovery, cross-library prevalence, or performance result.
