# Preserve an unresolved call site at the comparison that used it

This changes only explicit register Origin on proved, complete SysV ELF local paths. It is not an ordinary Explain, call-argument, return-signature, or numerical value recovery.

The existing CMOV Origin logic distinguishes the flags producer from the data consumed later. When a compare register is reused between the compare and CMOV, it already walks backward from the exact CMP/TEST in a separate first-write query. That query could stop at an unresolved CALL and emit the call RVA. The caller discarded the row because the register value was unresolved. A follow-up Origin at the original comparison recovered the same physical call row without resolving the value.

Keep the physical direct-call RVA, not its unknown contents. A small optional marker is set only by the existing unresolved E8 case while walking a contiguous compare-time history; a taken branch, opaque transfer, mixed predecessor, unproved function entry, incomplete/overlapping/resumed graph, or another defining write prevents it. The existing lookups, decoder walks and scope remain; the fallback performs no new decoder call, call-summary request, or graph scan. The added suffix stays in the same existing flags row and names the register at comparison; the CALL may have left the register unchanged or returned any value.

Two stripped shared-object checks, whose dynamic exports are only used here for reproducibility:

- MPC libmpc.so.3 SHA256 `0b478209dd7a8bc37b4f4627795f9214f02572393bacbac04b8fe610ea22e5d0`: `origin 15942,ecx` has TEST EAX at +15930, overwritten by MOV EAX,8 at +15932. The physical boundary for the compare is the second same-target CALL +15911, not +158fb. The independent `origin 15918,r12d` remains attached to the first CALL.
- GSL libgsl.so.28 SHA256 `87a9a67154abe9d63a6cd2c1acaf9312d93c6e70c30cd16edc37c111fc209bf0`: `origin 1570cd,eax` has TEST EAX at +1570c1 followed by MOV EAX,0x15, while the earlier physical boundary is +1570bc. The new note may say value unresolved, not that a particular result or signature is known.

Verification contract for the normal/compact session and after warming with other views: add only one inline suffix on each expected flags row. All existing sites, lines, scope and pagination remain unchanged. Exact raw, ordinary Explain, Decompile and the explicit comparison-time Origin stay unchanged. The registered inert ELF cases include ordinary direct positive, mixed predecessor, genuinely partial graph, absent post-TEST rewrite, intervening flags writer, previously resolved leaf, local pre-TEST definition, and a direct-jump discontinuity. Only the analyzer ran; no analyzed ELF was executed.



## Measured before/after

With the preceding #24 commit as A, the question ‘which original direct call could supply this TEST input?’ now takes one Origin instead of Origin plus a follow-up Origin at the compare. Including JSON terminators in both modes, MPC totals 511→411 B and GSL 427→326 B. The first response alone grows from 354→411 B and 268→326 B respectively. This is provenance, not a claimed return value, token saving, or speed-up.

Exact Linux x86-64 CPU Release passed 52/52 selected tests, including `native_origin_joins`. The same linked binary passed both real sites, one independent positive and seven unchanged synthetic controls in each mode; raw, ordinary and detailed replies stayed exact. Tested DFA `11518ee9e2f6c0c8d27ac6e3af609067ff90ca76043b7fba9233cf044f4ef7c8`; JUnit `f8827169f81f04da27db147b2c368172a1af1c5ded2a6fdcd9d185e3b31c7462`. Reproduce the portable gate with `ctest --test-dir build --output-on-failure -R '^native_origin_joins$'`.
