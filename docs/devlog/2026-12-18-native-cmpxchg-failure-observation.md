# Identify the original compare-exchange observation on its failure edge

Explicit Origin used to report a conditional LOCK CMPXCHG accumulator write even where the selected edge proved the comparison failed. On that edge, EAX or RAX holds the value observed by the original atomic operation. This is not a second memory read. [Intel SDM: CMPXCHG](https://cdrdv2-public.intel.com/874240/325462-090-sdm-vol-1-2abcd-3abcd-4.pdf#page=894)

The original Origin history must already cross an unambiguous conditional edge into the use block. The backward decode proves the exact ZF=0 edge, that the operation owns the branch's ZF, and that no intervening instruction overwrote the requested accumulator. The pilot accepts only exact EAX/m32 or RAX/m64, a legacy locked instruction, and its original simple 64-bit address. Scope and instruction anchor stay local. It infers neither a concrete memory value nor a source signature, memory-order level, success-arm value, or behavior on a join.

| Installed x86-64 ELF | Explicit query | Original operation and edge | First session response A → B |
| --- | --- | --- | --- |
| libatomic | `origin 348f,eax` | +3486 original m32; +348d JZ fall-through | 159 → 175 B |
| libatomic | `origin 3631,rax` | +3627 original m64; +362f JZ fall-through | 159 → 175 B |
| libgomp | `origin 23a92,eax` | +23a8b original m32; +23a8f JNZ taken | 160 → 177 B |

Bytes are one cold newline-terminated `--session --gpu=off` reply, not token counts or performance. To reproduce, feed the table's Origin query to each analyzer with the corresponding installed library path. Exact analyzers: A `57e6c3c4dcc337c07001843fb990ab3bc67c0bd5dad1851a8d7b164db9e1ea4b` (exact prior draft `4265aec9`); B `6b5e9444c2f3f7880b4eda5b9b749e63d8d58d10492c430fd7a02e5c126b3be7`. The test binaries were analyzed, never executed.

All three physical uses from two independent libraries matched in normal and compact sessions. The opposite or joined use, Branch, ordinary Explain, Decompile, raw function assembly and Fields were unchanged after resolving compact scope references. Each successful witness remained at the same atomic instruction with the same requested width and explicit edge. The fixture checks covered 13 primary shapes and four additional unchanged negatives in both modes, including overwritten ZF (TEST and SAHF), AL/AH edits, alternate entry, join, success arm, width mismatch, address/segment overrides, unlocked case and pre-write accumulator addressing. The tracked test in `test_native_origin_joins.py` checks the two edge directions and representative refusals without running the fixture. The selected Linux CPU suite passed 52/52, JUnit `c94b90b846cdfccb446b595229e22b26239dc4c8e08505640caac9257e8b2ef8`. Reproduce with `ctest --test-dir BUILD -j1 -E 'standalone|gpu_decode_unit|analysis_gpu_on'` in the same GCC14 compatibility build (private header shim not shipped). Windows and GPU were not run. Revert this change independently.

For a known use at these sites, the equivalent old manual workflow combined Origin, Branch and raw ASM to connect the original writer with this exact edge. That measured workflow went from three queries to one: 514 → 175 B for either libatomic use, and 490 → 177 B for the libgomp use (same in both session modes). This comparison counts only those specific workflows, not all Origin queries.
