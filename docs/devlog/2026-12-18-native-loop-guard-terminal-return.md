# Show an immediate loop failure return at the original guard

Reuse the existing SSA guard and its proven exit. If the only break leads immediately to a full-width constant return with no calls, frame restoration, observable tail effects, or other result state, render that return at the guard in ordinary Explain. The proof also recognizes one existing empty CFG block only when it is the original decoded one-byte near RET followed by the shared normalized exit. Do not fold arbitrary empty blocks. Leave ordered reads, independent early returns, assembly and Decompile unchanged.

Verified on exact prior draft `1a463f97` and Linux x86-64 candidate `a85736c12b1bac740f3fbe9cfccbec6ec6b6bc4cfec54c0e7e1caed1f49e713f` (same GCC14 compatibility header shim, not shipped). FFTW `fftw_tensor_equal +2af60` and libaec `vector_equal +6f30` now show the first unequal pair's return 0 at the original comparison. This does not merge the two physical element reads or move later guarded pairs. The libaec first reply contains both mismatch and exhaustion results; FFTW's later comparisons and success are still beyond the first reply. Neither result removes pagination unconditionally.

| Function | Ordinary first JSONL, both modes | Ordinary complete view | Compact complete view |
| --- | ---: | ---: | ---: |
| FFTW | 417→420 B | 535→528 B | 491→484 B |
| libaec | 371→374 B | 370→363 B | 326→319 B |

Sizes include LF. Complete view uses `explain RVA 64`, first view uses `explain RVA`. Reproduce in `dfa ELF --session --gpu=off` and `--session-compact`; compare `function-asm RVA 64` and `decompile RVA 64`. The first record grows by 3 bytes to answer the mismatch result explicitly. No timing, token, or universal reduction claim.

Independent C controls at GCC O0/O2/Os confirmed unchanged post-loop read, store, computed return, and two reachable routes through a shared physical post-loop read/store. An independently checked O2 case also folds a guard with result 2, not just zero: it reads X then Y, X<Y follows an immediate return 2, X>Y returns 0, and the zero-length or fully matched path returns 1. Both ordinary modes change exactly the first guard and the now-redundant final return in the complete view. All other compiler-control streams are unchanged. The portable fixtures passed in both modes (two synthetic positives and three side-effect or value negatives), with raw read/compare RVAs +3008/+300c. The second positive proves return 2 before the guarded second read at +3011, while mismatch still returns 0 and loop completion returns 1. Use `ctest --test-dir BUILD -R '^native_scalar_ssa$' --output-on-failure` after applying the test registration. No analyzed targets run.

Selected Linux CPU suite 52/52, JUnit `31a5bbc879c180cdc2ee647843e95eb9cd211edace1fb4540820bd815f93e38b`. Run `ctest --test-dir BUILD -j1 -E 'standalone|gpu_decode_unit|analysis_gpu_on'`. Windows/GPU not tested. Independent rollback: revert this commit.
