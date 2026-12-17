# Preserve physical saves while compacting a dead-flags zero

A normal Explain page can spend separate rows on callee-register saves when a full, independent register zero separates them. In the existing proven frame summary, accept that zero only if its flags are dead and it cannot change a register later saved in the group. Keep the zero and all non-save rows in order. The grouped push text summarizes the original push order; it does not move machine instructions. The original assembly and detailed decompilation stay intact.

## Reproduce

Using the Linux x86-64 CPU build, feed `explain 29f780`, `explain 29f780 40`, `function-asm 29f780 40` and `decompile 29f780 40` to DFA on Debian's `liblapack.so.3` (SHA-256 `7efae004d2cafae3d37c7690bbf3c1ad9e4cd01db01c125755d2db74f7a565b1`) with `--session --gpu=off`, then with `--session-compact --gpu=off`. The portable test runs static DFA queries over encoded ELF fixtures, not the fixtures themselves:

```sh
ctest --test-dir BUILD -R '^native_elf$' --output-on-failure
```

The comparison used the baseline source at `a0f1f114` and the same isolated GCC 14 compatibility adjustment for both builds, not an exact stock-main build. Candidate CLI SHA-256: `ff6ad072a21551027506d31a301da59d679fac05ef46c19fbef24b353547970f`.

- LAPACK `dlaswp_ +29f780`: both default pages now include the signed increment guard `i32(r12d) > 0`; previously it required further output. JSON including LF: 321 → 344 bytes normal, 321 → 340 compact. The candidate still has a continuation.
- LAPACK `claswp_ +136620`: the first page includes the increment load and TEST, but not the guard; 316 → 330 bytes in either mode.
- MPFR `mpfr_mul_2ui +25650`: 274 → 258 bytes normal, 270 → 254 compact. The actual guard is still on a later page. Do not count it as a first-page guard recovered.
- Raw and detailed replies for these sites were byte-identical for the paired build. The five portable fixtures check the positive and the live-flags, changed-save-value, stack-read and alternate-entry vetoes, in both modes. The positive retains the original three push addresses and zero address in raw assembly.

No runtime, tokens, or broader prologue-recovery claim. Revert the save-summary source change and its registered test together.

The exact combined Linux CPU suite passed 52/52 after registration. Reproduce with `ctest --test-dir BUILD -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure`. JUnit SHA-256 `781568324e0c0bb6153103ba0edd0406f20ae443a84c55b482f48c3307e8c6e4`.
