# Keep entry XMM bits in integer leaf results

## Change

A register-to-register MOVD or MOVQ from XMM to a GPR is an integer bit copy, not a floating-point conversion. The existing integer leaf evaluator can now carry the original low 32 or 64 XMM bits through its existing integer definitions and branches. The GPR destination width is checked independently: a dword write clears the upper half, but a qword transfer keeps it. The transfer does not change the saved condition flags or assign a parameter type.

This is limited to complete untyped ELF x86-64 function ranges and the existing pure integer analysis. Legacy and VEX copies must have the exact decoded source, destination, widths and actions. The proof does not follow memory reads, MMX, an unknown or rewritten vector value, calls, a loader/alternate entry or an incomplete range. The raw decoding and ordinary output cost rules are unchanged.

## Reproduce

Build before and after from matching sources and use the same toolchain and build options. The measured pair used Debian 13 GCC 14.2.0 Release builds with the same local `std::pair` portability shim; this is not a claim that unmodified main builds on that toolchain.

```sh
ctest --test-dir "$BUILD_AFTER" -R '^native_returns$' --no-tests=error --output-on-failure
for dfa in "$DFA_BEFORE" "$DFA_AFTER"; do
  printf '%s\n' 'explain 5a830' 'function-asm 5a830 32' \
    'explain 6d560' 'function-asm 6d560 32' |
    "$dfa" "$LIBM" --gpu=off --session
  printf '%s\n' 'explain 1bbd0' 'function-asm 1bbd0 32' |
    "$dfa" "$LCMS" --gpu=off --session
done
```

The inputs are the stripped x86-64 glibc `libm.so.6` (Debian GLIBC 2.41-12+deb13u6, SHA-256 `6d567d53e895273ca14a1f9dc164fc6c8d39aed2f60aa46a733c2784228915f3`) and LittleCMS `liblcms2.so.2` (SHA-256 `a0afaac586186b4e6b06c157e48c49480fde35d671052ee1309f36881a4508e7`). DFA inspected both files without executing them.

## Results

| Site and machine evidence | Ordinary default response, including JSON newline |
| --- | --- |
| glibc `__fpclassify +0x5a830`: MOVQ into RDX, both fraction halves, exponent tests, and shared EAX return at `+0x5a872` | 244 B and a continuation → 334 B and a complete expression |
| glibc `__fpclassifyf +0x6d560`: MOVD into EAX, binary32 magnitude and exponent tests, and shared EAX return at `+0x6d597` | 274 B and a continuation → 254 B and a complete expression |
| LittleCMS `_cmsFloat2Half +0x1bbd0`: m8 lookup at `+0x1bbe9` and m16 memory operand at `+0x1bbf6` | 237 B, byte-identical |

Both glibc answers now expose the five original cases in one query: zero (2), subnormal (3), normal (4), infinity (1), and NaN (0). These are the machine's return values, not inferred type or ABI declarations. An independent integer check applied the two emitted expressions to 45,056 binary64 and 4,096 binary32 bit patterns, covering both signs, every exponent, and representative payloads and boundaries. It did not run the libraries or exhaust every mantissa. Both complete glibc assembly answers (869 B and 657 B) and the LittleCMS assembly answer (507 B) matched byte for byte.

`native_returns` passed (1 selected test, 0 failures, 0 skipped). The added fixtures exercise both widths and encodings, a different register and copy schedule, dword clearing observed through RAX, and the unprojected vector-write, loader, MMX and real-load controls. On the old CLI the first fixture still emits the individual MOVD/shift rather than the complete return expression. This changes first-answer completeness, not runtime behavior, and does not establish lower latency or token use.

## Exact draft and independent controls

The same four source additions were applied to current draft #22 without
bringing in unrelated portfolio code; the exact draft composition passed 52/52
selected Linux CPU tests (standalone and two GPU targets not run). Both complete
classifier results are identical in fresh ordinary and compact sessions.
Independent GCC 14 O2/Os and Zig Clang O2 ELF objects gave 14 byte-identical
ordinary/detailed/raw triples. The fifteenth is a Clang VMOVQ/CMP/CMOVBE case:
the new expression keeps the unsigned condition and toggles bit 36 on the other
branch; its original assembly is unchanged. Real libm `nextafterf` was also
identical in full ordinary and raw queries, including observable FP and errno
effects. No target was executed.

Interleaved A/A and A/B screening on the exact draft used 32 fresh compact
processes per case/side and 24 repeated queries per process on one pinned CPU;
filesystem caches were not flushed. In compact mode, classification first JSON
is 240→334 B (binary64) and 266→254 B (binary32). Cold p95 was noisy
(7.17→7.01 ms and 4.93→4.69 ms in one A/B run; binary32 A/A 5.84–8.45 ms).
Warm p50 was higher for the longer evaluation path and reply in this screen:
6.3→10.4 μs (binary64) and 6.6→8.5 μs (binary32), with unchanged
`nextafterf` 6.5→6.6 μs. No speedup or token-count claim. The demonstrated
benefit is the complete first answer without pagination. Revert this commit
alone to restore earlier rendering; there is no dependency on another PR.
