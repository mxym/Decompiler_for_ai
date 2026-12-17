# 2026-12-17: Keep the signed guard when simplifying a counted loop

ARPACK's `icnteq_` ordinary answer previously printed a post-tested pointer loop. It was correct, but determining the trip count required working out the one-past pointer by hand. The default answer now says `repeat v1`, where `v1` is the single observed m32 count read at `+0x32aa4`.

The original `i32(v1) <= 0` return stays before the needle read at `+0x32aad`. On its continuation, the already-loaded count is in `[1, INT32_MAX]`. The existing SSA proof matches the same count value in the end pointer and a four-byte cursor increment. For any earlier iteration, the difference from the end is nonzero modulo 2^64, even if the base arithmetic wraps. The m32 comparison at `+0x32ac2` remains in the loop, before the cursor's next value. The trip count describes normal completion, not freedom from memory faults.

Only the ordinary loop header and latch change. No read moves across the guard, and no new decode or CFG walk is needed. The fallback requires an exact function extent, one normal loop, the same materialized count version, and an explicit signed guard. Different reaching loads, unsigned/strict-negative guards, mismatched stride or displacement, early loop exits, calls and observable stores are deliberately not generalized.

## Reproduce and verify

Use x86-64 `libarpack.so.2.1.0` (SHA-256 `22145260dc30fae16ae703137f2713a67590e2beefc69db3d6ee83224a937fc9`), no debug declarations, and compare the base and candidate from the same Linux/GCC 14 compatibility build. Repeat the session with `--session-compact`:

```sh
printf 'explain 32aa0\nfunction-asm 32aa0 64\nfields 32aa0 64\n' |
  "$DFA" --session "$ARPACK" --gpu=off
"$DFA" "$ARPACK" --decompile=32aa0 --native-limit=64 --json --gpu=off
```

The complete default frame changed from 321 to 272 bytes including LF in both transports. Full raw assembly, the recorded Fields frames, and the separate Decompile pair (338 bytes) were byte-identical. The ARPACK `iset_` control at `+0x32b80` retains its conditional and paired writes; LAPACK `iladlc_` at `+0x3553c0` retains its two loops and early exits. Their recorded answers were unchanged.

`native_scalar_ssa` checks two instruction forms (TEST/SUB and CMP/LEA with a NOP), original read and page anchors, detailed Decompile, and six conservative negative cases. The isolated candidate passed all 52 selected CPU tests with no failures or skips; the GPU-specific and standalone tests were not run.

```sh
ctest --test-dir "$BUILD" -j4 \
  -E '^(standalone|gpu_decode_unit|analysis_gpu_on)$' \
  --output-on-failure --output-junit selected.xml
```

Only static queries ran against the analyzed libraries and fixtures. These reply sizes are not token or latency measurements.
