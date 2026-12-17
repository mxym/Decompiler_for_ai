# Local integer residue predicates

## What changed

The ordinary first answer for `FLAC__format_sample_rate_is_subset` now presents its existing unsigned test as `al=(u32(ebx) % 10 == 0)`, rather than asking the reader to invert an integer multiply and rotate. The earlier call and checks, the writing of AL, and the source instruction addresses are unchanged. This is a clearer expression of the same decision, not a fix to the execution result or an optimization of the target program.

The x86-64 libFLAC 1.5.0 case is at `+0x17b50`. Its multiply (`+0x17b75`), rotate (`+0x17b7d`), unsigned compare (`+0x17b7f`), and SETBE (`+0x17b85`) remain in assembly. Modulo 2^32, 5 times `0xcccccccd` equals 1. If the rotated result is at most `0x19999999`, undoing that rotation gives twice the result: multiplying by 5 then gives exactly 10 times the result, with no wrap in this interval. Conversely, every representable unsigned multiple of ten maps back into the interval. That is why the boundary and unsigned predicate, not the multiplier alone, matter.

The change uses the existing bounded local branch-shaping pass and integer residue proof. It follows exact-width copies and rotates and verifies that the source and transformed value still have the right versions. A gap in control flow, overlapping write, unknown effect, mismatched bound or signed predicate leaves the old answer. If a later instruction still consumes the comparison flags, the old comparison is preserved. If SETcc writes the source's low byte, the right-hand side refers to the register before that write. No new scan or score change is needed. Detailed decompilation and assembly do not use this replacement.

## Validation

- Compared the existing unsigned-conversion branch with and without this change on Debian 13 x86-64, using GCC 14.2 Release and the same local `ExceptionRootScan::Personality` constructor compatibility shim on both sides. These are paired builds, not unmodified main or platform-wide results.
- libFLAC ELF SHA-256: `b39619be623caffbf2b04e7a2c9cc51b4ef20af8ae0434fb2693b50ebff9090f`. Ordinary JSONL first frame: **318 → 314 bytes**; compact: **312 → 308 bytes** (each including LF). The expression is the only changed text. Assembly, detailed decompilation, Fields, and same-library controls `+0x17b20` and `+0x17b10` were byte-identical in both session modes.
- Four positive and seven negative static PE cases passed paired ordinary and compact queries. The positive variants include a copy through another register, equivalent rotate direction and strict bound, inverse condition, and SETcc to the source's low byte. Negative controls cover a signed condition, partial writes, bypassed producer, wrong bound, and the later Jcc consuming the same CMP flags. The raw store and physical transformations are retained.
- The candidate before the test-only registration passed the 52 selected CPU tests with zero failures and skips (CLI SHA-256 `2606c995814e39ee10e3c6fec44576bd2a0a4b450f791be19bc846fe2a96fd10`, JUnit `60dc30bb90d70b6722f14f20bf653e15b06ebb69ae0ccd73302c65e743d31f0f`). The added `native_returns` regression body was also run against that same CLI. No target binary was executed.

For each paired build, set `CLI`, `BUILD`, and `FLAC` to the relevant CLI, build directory, and exact shared library, then run:

```sh
printf '%s\n' 'explain 17b50' 'function-asm 17b50 32' 'decompile 17b50 32' \
  'fields 17b50 32' 'explain 17b20' 'explain 17b10' |
  "$CLI" "$FLAC" --gpu=off --session
# Repeat with --session-compact.

ctest --test-dir "$BUILD" -R '^native_returns$' --output-on-failure
ctest --test-dir "$BUILD" -j4 -E 'standalone|gpu_decode_unit|analysis_gpu_on' \
  --output-on-failure --output-junit selected.xml
```

The CTest selection excludes the two GPU-specific cases and the standalone test. Reply sizes above are not a token, latency, or throughput measurement.

The final registered Linux CPU selection passed 52/52 on this exact tree. CLI `2606c995814e39ee10e3c6fec44576bd2a0a4b450f791be19bc846fe2a96fd10`, JUnit `6b95843a8f104a94a314e77e7e7586160c3c5a3d0fe6186fea55ef6761cf14e1`. This includes the independent early-control and actual flag-liveness regressions; it is not a claim of wider signed arithmetic support.
