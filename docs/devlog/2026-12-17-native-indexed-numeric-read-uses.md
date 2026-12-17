# 2026-12-17: Numeric use of indexed 32-bit reads

A 32-bit memory operand does not identify a numeric type. In the stripped METIS `ComputeLoadImbalance` body, two neighboring Fields rows previously said only `read32`. At RVA `+0x4f007`, `CVTSI2SS` reads a signed 32-bit weight and converts it to f32; at `+0x4f00c`, `MULSS` reads a separate f32 coefficient. The existing rows now distinguish these uses. Both physical reads are still 32 bits and keep their own addresses and derived bases.

Reuse the existing Fields observations for an unnamed, derived 32-bit location with exactly one read and no write. Require the actual decoded memory source of the numeric instruction. A plain copy, a later register-only conversion, conflicting observations of the same location, or any wider/typed path does not acquire this new interpretation. No new traversal, inferred record type, value, bounds, rounding rule, or ordinary output change.

## Reproduce

Use x86-64 `libmetis.so.5.1.0` (SHA-256 `d2e832eb73876ca526dd718e9e3bcee6e3217eb02a587c8516298617f740fc38`). Run the base and candidate with the same Linux/GCC 14 compatibility build, first with `--session`, then `--session-compact`. Use a fresh session each time:

```sh
printf 'fields 4efc0 30\nexplain 4efc0\nfunction-asm 4efc0 40\nfields 12ff0 30\n' |
  "$DFA" --session "$METIS" --gpu=off
```

The explicit Fields frame changed from 346 to 386 bytes (286 to 326 compact, counting the LF). Only the two operand descriptions changed. The ordinary first answer, physical assembly, and separate `gk_i32sum` Fields answer were byte-identical. In LAPACK `sroundup_lwork_ +0x460840`, the read at `+0x460844` and the conversion at `+0x46084a` are separate instructions; the recorded control streams were entirely unchanged.

`native_fields` also covers an independent machine-code fixture with both numeric operands, a bit-copy-only case, and two distinct reads of the same address that must stay aggregated without a single numeric role. The candidate passed 52/52 selected CPU tests using the same compatibility setup; this excludes `standalone`, `gpu_decode_unit`, and `analysis_gpu_on`.

```sh
ctest --test-dir "$BUILD" -j4 \
  -E '^(standalone|gpu_decode_unit|analysis_gpu_on)$' \
  --output-on-failure --output-junit selected.xml
```

The tests query only static analysis; they do not execute the analyzed routines. This is an instruction-level operand distinction, not a source-type inference, default-page or performance change.
