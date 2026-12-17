# File values for direct scalar arithmetic

Ordinary Explain now shows a proven ELF file value on an already visible scalar arithmetic read. For example, the original `xmm1.f64-=f64[image+0x2d2ef0]` gains `/* file 1.9073486328125e-06 */`. The address, read width, operation, control flow, and page cursor remain in the answer. The previous answer was not numerically wrong; the checked operand value needed a separate lookup.

Only a selected, single-instruction legacy scalar add, subtract, multiply, or divide with a decoded m32/m64 RIP-relative memory source is eligible. This reuses the existing file-scalar proof rather than changing the loader or replacing the memory operand with a literal. It does not evaluate arithmetic, infer runtime rounding or exceptions, or change the raw, Decompile, or compact-session views.

## Static check on GNU Fortran

Use `libgfortran.so.5.0.0` SHA-256 `d1c716d10039872bb5481b921d2142577c7873cad4d8d9f09028231aa7e42127`, GNU Build ID `5467c45fc1b8cfda61c3c25f9b6ecf4aaa6f0f23`. Both values are in a read-only file-backed ELF load; the data RVAs equal the file offsets. No debug data or Project declarations were used.

| Default Explain entry | Original read | File bytes (LE) | File value | JSON bytes before → after |
| --- | --- | --- | --- | ---: |
| `_gfortran_sind_r4 +0x2b10c0` | `SUBSS m32 +0x2b10e2`, data `+0x2d33e4` | `00 00 00 3d` | `0.03125` | 403 → 422 |
| `_gfortran_sind_r8 +0x2b1a40` | `SUBSD m64 +0x2b1a66`, data `+0x2d2ef0` | `00 00 00 00 00 00 c0 3e` | `1.9073486328125e-06` | 414 → 445 |

The candidate stdout matches the two preregistered whole-JSON answers, with only the new suffix in each. Both retain `next_skip=11`. JSON byte counts include the final newline. The raw `SUBSS` and the detailed view of the same function remained byte-identical (115 and 558 bytes). An independent libwebp ELF (SHA-256 `5f547b804f9c8f70aa2d64a70d49eb406ec4e295fa0772ebcadfba719f8c8668`) also retained its raw `MULSD` and detailed arithmetic fragment byte for byte (113 and 253 bytes).

## Reproduce

Run the commands against the matching ELF with the before and after CLIs. For these measurements, both builds used the same GCC14 compatibility adjustment, not an unmodified-main build. The frozen before-default outputs came from the prior local composition with the same file evidence path; raw and detailed controls used the prior file-evidence baseline. The candidate was built separately from the file-evidence baseline plus this change.

```sh
export LC_ALL=C DEBUGINFOD_URLS=
"$DFA" "$FORTRAN_ELF" --gpu=off --json --explain=2b10c0
"$DFA" "$FORTRAN_ELF" --gpu=off --json --explain=2b1a40
"$DFA" "$FORTRAN_ELF" --gpu=off --json --asm=2b10e2 --native-limit=1
"$DFA" "$FORTRAN_ELF" --gpu=off --json --decompile=2b10c0 --native-limit=16
"$DFA" "$WEBP_ELF" --gpu=off --json --asm=5116d --native-limit=1
"$DFA" "$WEBP_ELF" --gpu=off --json --decompile=50fa0 --from=5116d --native-limit=6
ctest --test-dir "$BUILD" -R '^native_(elf|origin_slots|query)$|^evidence_views$' \
  --no-tests=error --output-on-failure
```

The isolated candidate passed all four selected tests with no skips or failures. The ELF test checks both physical read widths in a guarded branch, the original instruction address under one-row pagination, and no new annotation in raw, detailed, or compact views. The old memory expression is retained for a nonfinite payload, relocated data, writable storage, a read crossing the file-backed load boundary, VEX/packed operations, and a dynamic address. The analyzed binaries were not executed. These checks are not a token or speed benchmark.
