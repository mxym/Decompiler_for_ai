# Keep signed memory width in scalar integer-to-double returns

The scalar evaluator already represented register-source CVTSI2SD. A memory source now uses the same signed numerical conversion with the original m32 or m64 read. A complete untyped ELF leaf can return the expression at the physical conversion instruction, without treating the read as a floating payload or guessing a source member type. The old path remains for ELF loader entries, extra effects, unsupported precisions, unknown paths, and unaccounted XMM1 writes.

Every signed i32 value fits exactly in binary64. Not every signed i64 value does: the f64 operation represents the original conversion, whose inexact results follow MXCSR rounding ([Intel instruction reference](https://cdrdv2-public.intel.com/782156/325383-sdm-vol-2abcd.pdf#page=404)). This does not replace the read with a value, assume a rounding mode, or reinterpret the integer bits as a double.

## Real stripped x86-64 libraries

| Input | Physical conversion | New ordinary answer | JSON bytes, including LF |
| --- | --- | --- | --- |
| GEOS 3.13.1 `CommonBits::getCommon`, entry `+0x29e0a0` | `+0x29e0a8`, signed m64 at `[rdi+8]` | `return f64(i64(mem64[arg1 + 8]))` | 144 → 156 |
| LAPACK 3.12.1 `droundup_lwork_`, entry `+0x2d5b40` | `+0x2d5b48`, signed m32 at `[rdi]` | `return f64(i32(mem32[arg1]))` | 142 → 152 |

Both first answers change from four instruction rows to one complete return expression anchored at the conversion. The explicit asm replies at the two conversion addresses are byte-identical (129 and 124 bytes respectively). The LAPACK `sroundup_lwork_` control at `+0x460840` retains its f32 conversion, integer round-trip and conditional multiply; all 212 bytes are unchanged. The GSL `gsl_pow_4` control at `+0x21f760` is unchanged at 132 bytes. The old assembly was correct. These are changes in visible value and width, not measurements of tokens, speed, or runtime floating-point exceptions.

Source cross-checks: [GEOS 3.13.1](https://raw.githubusercontent.com/libgeos/geos/3.13.1/src/precision/CommonBits.cpp), [LAPACK double helper](https://raw.githubusercontent.com/Reference-LAPACK/lapack/v3.12.1/INSTALL/droundup_lwork.f) and [single helper](https://raw.githubusercontent.com/Reference-LAPACK/lapack/v3.12.1/INSTALL/sroundup_lwork.f).

## Reproduce

Use two out-of-tree Release builds of the same base (`012d9ccdb1efe1914049cee26c9110aac07769bd`), before/after this change. Both used the same local GCC 14.2.0 build-compatibility shim; it is not part of this patch. Use the following input hashes and repeat the static commands with both CLIs:

- `GEOS_ELF`: `6c45eaeaa14224a136814fde55a67de4d7ff030c77aa0dc147e9a34dcd0c9379`.
- `LAPACK_ELF`: `7efae004d2cafae3d37c7690bbf3c1ad9e4cd01db01c125755d2db74f7a565b1`.

```sh
"$DFA" "$GEOS_ELF" --explain=29e0a0 --gpu=off --json
"$DFA" "$GEOS_ELF" --asm=29e0a8 --native-limit=2 --gpu=off --json
"$DFA" "$LAPACK_ELF" --explain=2d5b40 --gpu=off --json
"$DFA" "$LAPACK_ELF" --asm=2d5b48 --native-limit=2 --gpu=off --json
"$DFA" "$LAPACK_ELF" --explain=460840 --gpu=off --json
ctest --test-dir "$BUILD_AFTER" -R '^native_(elf|elf_split|debug|returns)$' \
    --no-tests=error --output-on-failure --output-junit signed-memory-f64.xml
```

Four of 55 registered tests passed, with zero failures or skips. The regression checks both physical read widths and `asm @1` at the conversion. Controls keep an unsigned m32 load through EAX followed by a register conversion, a separate FP operation, an f32 target, an independent XMM1 write, and an ELF loader entry on their former paths. No analyzed target ran. Roll back by reverting the evaluator and its regression together.

## Expanded regression gate

The exact draft-based composition passed all 52 selected CPU tests, with zero failures or skips (standalone and two GPU-only checks excluded; not hosted CI). CLI SHA-256 `7aa4676b16464e438e80dd738a9fff5b40f63dca3828fb1d639ead704af284e9`, JUnit SHA-256 `35062d3e61be7467541bb97c2532408f809499d9d9f6cc1abd1473979c60ed38`.
