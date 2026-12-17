# Reuse an ordered scalar value without repeating its read

DFA already puts memory reads and floating-point operations into ordered rows in short scalar leaves. It used to reject a calculation such as `x*x` when the two operands came from the same already-bound memory read. The evaluator now reuses that binding when its width, effect set and physical producer agree. Two loads with the same address text still have separate bindings. No memory-source case starts a new binding through this rule; the existing eight-row budget, ABI and whole-function checks remain in effect.

## Real stripped x86-64 libraries

| Library and entry | Physical operations retained | Ordinary JSON bytes, including LF |
|---|---|---|
| GIMP 3.0.4, `gimp_vector2_length +0x3430` | m64 reads `+0x3434/+0x3438`; MULSD `+0x343d/+0x3441`, ADDSD `+0x3445`, SQRTSD `+0x3449` | 216 → 217 |
| Open CASCADE 7.8.1, `NCollection_Vec2<double>::Modulus +0x1b0570` | m64 reads `+0x1b0574/+0x1b0578`; MULSD `+0x1b057d/+0x1b0581`, ADDSD `+0x1b0585`, SQRTSD `+0x1b0589` | 218 → 219 |
| Open CASCADE 7.8.1, `NCollection_Vec2<double>::SquareModulus +0x1b0590` | m64 reads `+0x1b0594/+0x1b0598`; MULSD `+0x1b059d/+0x1b05a1`, ADDSD `+0x1b05a5`; no square root | 199 → 202 |

The old assembly was correct. The complete first answer now shows how the two reads feed the low-f64 computation, once each and in machine order. GIMP and Open CASCADE `Modulus` emit:

```text
v1 = f64[arg1]
v2 = f64[arg1 + 8]
v3 = v1 * v1
v4 = v2 * v2
v5 = v3 + v4
return sqrtsd(v5)
```

`SquareModulus` instead ends with `return v3 + v4`. The complete raw replies for all three functions are byte-identical (373, 389 and 346 bytes). The GIMP determinant already recovered correctly and remains byte-identical at 223 bytes. GIMP's three-component length needs nine ordered effects and still falls back to its original 284-byte assembly reply. Existing GEOS signed m64, LAPACK signed m32 and GSL `pow_4` replies also stayed byte-identical. No branch or source type is inferred, no floating-point operation is fused or reassociated, and no rounding mode or runtime exception result is assumed. This is a readability improvement, not a token or latency claim.

Reference sources: [GIMP 3.0.4](https://raw.githubusercontent.com/GNOME/gimp/GIMP_3_0_4/libgimpmath/gimpvector.c#L102-L114) and [Open CASCADE 7.8.1](https://raw.githubusercontent.com/Open-Cascade-SAS/OCCT/V7_8_1/src/NCollection/NCollection_Vec2.hxx#L246-L257). The static queries did not load a Project or attach debug information.

## Reproduce

Build A and B in separate Release directories with the same inputs and compiler. These runs used GCC 14.2.0 and the same local build-compatibility shim; the tested base was PR #22 at `012d9ccdb1efe1914049cee26c9110aac07769bd` plus the separate signed-memory conversion change, not unmodified main. The A and B executable SHA-256 values were `7aa4676b16464e438e80dd738a9fff5b40f63dca3828fb1d639ead704af284e9` and `f299ec4607f1c542dfa11e6eda7614e28adc85c52dc0549fe32a6ab8fe03d973`.

- `GIMP_ELF`, `libgimpmath-3.0.so.0.0.4`: `c361cb08804145fb926103a3b4fb56d4c1692f871576392129b843c90741f2f0`.
- `OCCT_ELF`, `libTKMath.so.7.8.1`: `41fd3d5373aca5535a09e68be440d60988bef0790839d92d7429be9eabe61b31`.

Repeat the static queries with each executable:

```sh
for rva in 3430 2690 38e0; do
    "$DFA" "$GIMP_ELF" --explain="$rva" --gpu=off --json
done
"$DFA" "$GIMP_ELF" --function-asm=3430 --gpu=off --json
for rva in 1b0570 1b0590; do
    "$DFA" "$OCCT_ELF" --explain="$rva" --gpu=off --json
    "$DFA" "$OCCT_ELF" --function-asm="$rva" --gpu=off --json
done
ctest --test-dir "$BUILD_B" --no-tests=error --output-on-failure \
    -E '^(gpu_decode_unit|analysis_gpu_on|standalone)$' --output-junit ordered-float.xml
```

The first selected CPU run passed 51/52; the one failure expected `qword ptr` in the existing syntax for a MOVSD store. Correcting that expectation alone, without rebuilding B or modifying the fixture bytes, gave **52/52**, zero skips (JUnit SHA-256 `664516a585c00c6f875f47c7579de6d6e4a7f87a4b9be9fb56efd847ee16e553`). The regression checks an ordered copy/NOP variant, distinct same-address reads, an aliasing store, a partial MOVSS overwrite, a separate XMM1 write, and an ELF loader-entry fallback. No target program ran. This is not an all-platform or GPU test. Roll back the evaluator change and its registered regression together.
