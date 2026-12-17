# Preserve unrepresented XMM1 writes in floating leaf answers

## Issue

The default answer for real ALGLIB `ae_complex_from_i` was `return f64(i64(arg1))`. That is the value of the low XMM0 lane, as stated in its scope, but it left out an independent write before the return. The original instructions are:

```text
+15aea4  pxor xmm2, xmm2
+15aea8  pxor xmm1, xmm1
+15aeac  cvtsi2sd xmm2, rdi
+15aeb1  movapd xmm0, xmm2
+15aeb5  ret
```

The omitted instruction puts zero in the low 64 bits of XMM1. The same ELF's caller at +12ae42 calls through the matching dynamic export's PLT entry, then independently consumes XMM0 and XMM1 in two 64-bit stores at +12ae47 and +12ae4b. That corroborates the two physical components for this interface without assuming every runtime PLT binding. Neither debug information nor a user declaration was supplied to DFA.

## Change

The floating leaf now records the latest decoded write to each low dword of the second SysV vector register. If an untyped leaf's primary expression does not account for those still-live writes, it falls back to the ordinary physical body. The old exact coverage check for FP and memory effects still holds. A verified scalar return remains eligible for its original fold, and a narrow read cannot account for the whole low 64 bits. A value already involved in the XMM0 expression may still be another result: this is an evidence-preservation check, not dual-return or complex-type inference.

## Verification

The ALGLIB default answer keeps the original zero, conversion, XMM0 transfer, and return, in execution order:

```text
endbr64
xmm2=0
xmm1=0
cvtsi2sd xmm2, rdi
xmm0=xmm2
ret
```

There is no extra page. The complete JSON (including its newline) grows from 145 to 149 bytes. The candidate's separate `function-asm` view retains each of the six original RVAs and instructions. No different rounding mode or source type is inferred.

GNU Fortran DPROD, a separate real scalar control, remains byte-identical at 180 bytes. Its answer still widens the two original 32-bit reads (+2ba4fc and +2ba500) in order before multiplying. The test fixtures separately cover reordered writes, an independent copy, overwrite after use, narrow transfers, a same-register copy, an observed full-width dependency, and a declared scalar return.

Three registered tests passed with no failures or skips (`native_elf`, `native_debug`, `native_returns`; 3 of 55, not the full suite). Two earlier runs of the same candidate CLI found test-only assumptions: the default cost policy chose valid assembly for a tiny scalar leaf, and detailed mode added a function wrapper. The final assertions test the exact returned expression independently of those choices. Product code was not changed or rebuilt during those test-only corrections.

## Reproduce

Use separate before/after Release builds at the base `a1207927c76d3f1615370b4176784d6bcc5d1ba4` and the resulting patch. Measurements used Debian 13 and GCC 14.2 with the same local construction shim on both sides: remove only `{}` from `handlers{};` in `src/core/native_exception.hpp`. The shim is not included in this patch and these are not exact unmodified-main builds.

Match the public ELF inputs first:

| Input | SHA-256 | Query |
| --- | --- | --- |
| ALGLIB `libalglib.so.4.2` | `c332be8446fa170fe64eb89e49e00fbbdfa80c761ee77e83042d5d142d47f08a` | `--explain=15aea0`, `--function-asm=15aea0` |
| GNU Fortran `libgfortran.so.5` | `d1c716d10039872bb5481b921d2142577c7873cad4d8d9f09028231aa7e42127` | `--explain=2ba4f0` |

For each query, use `dfa <library> <query> --json --gpu=off` in a fresh process with the same application-cache settings. Configure Release with `BUILD_TESTING=ON`; for CTest use its discovered Python 3.10+ without `PYTHONOPTIMIZE` (CTest 3.21+ for the XML option):

```sh
ctest --test-dir build -R '^native_(elf|debug|returns)$' --no-tests=error \
  --output-on-failure --output-junit targeted.xml
```

The CLI analyzed but did not execute the test binaries or either library. Neither the byte comparison nor the test result is a speed, token, or overall recovery claim.
