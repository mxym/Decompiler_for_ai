# Keep a word read's extension through conversion to f64

The float evaluator already handled integer register conversion. It now also carries one proven, ordinary m16 read through a dword sign or zero extension and a final CVTSI2SD from that dword value. This reuses the existing ordered read rows and definition checks. An exact dword copy keeps the value; a new load through an address derived from it does not. A partial overwrite, store, extra floating-point operation, wider conversion, or unverified function boundary keeps the previous behavior.

A dword write clears the upper half of the enclosing GPR. For source bits `0xffff`, sign-extension to EAX followed by conversion of EAX gives `-1.0`; zero-extension and conversion of EAX gives `65535.0`. Sign-extension to EAX followed by conversion of RAX instead gives `4294967295.0`. The last case deliberately stays outside this rule. All of these values fit exactly in binary64. No inferred field type or prototype substitutes for the decoded instruction widths.

## Real stripped x86-64 VTK Core

Two standalone, anonymous FDE ranges in `libvtkCommonCore-9.3.so.9.3` have the same physical layout: three independent m64 pointer reads, then an indexed m16 read and a signed **dword** CVTSI2SD. They differ in the actual extension of the word:

| Entry | Original reads in execution order | Conversion | Ordinary JSON including LF |
|---|---|---|---|
| `+0x628ae0` | `+0x628ae4/+0x628aef/+0x628af6` m64, `+0x628afa` signed m16 | `+0x628afe`, `return f64(i16(v4))` | 199 → 245 B |
| `+0x628860` | `+0x628864/+0x62886f/+0x628876` m64, `+0x62887a` zero-extended m16 | `+0x62887e`, `return f64(u16(v4))` | 199 → 245 B |

Each first answer contains the complete value computation; the four original reads remain separate and in order. The signed case reads:

```text
v1 = mem64[arg1 + 8]
v2 = mem64[v1 + 336]
v3 = mem64[v2 + 80]
v4 = mem16[v3 + u64(i32(arg2)) * 2]
return f64(i16(v4))
```

The unsigned case differs only in the last line and physical addresses. Both full raw replies remain byte-identical (428 bytes each). The old ordinary replies already distinguished `i16` from `u16`; they left the conversion in raw instruction form. This change connects the old read and the old numerical conversion, rather than fixing an incorrect width or value. The larger answers are not a token, latency or population-coverage claim. There was no Project, debug attachment, or reconstruction of an object or function prototype.

## Reproduce

Use separate Release builds of the same PR #22 base with the signed-memory and ordered-floating-point changes present on both sides. The measured Linux builds used GCC 14.2.0 and the same local build-compatibility shim. A SHA-256: `f299ec4607f1c542dfa11e6eda7614e28adc85c52dc0549fe32a6ab8fe03d973`. B: `cd62bad276d9baaef640e31457ab994db4909636d0cd4e43c097bb4de1a0884a`. The VTK ELF SHA-256 is `845f6c3c64eae641aab525b6ae6948ea5351fcb043bb8431dd5eec4897c81fc3`; GNU build ID `8b2d9d026966a2751e350a2893b0fd5694cf867c`.

```sh
printf '%s\n' 'explain 628ae0' 'explain 628860' \
    'function-asm 628ae0' 'function-asm 628860' |
    "$DFA" "$VTK_ELF" --session --gpu=off --json
ctest --test-dir "$BUILD_B" --no-tests=error --output-on-failure \
    -E '^(gpu_decode_unit|analysis_gpu_on|standalone)$' --output-junit extended-word.xml
```

All 52 selected CPU tests passed, with no failures or skips (JUnit SHA-256 `7c5f492b33f34736dde03abf7022eb5718708c270870a5f67b4531bb25c50af8`). The registered return test covers dword copy/NOP, ordered pointer reads, a new m64 read using the word as an address, a partial byte overwrite, a possible alias store, the wider RAX conversion and an ELF loader entry. Ordinary GEOS, LAPACK, GSL and GIMP control replies remain byte-identical. No target ran, and this is not a GPU or cross-platform result. Roll back the evaluator and its regression together.
