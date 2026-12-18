# Trace scalar FP-to-integer Origin through the actual XMM input

Baseline: `6e636e4b00a4de966bac34dcc3ac09344ebbcdaa`. Explicit SysV ELF integer Origin only. A decoded scalar CVTT from a register now follows the precise low 32-bit or 64-bit XMM source with the existing bounded Origin tracer. The conversion itself stays first; neither its integer value, the caller's FP environment, nor the callee's signature is inferred. This adds a bounded child trace; latency and memory cost were not measured.

- Installed libavif.so.16: `origin 7f9b,eax` keeps the conversion at +7f97 and adds the actual CALL at +7f92; `origin 7fc0,eax` keeps +7fbc and separately adds +7fb7. Both CALLs target +22e70; their physical sites stay distinct and the callee value stays unresolved. Previously locating the first CALL from the conversion required a second explicit query (`origin 7f97,xmm0.f32`); no ordinary first-page recovery is claimed. A/B ordinary and raw controls and repeated Origin were checked in both modes.
- libopus.so.0: `origin 37fcd,xmm0.f32` and `asm 37fc4 3` are byte-identical. CVTSD2SS still consumes the original f64 return lane and produces f32.
- The portable `native_origin_joins` suite generates five ELF controls in Python: legacy f32→EAX, VEX f64→RAX, a later AL overwrite, a nearer XMM zero definition, and memory-source CVTT. It checks exact physical rows, lane scope, and cold versus Explain/asm-primed equality in both modes. No fixture is executed.

- When the child still needs a predecessor, the integer view keeps its original CVTT row and scope rather than forwarding unresolved vector work under the integer query identity. The diamond test checks both upstream definitions via explicit XMM Origin and no extra integer page.
Reproduce after applying the regression:
```sh
python3 tests/test_native_origin_joins.py /path/to/baseline/dfa  # red: legacy32 only shows CVTT
python3 tests/test_native_origin_joins.py /path/to/candidate/dfa # green: existing suite + six cases
```

Verified with baseline CLI SHA-256 `b76e76412077e2ea2efb4561a3df18c99bbccef00bcad72d94be332ada33fb16` and candidate CLI SHA-256 `9c5d4074d38acd8e45cc86034a8424b26de3a4f6a7dc58e7d0751dd2ee4df861`. This isolated run did not measure throughput or execute a full CTest matrix.

Final merged-source Linux combination (DFA CLI SHA 36b1b000…): 53 passed, two GPU-only skips, no failures. Independent Pango +20fc3 retains the conversion and adds the actual entry xmm0.f64 source (104 to 172 response bytes in both modes); +2221d partial origin, both raw conversions and ordinary Explain unchanged. Windows not run.
