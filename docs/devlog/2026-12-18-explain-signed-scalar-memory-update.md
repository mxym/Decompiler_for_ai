# Keep a signed scalar memory conversion with its arithmetic consumer

## Problem

On a stripped Linux library, ordinary Explain could print an integer-to-float conversion as assembly and its immediate scalar arithmetic on a separate line. In GSL the page break fell between the conversion and the subtraction, so the first answer did not show how the read sample was used.

This change reuses the existing compact vector row. It can join a legacy `CVTSI2SS` or `CVTSI2SD` from an actual signed m32/m64 memory operand to the next legacy scalar arithmetic instruction. The arithmetic must use the conversion's destination and a **different** XMM register. The new expression names only the low destination lane, keeps the original conversion opcode and signed source width, and mentions the original memory read once at the conversion's address. The arithmetic order, upper lanes, raw operands, and downstream stores are unchanged. The conversion is not replaced with an assumed nearest rounding, a float cast via binary64, or a fused operation.

A second memory operand, same-register scalar consumer, a different width or version, a gap or middle entry, unsupported encoding, or incomplete function is not evidence for the join. Admission excludes named or automatic-debug storage. V2 separates that admission from the renderer: reading Fields after a body is cached cannot reinterpret the physical integer operand as a floating memory load.

## Linux x64 CPU receipts

All libraries and generated controls were inspected statically; the analyzed code was not executed. Both ordinary and compact sessions used `--gpu=off`.

| Stripped library / ordinary entry | Physical pair | First normal JSON | First compact JSON |
| --- | --- | ---: | ---: |
| Pixman `+0x548b0` | m32 CVT and MUL pairs `+0x548cc/+0x548d1`, `+0x548de/+0x548e3`, `+0x548f0/+0x548f5`; original three m64 stores remain | 305 → 330 B | 305 → 330 B |
| GSL `+0x203ba0` | m64 CVT `+0x203bc8`, SUBSD `+0x203bcd`; following m64 spill `+0x203bd1` and x87 continuation remain | 225 → 238 B | 223 → 236 B |

GSL now shows `xmm1.f64=cvtsi2sd(i64(mem64[rdi]))-xmm0.f64` in the **first** answer; the subtraction was originally on page 2. Pixman puts the signed read and scale in the same expression, without claiming it removes a query. These are JSON bytes including LF, not token or performance measurements. The first-page row limit is unchanged. Following every continuation yields the original body apart from exactly the three Pixman and one GSL replacements, with anchors on actual original instructions.

For both libraries and both modes, fresh Explain, function-assembly priming, Fields priming, and Fields between two full Explain streams agree. The corresponding Fields, explicit Branch, original function-assembly, and independent Origin source lines are byte-exact to A. METIS `+0x4efc0` is a real negative: `+0x4f007` CVTSI2SS has a memory operand and `+0x4f00c` MULSS has a **second** original memory operand; the entire queried streams stay byte-exact.

Independently, swresample FDE `+0x8590` preserves all memory windows, stores, and raw lines while joining seven later-page m32→f32 pairs in both modes. Two later conversions with an intervening RSI update remain unchanged. This is a later-page control, not another first-page result. A static RIP-relative control keeps the actual conversion at `+0x3014` and source `+0x3048`, without substituting the stored −321 as a runtime value.

The registered fixture helper was checked directly on the V2 CLI: four positive and seven negative cases in each mode, including an actual m128 store that consumes the untouched upper XMM bits. It rejects the old baseline on its first expected positive. The separate standalone Linux CPU suite passed **52/52** (zero failed); the PE file is only a static rejection fixture, not a Windows runtime/build result. GCC 14 `-O2` and `-Os` assembly-only source variants emitted the same physical conversion shapes and a distinct two-memory negative. No second compiler is claimed.

## Reproduce

Use exact stock and candidate Linux analyzers with the matching stripped libraries:

```sh
printf '%s\n' 'fields 548b0' 'explain 548b0' next \
  'function-asm 548b0 128' 'branch 54901' 'origin 548d5,xmm0' |
  "$CLI" /lib/x86_64-linux-gnu/libpixman-1.so.0 --session --gpu=off
printf '%s\n' 'fields 203ba0' 'explain 203ba0' next next \
  'function-asm 203ba0 128' 'branch 203bfa' 'origin 203bd1,xmm1' |
  "$CLI" /lib/x86_64-linux-gnu/libgsl.so.28 --session-compact --gpu=off
ctest --test-dir build -R '^native_elf$' --output-on-failure
```

Controls use the same commands without executing either library. Pixman ELF SHA-256 `806ef6cd6ff8dace4332b8d611afe2f1c5ec0c1b743ea7ed0ebd48ed307618cd`; GSL `87a9a67154abe9d63a6cd2c1acaf9312d93c6e70c30cd16edc37c111fc209bf0`; swresample `789c7a327134652a0219719cba9d78adb5b7eccd0829f95ac6c30489587bf765`. Stock CLI SHA-256 `ceacd8b96401f26410047eed5d224481fe325f47e6070acc0245bdf5dda533da`; isolated V2 CLI `f5e6a5fc8ba8a4bd6c770d7b2234ff9cbd2c74a483939bb8ae3eec9aff109b00`; 52-test JUnit `d460bfe07f44188484ab2292fdf700403557fa8f3a4456c2db061abe9e5c02ae`; primary real A/B receipt `402e6d759b3e2457fa49bdeae7a833d43d8595e284b236a2f8be264f67b296fc`.

## Exact combined draft and registered test
After applying this change and the registered `native_elf` regression to the exact preceding quotient draft, all 52 selected Linux CPU tests passed. CLI SHA-256 `f55244d920102363f9b1edc412a0f7e3f9edfbe9da93bcd073204640955d8974`; JUnit `9b5c3500f2ddd37fe150abb5ef569e24a1f5658919e67dc9d17710372fff48e1`. Both real primary samples passed fresh, raw-first, Fields-first, and Fields-after-cached-Explain orders in both modes. The previous libdeflate exact quotient and unrelated Brotli/wrapper controls remained unchanged. No Windows or GPU execution was tested.

An independently frozen six-shape holdout returned 48 matching ordinary, compact, raw and detailed JSON replies after scope-reference normalization, not six additional improvements. In particular the same-address test still reports both original m64 memory accesses at +1000 and +1006. The conservative fallback and separate original runtime observations were preserved.
