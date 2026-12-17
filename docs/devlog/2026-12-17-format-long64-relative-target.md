# Preserve high bits in printed x86-64 relative branch targets

A benign Win64 fixture with image base `0x140000000` has the three bytes `67 E3 06` at RVA `0x100c`. The address-size override selects ECX for the counter test, but the near jump still computes its destination in 64-bit RIP. The destination is `0x14000100c + 3 + 6 = 0x140001015` (RVA `0x1015`). `function-asm` reported that RVA correctly. Raw `asm`, `linear-asm` and explicit `branch` printed `0x40001015`, incorrectly dropping the high bits.

The bundled formatter already computed the full destination with `ZydisCalcAbsoluteAddress`. Its automatic hex address formatter then used address width for both padding and truncation. The project-side hook keeps the original Zydis callback for ordinary address formatting. For a long64 relative immediate with address-size 32 and a computed target above 32 bits, it calls that same stock callback with a local formatter copy set to 16-digit absolute padding. The shared formatter remains immutable; the separately initialized Explain formatter already disables automatic padding and is not hooked. No bundled Zydis bytes change. This leaves decoding, target computation, control flow, relative printing, memory addresses, other modes, and already-fitting targets unchanged. See the [Intel SDM, volume 1](https://www.intel.com/content/dam/develop/external/us/en/documents-tps/253665-sdm-vol-11.pdf#page=160) for the distinction between branch operand size and address size in long64 mode.

## Validation

CPU baseline with the existing counter-predicate correction SHA-256 `4c6a20d7465b73dba792295294556aab62cc621e3dec88b1aa7896a7b79c08e8`; candidate with the project-side hook SHA-256 `70ae62a008db0464db77d8921922e4958a4262b2738ccd5d51ae4cbf2b166863`. CPU suite 52/52 (JUnit SHA-256 `09fa7fd3fc67df2c1806146ac781247752a7e5ffebd6f903e1e86d06e618f201`). The formatter unit covers a high target with forward and backward displacements; JRCXZ, low-VA JECXZ, addr32 absolute memory and legacy32 are unchanged controls.

In both ordinary and compact sessions on the same static PE fixture, the three raw target spellings each changed from `jecxz 0x40001015` to `jecxz 0x0000000140001015`. The existing Branch qualifier `taken when ecx == 0` is unchanged. The function assembly view still gives `jecxz +0x1015`, and the separate true addr32 absolute memory instruction (`67 A1 78 56 34 12` at +1015) remains `mov eax, [0x12345678]`. All other output bytes in the comparison were unchanged. Commands:

```sh
printf 'asm 100c 1\nbranch 100c\nfunction-asm 1000 12\nasm 1015 1\nlinear-asm 100c..100f 1\n' |
  "$dfa" "$fixture" --session --gpu=off
```

Two large independent raw sweep controls (LAPACK and Z3, 4096 rows each) returned byte-identical stdout; neither covers the corrected high-VA case. The 24 alternating fresh-process timings per build and library were noisy (Z3 P95 12.797 → 30.641 ms; medians lower on both). These observations include process startup and do not flush the filesystem cache or establish a speed effect. No Windows build, Windows corpus, or target execution was used in this validation.
