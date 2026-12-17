# Expose the effective input width of scalar integer-to-float conversion

## Problem and scope

In libpng's `png_get_pixel_aspect_ratio`, the ordinary answer showed a dword load into EDX and a separate `cvtsi2ss xmm0, rdx`. The mnemonic alone reads as a signed qword conversion. The actual source qword is the zero extension of that dword, so the conversion consumes a value in `0..2^32-1`, not a signed dword.

Reuse the existing bounded reaching-value analysis to prove that bits 32–63 of the actual register version are all known zero. Where ordinary Explain has already chosen its structured view, show `xmm0.f32=cvtsi2ss(u32(rdx))` at the same instruction. Do not change the selected output form, move the original read, apply a source type to the field, or infer a callee return. The original signed-r64 conversion opcode, low XMM destination lane, rounding behavior and exceptions are unchanged. Unsupported/incomplete paths, partial writes, intervening full-width writes without proof, and a true signed-r32 conversion remain conservative. The earlier guarded denominator conversion in this function is not newly projected.

## Reproduction and results

Use separate baseline and candidate CLI builds with the same Debian 13 GCC 14.2 compatibility configuration. The build includes the pre-existing local GCC 14 compatibility shim; this is not an unmodified-main toolchain run. With the public libpng ELF `libpng16.so.16.48.0` (SHA-256 `7dd8e62ca2f3b2b3bb642e485b1324b01950aad82eb63bad2c783ac94d80c001`):

```sh
for dfa in "$BEFORE" "$AFTER"; do
  for mode in --session --session-compact; do
    printf 'explain b900\nfunction-asm b900 40\nfields b900 30\ndecompile b900 40\n' |
      "$dfa" "$PNG" --gpu=off "$mode"
  done
done
ctest --test-dir "$CANDIDATE_BUILD" -j4 \
  -E 'standalone|gpu_decode_unit|analysis_gpu_on' \
  --output-on-failure --output-junit selected.xml
```

Both transports: the complete first Explain frame was 261 → 270 bytes including LF, changing only the numerator conversion. The dword read at `+0xb928`, original conversion at `+0xb93b`, separate denominator, and later scalar division are intact. Assembly, Fields and Decompile replies were byte-identical. LittleCMS `_cmsQuantizeVal +0x268c0` and OpenCV Core `+0x269920` stayed byte-identical in ordinary view; their existing assembly choice was not replaced.

An independent static five-shape matrix covered dword and qword definitions of the same known `+2^31`, qword `+3*2^31`, qword `-2^31`, and an alternate predecessor with unproved upper bits. Only the first two gained the typed input. The registered tests also cover dword memory/LEA writes, an intervening NOP, partial and full-width overwrites, and an actual signed 32-bit input. The initial selected run passed 51/52: an older unsigned-load fixture expected the old raw spelling. A test-only change now checks the exact structured result and independently anchors its original 4-byte load and r64 FP operation; the separate signed-memory cases and other old controls stayed strict. The repeat passed 52/52, zero skipped, on the same candidate CLI (SHA-256 `479787e34f7081a70d247e08214f21ef80601f79b0635fde04932879dab5d80f`; JUnit `97906d6252aca0922b821c5db6847691392449daedfd1644f2aa9e8e46a9c761`). Only static analysis was used. No query latency, token saving, runtime FP result, or cross-platform coverage was measured.
