# Preserve indexed field stores on a proved fallthrough

Fields could report the initialization of an output buffer and a later indexed comparison while omitting the scalar store controlled by that comparison. The ordinary listing still contained the branch and write. This was missing address evidence in Fields, not an incorrect arithmetic result.

## What changed

The existing indexed-address walk can retain its captured address across one proved forward Jcc fallthrough. It records the first exact scalar MOV store with its real width, RVA, LEA anchor, and the original branch marked “not taken.” A competing predecessor, address overwrite, unknown effect, intervening potentially aliasing write, or second branch stops the proof. This is an observed conditional store, not a claim about the stored value, object type, bounds, disjointness, or execution on other paths.

Conditional evidence is a suffix: old local rows keep their order and win at the same RVA, and a pending forwarded field takes priority. The original 256-step address budget is unchanged, including the charge at the stopping Jcc. Only the additional fallthrough uses a separate allowance of 16 steps per function, subject to the same 16-step local limit.

## Reproduce

Use the same Linux x86-64 GCC 14 Release compatibility setup before and after, with the same one-line compiler shim. This is not an unmodified upstream build. The programs below are analyzed statically, never executed.

- FFmpeg `libavutil.so.59.39.100`, SHA-256 `f68557ea26affa7f3a974feccefdf84c097aed8b695f132a6acb8cabc35077a2`.
- GSL `libgsl.so.28.0.0`, SHA-256 `87a9a67154abe9d63a6cd2c1acaf9312d93c6e70c30cd16edc37c111fc209bf0`.

```sh
printf 'fields 5cbe0 120\nexplain 5cbe0\nfunction-asm 5cbe0 1000\nfields 5cbe0 120\n' |
  "$DFA" --gpu=off --session "$AVUTIL"
printf 'fields 192440 120\nexplain 192440\nfunction-asm 192440 1000\nfields 192440 120\n' |
  "$DFA" --gpu=off --session "$GSL"
ctest --test-dir "$BUILD" -j4 -E 'standalone|gpu_decode_unit|analysis_gpu_on' \
  --output-on-failure --output-junit selected.xml
```

Repeat with `--session-compact` for compact output. Use `fields 5cbe0` and `next` to compare default pages.

## Results

- **FFmpeg `av_image_fill_max_pixsteps` (+0x5cbe0):** Fields retained all 22 old rows and appended six conditional 32-bit stores: +0x5cc1e, +0x5cc3a, +0x5cc56, +0x5ccaf, +0x5ccc0, and +0x5ccd1. For example, +0x5cc16 captures the index address, +0x5cc1a reads 32 bits there, and +0x5cc1e writes 32 bits there when JLE at +0x5cc1c falls through. The 128-bit initialization at +0x5cc00 remains separate. No abbreviation assumes a later reload saw the same index. The first 12 rows and `next_skip=12` were byte-identical; later pages extend from 22 to 28 total rows. Full JSON including newline was 1577→2183 bytes, or 1247→1763 compact. Ordinary Explain and function assembly were byte-identical.
- **GSL `gsl_sort_uint_index` (+0x192440):** the stores at +0x1924f5 and +0x1925b7 have other incoming edges. Neither was relabeled; Fields, Explain, and assembly stayed byte-identical. Independent checks exercised 15 synthetic root, width, and control cases and confirmed 18 unchanged view streams on real negative controls.
- **Budget regression:** sixteen original 14-step walks and two original 16-step walks use all 256 old steps. Both late store observations survive, and only eight extra two-step witnesses are added. The registered test also checks different register copies, a NOP, an overlapping 64-bit read and 16-bit write, and preservation of older observations before new ones on one-row pages.
- **CPU regression:** 52/52 selected tests passed, with no failures or skips, excluding `standalone`, `gpu_decode_unit`, and `analysis_gpu_on`. Candidate CLI SHA-256 `2b91a7d41f0270f27f2d6d5cfcf3b0851f2fa0c95b0d7bdd779794447a4fc143`; JUnit SHA-256 `45d2262841d174c44f57edf14a3541866d3b86e6e49798f3b5a5bd754a4c8ba8`. These are static correctness and evidence tests, not a speed or token improvement claim.
