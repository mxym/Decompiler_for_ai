# Verified file bits copied into stores

Ordinary Explain now shows proven file bits on a selected read when the same XMM value is copied into a memory store in that block. For example:

```text
xmm1={mem64[image+0x1f650],0} /* file bits 0x3ff0000000000000 */
```

In the VTK case, this answers which eight bytes are copied to the low part of two output writes without a separate file-data query. The original instruction reads eight bytes. The writes still write sixteen bytes each, and the original row and store order stay visible. The note does not infer a C type or the contents of the rest of a store.

The existing planner already follows exact low-part definitions and whole-register copies. It now accepts either an ordinary same-width scalar store or a legacy full-width XMM store as an exact use of those bits. A partial overwrite, narrower use, high-half-only store, shuffle, branch, call, or unknown source cannot carry the proof. The existing ELF mapping and relocation check is unchanged. The ordinary reply gains only the existing `file bits` comment on the physical read. No read is replaced with a constant in the analysis.

## Real-program checks

| ELF and ordinary request | Read and observed store use | JSON bytes, including LF |
| --- | --- | ---: |
| VTK CommonMath 9.3, `explain 10e00` | `+10e04` to `+10e1f` and `+10e22` | 239 → 274 |
| VTK CommonMath 9.3, `explain 114d0` | `+114d4` to `+114ec` and `+114fb` | 305 → 340 |
| zimg, `explain 12d90` | `+12db6` to `+12dca` and `+12dcd`, on the `esi == 7` arm | 303 → 338 |
| zimg, `explain 12e00` | `+12e27` to `+12e3b` and `+12e3e`, on the `esi == 7` arm | 308 → 343 |

VTK ELF SHA256: `09812d8693b3a95fb9110b3e8c45f74dd7f4754942acf7e62b7b0d900303948b`. zimg ELF SHA256: `7dc2573d9394347949132ccc3826a8ab7ff0bb534b52ad329c5764979f04f0fb`. Each observed input is the same bit pattern, `0x3ff0000000000000`; no real non-1.0 case is counted. The zimg replies still use cursor 12, with the second write on the continuation page. No claim is made for the other arm. The compact and raw assembly replies were byte-identical. GIMP and Pixman initializer replies also stayed identical: their loader tags remain outside the existing proof. The first three ordinary pages of libgfortran's `_gfortran_etime_sub` (+2b6d10) also stayed byte-identical. The existing partial function extent did not qualify to propagate the read of the `-1.0` pattern, even on the continuation.

## Reproduce

Set `DFA` to an absolute path to each CLI and `VTK` and `ZIMG` to the matching libraries above:

```sh
printf 'explain 10e00\nexplain 114d0\n' | "$DFA" --gpu=off --session "$VTK"
printf 'explain 12d90\nexplain 12e00\n' | "$DFA" --gpu=off --session "$ZIMG"
ctest --test-dir "$BUILD" \
  -R '^native_(elf|elf_exits|elf_split|callsite)$' --no-tests=error \
  --output-on-failure --output-junit focused.xml
ctest --test-dir "$BUILD" -j4 -E 'standalone|gpu_decode_unit|analysis_gpu_on' \
  --output-on-failure --output-junit cpu.xml
```

The four targeted tests passed on Linux with GCC 14. The larger CPU selection also passed 52/52, excluding `standalone`, `gpu_decode_unit`, and `analysis_gpu_on`; its JUnit SHA256 is `c2ae8eb7762f8a3d7706b0d6f3908cd87e075a3ec68d1b52143c26480009aea4`. Both builds use the same isolated C++20 exception-header compatibility shim; the baseline is the previous draft implementation, not an unmodified main build. Candidate CLI SHA256: `f0b551a31b3c6920066bb6fabed8a89c125a4ce8665c20d413116240fe2cd787`. Focused JUnit SHA256: `1b6d99d09698809915bbdd587e0be53821aef3a446c74ab508ce3c73b8a68323`. The ELF fixture checks a non-1.0 64-bit pattern and a 32-bit integer pattern, both scalar and full stores, overwritten or only partially consumed bits, address mode, section bounds, writable and relocated bytes, and the original read address through pagination. Only static queries were used. No token, broader recovery-rate, or runtime behavior claim is made.

## Timing sanity check

For each CLI and each of VTK +10e00 and zimg +12d90, alternate A/B order over 32 fresh CPU-only sessions, each with one timed first reply (including process launch) and 16 subsequent replies. This yields 32 first replies and 512 subsequent replies per CLI and site. The data below are wall-clock median / P95 in ms, not cold-disk timings.

| Site | First reply A → B | Subsequent replies A → B |
| --- | --- | --- |
| VTK +10e00 | 2.004 / 3.248 → 2.038 / 2.745 | 0.021 / 0.054 → 0.021 / 0.051 |
| zimg +12d90 | 2.104 / 8.584 → 2.157 / 5.398 | 0.017 / 0.062 → 0.017 / 0.085 |

The first-reply tails vary substantially in this small cloud check. These measurements do not establish an improvement or rule out a regression.
