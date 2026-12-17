# Branch: recover the original read for a second adjacent Jcc

When two consecutive conditional jumps use the same comparison, the second starts a separate graph block. The comparison was already correctly identified for both queries, but source inspection incorrectly received the second block rather than the original comparison's block. The second query therefore omitted the data read that was already visible on the first.

The added route is confined to the second, unlabelled Jcc on the sole adjacent fall-through edge. It requires a unique resolved CMP/TEST flag writer immediately before the prior branch and an intact graph without overlap, continuation, alternate call entries, or indirect-edge tables. Plain discovery labels direct call targets even when its classified call-entry list is empty; excluding those labels prevents reusing the ordinary predecessor for a direct call into the second branch. The old same-block algorithm and the original branch and flag wording are unchanged. The extra source query walks only the existing bounded operand window; it does not repeat CFG or flag provenance analysis. The three simple witnesses each add operand-decoding work for the comparison, prior MOV and its original-address formatting. There is no latency or token claim.

## Reproduce on CPU

```sh
printf 'branch 3de06\nbranch 3de0c\nbranch 5a776\nbranch 5a77c\nexplain 3ddd0\nexplain 5a740\nasm 3ddd0\nasm 5a740\n' |
  dfa /path/to/libmpfr.so.6 --session --json --gpu=off
printf 'branch 2ca29\nbranch 2ca2f\nexplain 2ca00\nasm 2ca00\n' |
  dfa /path/to/libavutil.so.59 --session --json --gpu=off
```

Use `--session-compact` for the same checks in compact mode. Recorded input hashes: MPFR `4e3ccf5b442fc91054b0153140fe62939009f98ca1367f45de62376d5b18d28c`; AVUTIL `f68557ea26affa7f3a974feccefdf84c097aed8b695f132a6acb8cabc35077a2`.

| Second branch | Preserved comparison | Original read recovered |
| --- | --- | --- |
| MPFR Euler +3de0c | +3de02 CMP RAX | +3ddff MOV RAX, m64 |
| MPFR Catalan +5a77c | +5a772 CMP R15 | +5a76f MOV R15, m64 |
| AVUTIL channel layout +2ca2f | +2ca26 CMP EAX | +2ca24 MOV EAX, m32 |

Each affected JSON reply increased by 26 bytes including LF: 198 to 224 in --session and 165 to 191 in --session-compact. The earlier branches, Explain, raw assembly and the other replies were byte-identical. No runtime value, source type or ABI role was inferred. Independent fixtures preserved the negative results; only the eligible second jump gained a source. An earlier version also annotated a direct-call alternate entry in the tracked PE test; the final version preserves the old response in that case.

Verified CLI SHA-256 `31a11cde7cef0db317da154a461d98943dce7e67c00850321dba76f4341ce57f`; focused 3/3, JUnit `2da7b44aa736bd600ed66ee42de1ee78d5908001b5a09aa4f2e733394ec8c5c1`; CPU suite 52/52, JUnit `aa7378511aec37df0544368e0dedae227d43e7aaa68cbaba74545a388c646d5b`. Only the analyzer was run, not the analyzed libraries or fixtures.

The same tests also ran with this change on top of the separate SysV ELF
partial-return change. Real MPFR and AVUTIL replies remained byte-identical
to isolated V3, and that return-arm's independent static checker passed.
The combined selected CPU suite passed 52/52. CLI SHA-256
`9dc9725f1cf1f95ae6353ccb4fa2d55308035ab988f39bac8485424785344d31`;
CPU JUnit SHA-256
`b8394e9108e1768278ccb0eaf450a0b424cabf7548e659bba96c428fce3e841c`.
Both Linux builds shared an uncommitted GCC 14 compatibility shim.
No hosted CI, Windows, GPU or standalone packaging result is claimed.

```sh
ctest --test-dir build -R '^(evidence_views|native_paths|native_origin_joins)$' --output-on-failure
ctest --test-dir build -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure
```

Rollback: revert this commit independently; it does not alter the
partial-return proof, graph tables, or output format.
