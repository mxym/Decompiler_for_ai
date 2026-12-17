# Navigate to a second verified loop on a different page

LittleCMS liblcms2.so.2 SHA-256 a0afaac586186b4e6b06c157e48c49480fde35d671052ee1309f36881a4508e7, ordinary `explain 34950` (Lab-to-LCh). The original view bookmarked the subtract loop (+34a18→+34a10). The adding loop (+34a38→+34a30) required four `next` requests to reach its actual ADDSD row. Confirm both physical edges using objdump -d --disassemble=cmsLab2LCh.

V2 preserves the first bookmark and optionally adds one later, disjoint loop with a physically rendered head on a separate existing page. It reuses the paid decode/body walk, checks actual instruction identity, and declines split/switch/alternate-entry cases. No second instruction traversal, decoder, or new index. The existing candidate-map walk covers collected cycle records; it does not prove input feasibility or full SCC independence.

V0 used the wrong listing type for alternate entries and did not compile. V1 uses the existing non-branch target bit, but in the real file the synthetic `do {` at +34a30 and the actual ADDSD have the same RVA and straddle the old page boundary (rows 46 and 47). V2 compares the exact decoded instruction witness, not the first textual row at its RVA. The tracked unit covers the split, excludes a same-page case, and rejects alternate entry without losing the primary bookmark.

Isolated V2 A/B: first reply rose 333→367 bytes excluding LF, from one to two exact navigation anchors in ordinary and compact modes. In a fresh session, `explain 34950` then `asm @2 1` selects +34a30 ADDSD; on A @2 denotes the function entry +34950, not that cycle. Reassemble sequential pages after stripping only navigation rows: original statements match line for line, and raw assembly matches byte for byte. A new navigation row can change the physical first-page cutoff and continuation skips; the body stream is intact. No performance or general data-recovery claim.

Reproduce using the library above and the exact #20 base and candidate in the same Debian 13/GCC 14 CPU compatibility setup. Before the test, no sample program is executed:

```sh
printf 'explain 34950\nasm @2 1\n' | "$DFA" "$LCMS" --session --gpu=off
printf 'explain 34950\nnext\nnext\nnext\nnext\n' | "$DFA" "$LCMS" --session-compact --gpu=off
printf 'function-asm 34950 150\n' | "$DFA" "$LCMS" --session --gpu=off
ctest --test-dir "$BUILD" -j2 -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure --output-junit selected.xml
```

The final exact #20 integration preserved all 58 main physical statement lines after removing only navigation rows. The real LittleCMS `cmsTagLinkedTo` `+0x24740` control was byte-identical in ordinary and compact, including raw assembly. The selected Linux CPU suite passed 52/52. CLI SHA-256 `a0b56770b80bec25df9adca36e9e65afcb03aa7dcc2b4c45e2293d0c25f5ce2e`; JUnit SHA-256 `56569e1e21209bd481376c3fe9b5e6de6b4cdddfb53b71d19c800d53e941cd82`. No GPU, standalone, or Windows measurement.
