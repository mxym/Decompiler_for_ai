# Trace a caller's exact word reload to the callee's original read

Two stripped libuuid routines used to show the physical 16-bit stack reload without its definition. The explicit Origin query now connects each to the same direct closed helper but a different actually read word and actual store: caller `+0x3f13,ax` uses callee read `+0x3c36`, byte swap and write `+0x3c3e`; caller `+0x3f63,dx` uses callee read `+0x3c42`, byte swap and write `+0x3c4a`. These are read-time expressions, not an invented constant, an implicit read at entry, or an inferred return-buffer or parameter role.

Reuse the caller's existing physical stack-address assignment at the first unknown write in its load history. When an actual direct closed leaf call qualifies, resolve only the demanded exact slot and preserve the old fallback otherwise. This records only the local caller bases for the opted-in query, not a new shared cache; it handles moves or equivalent LEAs and non-overlapping intervening operations. The leaf proof accepts a bounded exact symbol-free extent (96 bytes/24 decoded steps, normal near return), rejects overlapping/unknown or unowned writes, and preserves the original read and write widths and versions. A genuine intervening unknown call or partial overwrite is still a stop. GNU Fortran's different-width two-output helper is not covered.

Use Linux x86-64 libuuid.so.1, SHA-256 `632fd43a9d8d6f3496833b7e62e7840f397163373dddf8b8eb0b2b7f36593117`. With the base and candidate in identical settings:

```sh
printf 'origin 3f13,ax\norigin 3f63,dx\nexplain 3f00\nexplain 3f50\norigin 3f63,dx\norigin 3f13,ax\n' |
  "$DFA" "$LIBUUID" --session --gpu=off
ctest --test-dir "$BUILD" -j2 -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure --output-junit selected.xml
```

Repeat in compact mode and reverse the warm order. Both original register/lower-byte controls and default/raw output remain unchanged; both normal standalone Origin JSON responses grew 164→215 bytes including LF. Registered tests include equivalent move/LEA placement with NOP, a disjoint write, different slot, partial overlap, unknown younger call, stack-frame reuse, alternate entry, multiple output bases, and an unowned callee extent. The exact final combined branch also reproduced the older PROJ Origin, GIF and Vorbis outputs byte for byte. All 52 selected Linux CPU tests passed; CLI `e50f53f377510947679edadb432fc5518e08e9bfa346d6bbb6174b55f37be0a8`; JUnit `2d91651baaac1abbae73e6218c64e71151c321e86d9ec6c42900ddad55c8b3fb`. The analyzer read the libraries and fixtures as data; none was executed.

For a 30-pair one-core fresh-process and 12-repeat warm smoke comparison (filesystem warm, randomized counterbalanced order), median/P95 were 1.736/2.268→1.740/2.267 ms at +3f13 and 1.693/2.332→1.799/2.512 ms at +3f63. Both warm medians were 0.006→0.007 ms; P95 0.015→0.017 ms. The +3f63 A/A cold P95 itself varied by 0.394 ms. These are explicit-query timings, not a general speed, memory or model-token result.
