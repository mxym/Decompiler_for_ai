# Filter existing xrefs to direct calls before pagination

## Real workflow

System `libm.so.6`, SHA-256 `6d567d53e895273ca14a1f9dc164fc6c8d39aed2f60aa46a733c2784228915f3`, build ID `befc0308f899f79b901d4e738992787368cf70f7`, has a common mathematical wrapper target at RVA `+13870`. The unchanged a1207927 GCC 14 compatibility CLI, SHA-256 `dc29dd9a2d7b07f9c2911117aa26067b9eb75df103474efbfa5964638c52a823`, returned four default xref pages: two calls in the first, only jumps in the middle two, and four more calls in the last. Overall it returned 46 index rows (six calls and 40 jumps) with `coverage:"partial"`. An explicit 46-row or larger unfiltered query can also retrieve the six sites in one request, but includes all 40 unrelated rows.

All six matching instructions independently decode as E8 calls to the exact target RVA: `+120f3`, `+12d9c`, `+17158`, `+17171`, `+17189`, `+171ac`. Their targets are not inferred from printed names. Nothing was executed inside the analyzed image, and no conclusions about the common target's internal dispatch or source parameter layout follow.

```sh
printf '%s\n' 'xref 13870' 'next' 'next' 'next' |
  DFA_CACHE=/dev/null build/dfa /usr/lib/x86_64-linux-gnu/libm.so.6 --session --gpu=off
printf '%s\n' 'xref call:13870' |
  DFA_CACHE=/dev/null build/dfa /usr/lib/x86_64-linux-gnu/libm.so.6 --session --gpu=off
build/dfa /usr/lib/x86_64-linux-gnu/libm.so.6 --xref=call:13870 --json --gpu=off
```

The final build returns the six verified sites in one default response in both ordinary and compact sessions, with the same `partial` coverage and 38 unresolved jumps. Unfiltered responses remain byte-identical across all four pages in both modes. For the same task of collecting direct callers, the ordinary JSON responses total 2,632 → 411 bytes including LF; compact totals 1,634 → 268 bytes including LF. The two first-page filtered SHA-256 values are `ce19513359ca5efcee9e81f8a3ed0d51032f7fe2687ba5a273b7760c62f38be3` and `36ac3d1481879bcac7c5f093ddc2c679e6e0588d2ee69fa4bb618fc7166a7c5c`. A separate one-row query and `next` in each mode return `+120f3` and `+12d9c` with `next_skip=1` and `2`, respectively. The reduction from four default responses is a navigation improvement, not a timing or token measurement.

## Query and cache boundary

Only the existing packed direct `Call` kind is selected; indirect calls, tail jumps, address and memory uses, import slots, and string hits are not substituted. Selection comes before ranking and skip, and one extra matching item determines continuation. In-memory, mapped, recovered and regional index paths share the selection. The default all-reference lookup, cache key, file format, index collection and reachability are unchanged. A filtered lookup can read additional compressed rows for a densely referenced target; it does not trigger a second code walk to classify kinds.

The session parser uses the usual address expansion and decimal ambiguity rules on the inner address, then restores the selector before lookup and continuation. Thus `xref call:@1` follows the most recent successful result, just like the ordinary address grammar, and an ambiguous displayed decimal must still be qualified (e.g. `call:dec:4128`).

## Regression and rollback

The registered `native_export_xref` fixture has five old xrefs to one benign leaf, at `+1000` (address), `+1007` (indirect call), `+1009/+100e` (direct calls), and `+1013` (jump). A separate unresolved indirect jump preserves honest partial coverage. The old executable returned all five and rejected the new selector. The revised test checks filtered page 1/next, large skip, unchanged unfiltered query, ordinary and compact JSON, disk reuse, standalone syntax, and @/decimal handling. The existing `xref_unit` also checks filtered rank/skip in overlapping runs, including equal keys and out-of-range skips. The final compatible CLI SHA-256 is `beaf6ecfc733d09818618e06873f04c9b2bad3df785a91f61d2c71ac4d225f28`; `xref_unit`, `native_query`, and `native_export_xref` passed 3/3 with no skips (JUnit SHA-256 `ef23a50b5055c61046b3e41ae1b10d4227b29307745194e5923185df9f9e08c6`). The previous draft passed the core selection checks but did not support inner session address expansion or ambiguity warnings; the results above use the final draft. No test executes a fixture.

Rollback removes the selector and its tests/help text; no existing index or cache migration is needed. Compatible toolchain runs do not certify an unmodified upstream GCC 14 build.

Source identities: product tree `d4ac6377b80e77da340a958204c8ef7b191e9d9c`; same GCC 14 shim tree `384f7bcdbc56e5fbb6399000122188bf6e8f70b3`. The real target has a verified unwind range `[+13870,+15e82)`. The old diagnostic reported 107,724 explored instructions, 32,301 total references, 935 roots and 38 unresolved jumps. These are coverage metadata for the whole index, not counts of direct callers.
