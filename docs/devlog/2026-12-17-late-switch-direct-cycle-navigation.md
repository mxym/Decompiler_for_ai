# Keep a direct-loop shortcut when late compact switches need no outline

## Reproduce

The original and revised builds use public source at `a1207927` with the same separate GCC 14 compatibility header shim, Debian 13, CPU only. The ordinary source reconstruction tree is `76358c6e1188f3bac91f10ce4e431f5c0e6b889e`; the revised product tree is `b2a1b14fba565cb01c46834c955ba1b437b4751c`, or `f0697502f4346ad5074b4dd49755e364004ece03` including the shim. This does not establish a clean GCC 14 build of unmodified upstream.

```sh
sha256sum /usr/bin/od
printf '%s\n' 'explain dc20' 'next' |
  build/dfa /usr/bin/od --session --gpu=off
# Keep the navigation request immediately after the outline.
printf '%s\n' 'explain dc20' 'explain @1' |
  build/dfa /usr/bin/od --session --gpu=off
build/dfa /usr/bin/od --explain=dc20 --from=e3cb --native-limit=12 --json --gpu=off
```

The tested GNU `od` image SHA-256 is `ca16d7371fff2f206e104955a5cc1e5765cf9301707f438e6b00ff82f2979861`. It has dynamic exports and debug-link metadata but no static symbol table or embedded DWARF. Its unwind range is `[+dc20,+eaf1)`. DFA analyzed the image as data; the image did not run.

## Observed result

The old default showed the initial body, no outline, and consumed 11 rows. The compact switch descriptions were far enough inside the same full function that none qualified for the initial switch outline. The revised default adds exactly `+e3cb CFG cycle: back from +0xe404` and `outline_rows=1` on both ordinary and compact sessions, 212 → 281 JSON bytes excluding LF. All original first-page text, scope, `limited`, and `next_skip=11` remain. The next response is byte-identical within each mode (267 bytes ordinary, 242 compact, excluding LF).

The physical instruction at `+e404` is a direct JAE back to `+e3cb`. `asm @1 1` immediately after the outline opens the MOVZX at that exact head. In its own ordinary session, `explain dc20` followed immediately by `explain @1` reaches the same head with fragment scope and `next_skip=12`. The resulting 290-byte JSON line including LF is byte-identical to the explicit address fragment in both builds (SHA-256 `c6848ff08af377bca4ea111e42c88c9f47e59303254108d36074213a8f30e897`). This saves having to discover and then spell the loop address separately. If an `asm @1` is inserted first, it replaces the previous page: a following `explain @1` refers to the assembly row and can reopen the owning function. The existing latest-page rule did not change.

An independent original control, GNU sort at `+9010`, already offered `+94a0` for the physical edge from `+94ea`. It is not a new gain.

## What changed and what stayed outside

Keep the existing wide switch outline first. Only if that yields no rows may the existing direct-loop selector run. It still rejects inferred or fragmented ranges, unknown jumps, overlaps, partial coverage, interrupts, and noncontiguous paths. With a switch elsewhere, it also rejects known-prefix or possible tables and any table in the first two display pages. It does not change target discovery, indirect tables, decoding, or callbacks. Explicit line counts and skips still read the original body without this outline. A physical CFG edge is not evidence that the branch is taken for every input.

## Tests and rollback

A registered `native_outline` fixture puts a late direct loop after an arithmetic prefix and before a compact five-case table. The original CLI shows the table but no cycle outline. The negative twin moves the compact table into the initial window and keeps the original first page. The test checks both ordinary and compact sessions: continuation versus explicit body skip; the assembly at the physical head; and equivalence to the same fragment addressed explicitly.

The revised CLI SHA-256 is `c76ae8622d89ab41f448b9e0063c7058a355b29e703413f759fb6e9dae9f73b0`. `native_outline`, `native_switch_forms`, `native_switch_matrix` and `native_switch_closure` passed 4/4; JUnit SHA-256 `349fa3466e3dd2c1272db280651f811e3482ebfd52c96a6241d37844e39f82f1`. These are static targeted checks and one real fixture, not latency, token-count, or corpus-coverage measurements. Revert the two outline-selection changes and their paired fixture to roll back, independently of the GCC compatibility shim.
