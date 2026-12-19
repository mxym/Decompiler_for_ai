# Direct-call navigation with a cycle outline

Baseline: `6e636e4b00a4de966bac34dcc3ac09344ebbcdaa`.
Ordinary and compact native sessions, x86-64 Linux, CPU decoding.

## Problem and fix

When an implicit first page produced a CFG cycle outline, its presence
disabled the existing verified physical direct-call page selection. For
a later call selected from Calls, Explain could show the same home page
instead of the page holding that call. This is navigation, not a new
call target or recovered parameter.

Use the existing physical E8 proof on cycle-preview functions. The
outline reduces the entry preview only; a selected continuation uses
the normal page width and cursor. Keep the outline if no continuation is
selected. Linked/imported and unproven matches do not enter the newly
enabled path; in particular, an ELF PLT thunk is not a local callee for
this change. Do not select a row based on the callee's name or address
alone. Ordinary, unselected Explain requests are unchanged.

## Before / after

In both session modes the old selection returned page one in these
cases. The new selected page and its subsequent `next` are identical
to the respective ordinary continuations (including their output and
cursor). No sample was executed.

| Normal Linux library | Caller RVA | Selection / physical site | Selected skip → next |
|---|---:|---|---:|
| libzstd.so.1.5.7 | b21b0 | @10 / b2469 | 179 → 191 |
| liblzma.so.5.8.1 | 8200 | @6 / 85a3 | 215 → 227 |
| liblzma.so.5.8.1 | 8850 | @6 / 8be6 | 263 → 275 |
| liblzma.so.5.8.1 | 8850 | @7 / 8c55 | 311 → 323 |

The last two physical calls share target `78e0` but select different
pages. Independent checks preserved cold/warm answers, each raw
`asm @N 1` location, Calls listings, unselected pages, both
`libpng16` `png_calloc@plt` cases (caller `14860`, @1 and @11)
and the already working non-outline liblzma call `604b`.

To reproduce the first real case on matching library versions:

```sh
printf '%s\n' 'calls direct:rva:b21b0' 'explain @10' 'next' | \
  build/dfa /lib/x86_64-linux-gnu/libzstd.so.1 --session --gpu=off
printf '%s\n' 'explain b21b0 12 179' 'next' | \
  build/dfa /lib/x86_64-linux-gnu/libzstd.so.1 --session --gpu=off
```

Repeat with `--session-compact` (resolve repeated scope references
before comparing output objects). Library SHA-256 prefixes: libzstd
`2b6086dc619ad12d`, liblzma `7ca392e92ebb94b6`, libpng16
`7dd8e62c`.

The portable regression constructs its own ELF and tests both modes:
a cycle preview, a later projected direct CALL, the early CALL to the
same callee, exact continuation and the exact raw anchor.
Run `python3 tests/test_native_query.py build/dfa` and
`ctest --test-dir build --output-on-failure`. Windows was not tested;
no claim is made about runtime, memory, aggregate token reduction, or
coverage on unresolved switches, partial bodies, or PLT calls.
