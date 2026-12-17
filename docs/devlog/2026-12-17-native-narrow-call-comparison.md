# Preserve the return register after an ordinary narrow call comparison

## Reproduction

Use an x86-64 SysV SQLite shared library with SHA-256 `317d80bf5d592f98a71e14d2330591d6a339f631f37c5977835af748a1f26715`. Run the following commands through a single ordinary CPU session, once with each build. The library is analyzed, not loaded or executed.

```sh
printf '%s\n' 'explain 104fc0' 'asm 104fc8 3' 'explain 104fc0 1 3' 'explain 104fc0' 'explain 50a10 256' 'asm 50b36 3' |
  dfa "$SQLITE_ELF" --session --json --gpu=off
```

Compare the #25 baseline that includes the while-only result binding (CLI `1c55c790f9800d9d58003f2afa82c78dcbeedc48a6c780dbfb739297bb9eaba1`) with the isolated narrow-comparison candidate (CLI `56a5b7602cbbf82aca0971c7fbc4bc36f436e3e3076b3838609ed8214365bebe`), not with stock main.

## What changed

In `sqlite3_value_numeric_type` at `+104fc0`, the call at `+104fc8` is followed by `CMP EAX,3` at `+104fcd` and `JE +104fd8` at `+104fd0`. On the unequal arm, the routine pops RBX and returns at `+104fd3` without replacing physical RAX. On the equal arm, it still calls `+1048c0` and then tail-jumps to the nominal type routine. The old first answer folded the first call into `if (call(...).eax != 3)` and left the early return's machine result implicit. The candidate keeps the call as a standalone row and retains the original `if (eax != 3)`. This represents a single evaluation and leaves the actual call result in its register without widening the narrow comparison.

The complete default JSON remained 315 bytes. The standalone call can now be anchored at `+104fc8` in the one-row slice; the three raw instruction rows are byte-identical before and after, and the repeated default answer matches its own build. Both normal paths, the second call and its arguments, and the tail jump remain. This is not a new type, argument recovery, proof of high bits, or resolution of the nominal PLT binding.

## Controls

A separate real SQLite routine at `+50a10` retains the old folded `CMP EAX,4` comparison verbatim; the two post-comparison paths meet another call before any qualifying return. Registered fixtures cover a proven live return, a full overwrite, partial AH overwrite, AL-width comparison, and unsigned JBE. The matched Zopfli 1.0.3 implementation of `ZopfliCalculateBitLengths` is a useful design control, not a candidate-covered case: its stripped machine code has a bare RET after testing the called routine's EAX, but the wrapper is declared void. A physical register reaching RET does not establish a source-level return value, and the candidate does not extend to TEST.

`native_callsite`, `native_rejoin`, `native_returns` and `native_scalar_ssa` passed (4/4, no skips). JUnit SHA-256 `7d51a1cd22c4653d8f05b7d37873eee7e95d4d617054154f47302a98c99fc6ec`. No full-suite, performance, or population-coverage claim.

## Expanded regression gate

The exact draft-based composition passed all 52 selected CPU tests, with zero failures or skips (standalone and two GPU-only checks excluded; not hosted CI). CLI SHA-256 `56a5b7602cbbf82aca0971c7fbc4bc36f436e3e3076b3838609ed8214365bebe`, JUnit SHA-256 `4998903c804f3278df056cbba813a36f593e094c358dbd373d0b92b553a49a69`.
