# ELF: Recoverable errors for ambiguous exported function names

- Baseline: `fcf4b90ef2099de1c0a06e9797e7b695c1fe806e`
- Candidate tree: `b28581b9cc62ca3ca8f031c638a9fb23dccb04c3`
- Status: real-program reproduction and independent diagnostic checks; not merged

## Problem and reproduction

Two versioned ELF exports can share a spelling while pointing to different functions. On the tested glibc binary, `function-asm sym:realpath 1` returned the same generic error as a nonexistent address. It did not jump to the wrong function, but a user starting from the name had to look up both entry addresses outside DFA.

Start a DFA session on the matching libc.so.6 and compare the name lookup and explicit addresses with `readelf --dyn-syms --wide` and `objdump -d`. On the tested build:

```text
function-asm sym:realpath 1
function-asm rva:41180 1
function-asm rva:15fc00 1
```

These addresses are specific to that build. On another libc, use its exported symbol RVAs rather than copying the numeric examples.

## Change and measured result

The candidate only changes the error for an explicit `function-asm sym:<name>` on ELF when multiple verified executable function starts are available. It lists up to three pasteable `rva:` values in the existing error field, without picking a version or building another index. It distinguishes “more verified starts” from unverified records and does not claim a complete list of ELF versions.

The initial candidate changed 6 of 52 paired replies, all intended errors. Independent tests on `fmemopen` and `pthread_cond_wait` and control queries changed 12 of 60 replies as intended. Explicit addresses reached the independently verified instructions, and failed requests did not consume the previous page or anchor. A four-entry control verified the list limit; a control with two verified and two unverified entries confirmed that only verified starts are shown. The final wording refinement was rechecked with the same controls.

## Limits and follow-up

Linux x86-64 diagnostic build with the same temporary compatibility shim in both arms, not a clean latest-main or Windows result. The `evidence_views` entry passed on the initial candidate; the wording revision received a focused replay, not a new full suite. No speedup is claimed. Before a code PR, verify current main and keep this independent from the compact decimal-address fix.
