# List the physical direct calls within one function

Baseline: `a1207927c76d3f1615370b4176784d6bcc5d1ba4`. Both A and B were built with the same GCC 14 compatibility change (#12), which is not in this patch. Independent candidate product tree before adding this log: `b68e7936c3140f261c2e4bb81e5a187f97019d3e`. Candidate executable SHA-256: `45cee67c3888168dee103c4ce0842f8f2340376cca748882deadfced8b6d568d`.

## User task and real comparisons

The two direct calls in Debian's GSL covariance entry (`libgsl.so.28`, caller RVA `+20cd30`) have the same target but different incoming operands. Plain `calls 20cd30` returns a single grouped row with `x2` and anchors only the first site. The new explicit selection yields both actual E8 sites (`+20cd54`, `+20cd67`) at once, each with physical file destination `+670a0`. Immediately selecting either row with `asm @N 1` opens the corresponding original E8. The E9 at `+20cd92` is excluded. No callee binding or actual argument value is inferred.

| GSL response | Existing, grouped | Explicit physical list |
| --- | ---: | ---: |
| Ordinary JSON including LF | 129 B | 161 B |
| Compact JSON including LF | 113 B | 129 B |

These bytes describe two result shapes, not the same completed work or tokenizer output. The larger explicit list adds the second usable address. The same default query and first assembly page are byte-identical on A/B, before and after the explicit list. The old default 12-instruction assembly page ends before both calls; a longer raw listing can already locate them. Explicit limit-one and `next` return the two exact rows consecutively, and standalone reports the same physical sites.

In a separate held-out `libgfortran.so.5` binary, the ordinary grouping for the sine implementation at `+2b1a40` produced four rows on A and B. The compact explicit query returns all nine statically checked E8s in one 367 B reply; it excludes the E9 tail. Six E8s go to the same FMA linkage thunk. The immediate `asm @3 1` opens `+2b1ca4`, the second physical FMA site. Its reply is 142 B. Real ELF SHA-256: GSL `87a9a67154abe9d63a6cd2c1acaf9312d93c6e70c30cd16edc37c111fc209bf0`; GNU Fortran `d1c716d10039872bb5481b921d2142577c7873cad4d8d9f09028231aa7e42127`.

```sh
gsl=/usr/lib/x86_64-linux-gnu/libgsl.so.28
fortran=/usr/lib/x86_64-linux-gnu/libgfortran.so.5
printf '%s\n' 'calls 20cd30' 'function-asm 20cd30 12' |
  build/dfa "$gsl" --session --gpu=off
printf '%s\n' 'calls direct:20cd30' 'asm @1 1' 'calls direct:20cd30' 'asm @2 1' 'calls direct:20cd30 1' 'next' |
  build/dfa "$gsl" --session --gpu=off
build/dfa "$gsl" --calls=direct:20cd30 --json --gpu=off
printf '%s\n' 'calls direct:2b1a40' 'asm @3 1' | build/dfa "$fortran" --session-compact --gpu=off
ctest --test-dir build -R '^(native_query|native_elf_split|native_callsite|native_transfer_paths|native_export_loop)$' --output-on-failure
```

No analyzed binary was executed. No latency, memory, or token claim is made. Five targeted CPU tests passed independently. The registered fixture exercises two E8s to one target, indirect call and unresolved tail exclusion, partial coverage, cold/current query output, ordinary and compact modes, address references, decimal ambiguity, invalid nested selectors, standalone, and continuation.

## Scope and rollback

Reuse the existing caller function view and filter before grouping and pagination. The physical listing includes only already decoded relative CALLs with in-image destinations, possibly linkage thunks. It does not expand per-site callbacks, infer an ABI signature, resolve a thunk's runtime target, or improve coverage. Original grouping, split-piece order and partial coverage are preserved. This is the outgoing counterpart to `xref call:ADDRESS`, which selects incoming references. The two code changes can be reverted independently. Neither changes the stored index format.
