# ELF conditional branches to a proved cold exit

A local ELF wrapper can branch to a separate cold fragment that consists entirely of a terminal imported call. Recognize that branch using the existing exact cold-frame and trusted-exit verifier, and continue to check local fall-through independently. One distinct cold entry is admitted across the existing bounded chain. Its result remains Imported, not a wholly local Closed proof, so it does not authorize pruning an in-body join. This trusts the same versioned process-exit binding model as before; it does not resolve a runtime binding.

## Real GLib check

x86-64 GLib 2.84 `libglib-2.0.so.0` SHA-256 `980ab64e995225de1543779e3bafafac9d705904d42ca3b5eb76e7a336cc5e1d`.

```sh
printf 'explain 2f890\nnext\nexplain 2f890 70\ncalls 2f890\nasm 2f99d 1\n' |
  dfa /usr/lib/x86_64-linux-gnu/libglib-2.0.so.0 --session --json --gpu=off
```

In `g_bytes_unref_to_data`, the terminal call at `+2f99d` previously produced a fall-through to `+2f9a2`, the actual end of its exact frame. The callee's direct conditional edge at `+8c8de` enters a separate plain FDE `+200bb..+200c0` consisting of one call to the existing trusted abort slot. Even treating in-frame ordinary calls as potentially returning, its local continuation closes the loop at `+8c912` without replaying the prologue.

The Calls view retains the same six rows and anchors: `+2f8d4,+2f8f4,+2f914,+2f927,+2f94d,+2f99d`. Its only row-text change is the terminal marker at `+2f99d`; the incomplete fall-through qualification is gone. The raw assembly reply for `+2f99d` is identical (155 bytes excluding LF). Explain now keeps the assertion on the relevant conditional arm, without suggesting it continues; both ordinary returns at `+2f900` and `+2f933`, plus the invalid-input warning paths, remain represented. The rendered block order changes. First and full JSON replies grow from 371→512 and 1041→1110 bytes respectively (including LF); this is not a size or timing improvement.

Independent control: SoXR `soxr_set_io_ratio +4e80`, ELF SHA-256 `9a4eaf0a939b7e96377bab1464b36a88cae334be5a9377c76204b240e965fbfa`. The body from `+4eb6` and raw listing at `+50aa` are byte-identical. In particular, `+50af` remains reachable from the three genuine local predecessors `+5017,+5020,+505f`, independently of the stack-check call at `+50aa`. Both libraries were read as data, never executed.

## Independent GNU Fortran runtime check

System `libgfortran.so.5` SHA-256 `d1c716d10039872bb5481b921d2142577c7873cad4d8d9f09028231aa7e42127`. The local caller's FDE is `+23d30..+23d77`. Its last E8 at `+23d72` reaches `+23ce0`; the two real JNEs at `+23cf6` and `+23d03`, and the final local-frame JMP at `+23d28`, all reach the same exact cold FDE `+1f19d..+1f1a2`. The cold fragment is one E8 to the existing trusted versioned abort slot (`abort@GLIBC_2.2.5`, relocation at `+3021a8`). This exercises one proof reused for two conditional edges, not separate cold entries.

```sh
printf 'explain 23d30\nexplain 23d30 70\ncalls 23d30\nasm 23d72 1\nasm 23d4d 1\n' |
  dfa /usr/lib/x86_64-linux-gnu/libgfortran.so.5 --session --json --gpu=off
```

The four Calls anchors (`+23d37,+23d5a,+23d6b,+23d72`) are unchanged; only the final call gains the terminal marker and the obsolete fall-through diagnostic disappears. The first page now shows the terminal branch and remains paginated: 345→371 bytes including LF. The full reply changes from 482→371 bytes including LF. The ordinary RET at `+23d4d` remains in the complete listing; the raw RET and raw final CALL are byte-identical. These are output and control-flow observations, not a speed measurement.

## Verification

Same GNU14-compatible a120 build setup on both sides. Candidate CLI SHA-256 `95cb0d37b081f67e9e3a188ae27946f086ce1d4a7c059f5c700a773909b5ff9b`.

```sh
ctest --test-dir build --output-on-failure \
  -R '^(native_query|native_elf_exits|native_elf_split|native_returns)$'
```

Four directed suites passed, zero failures or skips. Negative fixtures cover a returning local continuation, ordinary or extended cold fragments, interior targets, misaligned stack and in-body imported joins. JUnit SHA-256 `0fd366acaad557d295509abbab55a7a6aeb1a2ee37db8d827fe1315cad0e643a`.
