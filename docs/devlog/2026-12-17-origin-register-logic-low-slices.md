# Low-byte origins through register Boolean operations

Base: `a1207927c76d3f1615370b4176784d6bcc5d1ba4`, tested with the same GNU 14 build-compatibility adjustment on both sides. This fixes explicit `origin`, not ordinary Explain, and does not infer a return type or a full register value.

## What changed

For the demanded low byte (or low word) of a legacy, same-width register AND/OR/XOR, the relevant inputs are the corresponding low slices of the two old registers. The old query expanded both full registers, so two perfectly adequate byte definitions appeared as unresolved partial writes. The new path asks for the matching register slices on the same bounded history; it does not apply to ADD, AH, memory operands, or a full-width demand.

## Real check

Use the same unmodified ICU 76 x86-64 shared object for both binaries. Its SHA-256 is `a8e433e81075732faf255b17d4a25ce28632e41fef1a75e727ee7f4ed73ab151`.

```sh
printf 'origin e2f06,al\norigin e2768,al\norigin e2f06,eax\norigin e2f06,ah\n' |
  dfa /usr/lib/x86_64-linux-gnu/libicuuc.so.76 --session --json --gpu=off
```

- At `+e2f06`, the old AL answer retained `OR EAX,EDX` and both SETcc instructions, but left the low inputs unresolved. Separate queries for AL and DL at the OR could recover the two conditions. The candidate's single answer retains the OR at `+e2f04`, with the left SETcc tied to the CMP at `+e2ef4` and the right to the CMP at `+e2efd`; both operand chains reach the original EDI via `+e2e65`. The candidate answer is 530 bytes and not paginated.
- The same image supplies a second instruction shape, not a second project: the candidate's 404-byte AL answer at `+e2768` retains AND at `+e2766` and binds the two SETcc instructions to CMP at `+e2757` and `+e275d`.
- The EAX and AH controls at `+e2f06` each remain 263 bytes and byte-identical to baseline. No claim is made for either one's unresolved bits. The library was read as data, never executed.

## Regression

```sh
ctest --test-dir build --output-on-failure \
  -R '^(native_query|evidence_views|native_predicates|native_origin_joins|native_origin_slots)$'
```

Five registered suites passed on candidate, with zero failures or skips. The deterministic regression covers AND/OR/XOR, a non-bitwise ADD control, wide and high-byte queries, stable repeated queries, and the original machine row. Candidate CLI SHA-256: `c782753b743dce79ffd7b7dbb570442b11c6e4203401f9c3ff9944a6b3e65c60`; directed JUnit SHA-256: `2cc613ece7bfe74bce21bb8f55733e6132a2f3428fc673c577a0013e03c43b80`. No full-suite or timing claim.
