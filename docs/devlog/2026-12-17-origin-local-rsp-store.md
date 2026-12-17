# Resolve a stack store in an unchanged local RSP coordinate

An explicit GPR `origin` query could show a reload but lose its preceding stack store after an alignment instruction made the entry-relative stack offset unknown. Recover only a full-width MOV in a short, contiguous predecessor suffix with the same unchanged RSP. This does not rebase the frame, infer a signature, or change ordinary `explain`.

## Real binary

Debian libaom 3.12.1, `libaom.so.3`, SHA-256 `85a81615a4994aa59be5795aecd60b4146926ef2c0e88812d2f38aa8e91f894f`. The function extent starts at RVA `0x19faf0`. After aligning RSP to 32 bytes and allocating the frame, RVA `0x19fb1d` stores RCX to `[rsp+0x40]`. The two intervening instructions only read memory or write an XMM register, and RVA `0x19fb2c` reloads exactly the same eight bytes into RBX.

Compare CPU-only session output, without executing the library:

```sh
printf 'origin 19fb31,rbx\nexplain 19faf0\nasm 19fb1d 4\norigin 19fb31,rbx\n' |
  build/dfa /path/to/libaom.so.3 --session --json --gpu=off
```

Before, the origin answer showed only the reload and an unresolved stack frame. After, it preserves the reload and adds `stack store: mov [rsp+0x40], rcx ; entry rcx (SysV integer arg4)` at the actual store address. The scope still explicitly leaves the entry-relative RSP offset unresolved. The origin JSON record grew from 130 to 237 bytes including the newline. The ordinary first page (343 bytes) and raw assembly reply (271 bytes) were byte-identical before and after. Each candidate repeat returned the same improved origin record as its first query. No query latency, token, or recovered call-signature claim.

The second-realignment holdout deliberately presents two identical textual `[rsp+8]` operands with different actual addresses: 32-byte alignment, a 40-byte decrement, then 64-byte realignment. The old write remains excluded and the negative output is unchanged. With a new full-width RSI store after the second alignment, only that new store is recovered, not the old RDI writer.

## Tests

```sh
ctest --test-dir build -R '^(evidence_views|native_origin_joins|native_origin_slots)$' \
  --no-tests=error --output-on-failure
```

All three registered tests passed, zero skipped, on the isolated GCC 14 compatibility build. These are directed tests, not full CI. The new ELF fixture covers exact m32/m64 copies, aliasing writes, partial overwrite, changed RSP, disagreeing incoming branches, and a 64-bit query of a 32-bit load. The fixture is only decoded.

Baseline CLI SHA-256: `dc29dd9a2d7b07f9c2911117aa26067b9eb75df103474efbfa5964638c52a823`. Candidate CLI: `f5d618201962b7c995e1c82d96a22df66a7e69c61c2adceacc67fe7e2744d4d9`. Directed test receipt: `5283cd7021547cef689ce72ba70915a41d7ca2611ac4789f061a8317686b32b4`.

## Expanded regression gate

The exact draft-based composition passed all 52 selected CPU tests, with zero failures or skips (standalone and two GPU-only checks excluded; not hosted CI). CLI SHA-256 `de1087457b50bb830c6c7a95a2ae2de7d2ebd7c70fdee30c80521846c78fe0da`, JUnit SHA-256 `bc1d98c0636e88285dc2ef9becb3325ec6e935635d5a13ed6ecc8a0c6f7c3530`.
