# Recover an RBP-local store without changing the frame origin

After dynamic stack alignment, a frame pointer may have no known offset from entry RSP. An explicit GPR `origin` query can still recover an exact same-frame store when the requested load and store are the same complete 32- or 64-bit location and no intervening instructions can change its base or bytes. Keep the old load and frame-provenance rows. Add only the original store and, when independently found in a short predecessor suffix, the full-width MOV defining the stored register at that point. This does not infer the entry-relative frame, a call signature, or a source-language type.

The [local RSP change](2026-12-17-origin-local-rsp-store.md) is tested separately and remains the comparison baseline here.

## Real FLAC replay

`libFLAC.so.14` SHA-256 `b39619be623caffbf2b04e7a2c9cc51b4ef20af8ae0434fb2693b50ebff9090f`, function RVA `0x16610`. RSP is dynamically aligned at `0x16619`; RBP is then copied from RSP at `0x1662a`. The original 32-bit source loads into R15D at `0x16699` and is stored at `0x166b4` to `[rbp-0x44]`. R15 is overwritten by LEA at `0x166b8` before the later reload at `0x166d4`. Following the register's present value instead of its value at the store would be wrong.

```sh
printf 'origin 166d8,r14d\nexplain 16610\nasm 16699 1\nasm 166b4 1\norigin 166d8,r14d\n' |
  build/dfa /path/to/libFLAC.so.14 --session --json --gpu=off
```

The exact old three Origin rows (reload, RBP assignment, and prior push) remain unchanged. The two appended rows are `stack store: mov [rbp-0x44], r15d` at `0x166b4` and `store source: mov r15d, [rax+rdi*4]` at `0x16699`. Scope still says the entry offset is unresolved. Each binary's repeat matched its own first answer. The Origin JSON record, including its newline, went from 179 to 336 bytes. The ordinary first page and both raw assembly queries were byte-identical. No source-language signature or speed claim.

In session paging, an explicit limit of three keeps the original three frame rows, and `next` returns both new witnesses. An explicit skip of three and limit of one shows the store first and then the source on `next`. A limit of five returns all five rows at once without truncation.

The existing AOM RSP query remains byte-identical on both binaries, as does the independent libvpx Origin control. Five separately prepared ELF controls also stayed byte-identical: further RSP alignment, RBP reassignment, a narrower intervening store, a narrower load, and an entry-relative frame already resolved by the old implementation. Registered controls also cover alias writes and competing incoming definitions. Neither real libraries nor ELF fixtures were executed.

## Validation

The isolated CPU-only Release build passed all 52 tests in its registered test set, zero skipped. Re-run with `ctest --test-dir build --no-tests=error --output-on-failure` on the same CPU-only configuration; GPU coverage is not claimed.

A (already verified RSP candidate) SHA-256: `f5d618201962b7c995e1c82d96a22df66a7e69c61c2adceacc67fe7e2744d4d9`.
B SHA-256: `b956469048805f2252d96b6f5f4ff45259cde191ccf6bbb236afcda7db82d60d`.
JUnit receipt: `1f7460352c7d13a9a76cc39e790fa4bb972661a42c9524f5a4abca38091c7493`.
Independent controls receipt (identical A/B): `3d151efff7ef51d9b2d5fcd618ad76d976651be4547525dba22aa63f140786af`.

## Exact combined draft regression

The existing draft #24, the separate RSP/AOM commit and this RBP follow-on passed all 52 selected CPU tests (standalone and two GPU checks excluded; not hosted CI). CLI SHA-256 `a096fd9be1f0c7f920a8768708a44a2b2a87ebd404c7ffe83c291d21c61f2dd8`; JUnit SHA-256 `d51d0a88e4cf207823fb43cb3b7e689f34089a8f25e2260514a1e599ecc677ff`. The isolated real FLAC, AOM and libvpx replies, five additional negative fixtures and six earlier Opus, ICU and GLib Origin replies matched byte-for-byte.
