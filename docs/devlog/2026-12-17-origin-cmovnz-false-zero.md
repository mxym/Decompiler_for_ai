# Prove the zero false result of a register CMOVNZ

In an explicit full-register Origin query, a register CMOVNZ leaves
its false input only when ZF is one. When the already resolved flag
producer is a register OR that also writes that same full register
(or a dword that zero-extends to it), and no intervening instruction
changes that value, the false result is exactly zero. The condition
itself may still be unresolved.

The optional proof uses the decoded producer and intervening operations
in the existing flags walk. It does not parse output or make an additional
walk. It leaves the old false source lookup in place, preserving the OR
and its operand rows, the true input, the original flags anchor, and the
uncertainty scope. It appends the conclusion only when the corresponding
old OR row is already visible. A partial OR, changed flags or root version,
different root or condition, uncontrolled control transfer, and memory
source or intervening memory access do not get this witness.

## Real output and tests

For the installed libc.so.6 with SHA-256
`c66a84daaeb6dc9e981282f22685037ba36914860f749c45dff6ab4273f4ffde`:

```sh
printf '%s\n' 'origin 162759,rax' 'origin 16b179,rax' |
  dfa /path/to/libc.so.6 --session --json --gpu=off
```

These are physical queries of two distinct optimized comparison bodies,
not claims about an IFUNC resolver or runtime selection. For the ORs at
+0x162753 and +0x16b173, the matching old false rows gain only
` ; false result: rax = 0 (ZF = 1)`. Each reply is 509 → 542 JSON bytes
including LF; old lhs/rhs, pending uncertainty and EDX true input are
unchanged. Ordinary Explain and raw assembly are byte-identical, and the
warm repeat matches the cold result. The change adds no output rows; it
does not reduce tokens or demonstrate a latency change.

The exact integrated candidate passed **3/3** focused and **52/52** CPU
tests. Six independent fixture groups and three separately assembled
negative cases passed. None of the targets or fixtures was executed.
Candidate CLI SHA-256:
`9b2feae5abd99ea678cb4010698665ea8234818d2454c5373404b9e060d15e12`.
CPU JUnit SHA-256:
`2805490fe9c7bc7ba817bf0aca78ce5264eb9c1e2c57ff282384165be169f679`.

After a CPU-only build (including the registered unit-test targets),
reproduce the focused and broader Linux runs with:

```sh
ctest --test-dir build -R '^native_(origin_joins|evidence_views|origin_slots)$' --output-on-failure
ctest --test-dir build -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure
```

The recorded build used GCC 14 with the same local, uncommitted compiler
compatibility shim in both versions. The installed library was read as
data only. Windows and GPU were not measured.
