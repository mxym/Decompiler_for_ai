# Preserve the YMM stack writer for an explicit 64-bit Origin query

## User-visible change

An ordinary SysV x64 Origin query on a 64-bit stack reload can now retain the
original aligned VEX m256 store and identify precisely the 64-bit slice it
copied. This is the YMM register at **store time**, not its value at the use
or its source-language type. No register value, vector zero, function
signature, or calling-convention role is inferred.

The witness is optional and piggybacks on the existing bounded StackHistory
first-cover search. Exact, overlapping and unknown writes retain their old
barrier behavior; only a fully covering aligned unmasked VEX VMOVDQA store
with an explicit YMM read can provide the witness. The bytes must have the
same tracked RSP coordinate, with no intervening RSP offset change. The guard
uses the query's already-proved canonical owner and complete, non-overlapping
CFG: an explicit fragment, guessed export, partial graph or unknown transfer
does not authorize a witness. This does not add a graph lookup or another
path scan.

## Reproduction and tests

Use matched x86-64 CPU builds and Debian libaom.so.3 whose SHA-256 is
`85a81615a4994aa59be5795aecd60b4146926ef2c0e88812d2f38aa8e91f894f`:

```sh
printf '%s\n' 'origin 42997b,rdx' 'origin 42999a,rdx' 'origin 4299bd,rdx' |
  dfa /path/to/libaom.so.3 --session --json --gpu=off
```

The analyzed library is never executed. The FDE is [0x4298f0,0x429b52).
After its dynamic alignment and frame allocation, +42995e stores all 32
bytes from YMM4. The first 8 bytes are replaced by a scalar write before
the first tested m64 reload, so the proof cannot serve that overwritten
lane. The actual loads +429976, +429995 and +4299b8 each keep their original
instruction and add the same writer +42995e with **different** slices:

| Query | Slice at store | JSON bytes A → B, including LF |
| --- | --- | --- |
| +42997b, RDX | 64..127 | 130 → 187 |
| +42999a, RDX | 128..191 | 130 → 188 |
| +4299bd, RDX | 192..255 | 130 → 188 |

The ordinary Explain and raw assembly JSON are byte-identical (308 and
4265 bytes), and the warm repeat matches the cold answer. No latency or
token claim is made.

Seven local fixture controls check adjacent and overlapping writes,
historical register identity after the register is overwritten, unknown
aliases, an RSP write, re-alignment and a conditional writer. Two more
fixtures ensure an unowned zero-size export and a partial CFG do not add
the witness. In the exact #24 + v2 CPU build, **52/52 tests passed**.
Six independent LEAVE comparisons also stayed byte-identical to the prior
build. Candidate CLI SHA-256:
`40f7fd627b5b0508dd27a32f4c3ee2188114988b955b706ad9820b504ace5568`.
JUnit SHA-256:
`8271cff47bd22ba827ec493810388dfd2c7e2071d4f1e6dd795148dfe0cdee57`.

## Independent controls and screening

A separate assembled ELF used YMM7 at an independently chosen stack
offset. An adjacent byte write kept the valid [128..191] writer; a
one-byte overlap, a control-flow bypass of the store, and a VEX m128
write were all byte-identical to the prior revision.

Selected Linux CPU test command:
`ctest --test-dir BUILD -E 'standalone|gpu_decode_unit|analysis_gpu_on' --output-on-failure`.
Both Release builds used the same local GCC14 compatibility shim.
There is no Windows, GPU or hosted CI result here.

In a CPU-pinned interleaved A/A and A/B screen (32 fresh processes per
side, 24 repeat queries each, file caches not flushed), warm explicit
Origin at +42997b p50/p95 was 7.2/17.7 → 7.7/20.1 µs. Fresh start
p50/p95 was 2.40/3.57 → 2.53/3.77 ms under this workload. The ordinary
Explain control kept its bytes and median warm time within 0.2 µs.
The gain is the original storage source, not query speed; no token
count is claimed. Revert this change alone to recover earlier Origin
behaviour without reverting the LEAVE change.
