# Carry bit-scan zero tests into flag-source queries

A bit-scan's destination is undefined on a zero operand, but ZF is defined. The flag tracer previously stopped at BSF and BSR without reporting the ZF writer. In short ordinary libc functions, this hid the control for a conditional assignment even though the true and false value definitions were visible.

In the existing bounded backward walk, recognize exactly the modified, defined ZF bit of decoded BSF or BSR. Keep the original producer address and full instruction, making both the source and operand size visible. The source is the one read at the scan, not its destination at the downstream consumer. The added text identifies the ZF rule; it does not give a value to the scan destination on zero input. A consumer that also requires an undefined bit remains unresolved. A newer flag writer still takes precedence. There is no new walk or constant/data recovery.

## Reproduce

Use the same already-built CLI and x86-64 glibc ELF for each static A/B command; do not execute the ELF. The Debian libc.so.6 used here had SHA256 c66a84daaeb6dc9e981282f22685037ba36914860f749c45dff6ab4273f4ffde.

```sh
"$DFA" "$LIBC" --origin=a645e,eax --json --gpu=off
"$DFA" "$LIBC" --origin=a6472,eax --json --gpu=off
"$DFA" "$LIBC" --explain=a6450 --json --gpu=off
"$DFA" "$LIBC" --explain=a6460 --json --gpu=off
ctest --test-dir build --output-on-failure -R '^evidence_views$'
```

The independent byte oracle is BSF EAX,EDI (0F BC C7 at +a6450) and BSF RDI,RDI (48 0F BC FF at +a6460), followed by MOV of the sentinel -1 (a non-flag writer), CMOVZ, and a 32-bit increment. Thus input zero selects the sentinel and yields zero; otherwise the result is the lowest set bit's one-based index. This is a normal numeric path on valid machine instructions, not a statement about every GPR output or every flag.

## Results

| Query | Before | After |
|---|---:|---:|
| `origin a645e,eax` (32-bit source EDI) | 258 bytes / 4 lines | 342 bytes / 5 lines |
| `origin a6472,eax` (64-bit source RDI) | 278 bytes / 4 lines | 362 bytes / 5 lines |
| `explain a6450` | 138 bytes | 138 bytes, identical |
| `explain a6460` | 157 bytes | 157 bytes, identical |

Byte counts are JSON including the terminal LF. In each origin answer the only added line is the physical BSF at +a6450 or +a6460 with its ZF source rule. All four answers remain complete and origin scope is unchanged. The original already listed both value alternatives correctly. This is added dependency evidence on an explicit origin query, not a change to automatic argument recovery, default output, or timing.

The ordinary read/assignment behavior is unchanged. The registered tests exercise 32-bit BSF, 64-bit same-register BSR, a newer TEST writer, and undefined CF in CMOVBE/JBE, with JZ as the complete branch control. The original static fixture receipts show the missing ZF source; the candidate passed `evidence_views`, `native_predicates`, and `native_origin_joins` (3/3 selected, none skipped). The two compared files were built on the same GNU14-compatible base; this is not an unmodified-main build or a full-suite result.
