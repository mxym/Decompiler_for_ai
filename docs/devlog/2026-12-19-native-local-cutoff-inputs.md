# Physical low-dword inputs before a local call-analysis cutoff

The established SysV call-input proof can retain a 32-bit entry read without resolving the whole callee. Extend that evidence narrowly to an already-walked straight-line entry prefix if the local instruction pool reaches zero while shared fuel remains. No extra decoding, worklist restart, cache entries, or budget increases. The original caller-side reaching-value and display checks still run independently at each call.

The extra witness is at most 16 instructions from entry, stops at control transfers, and is committed only after the ordinary instruction update succeeds. It accepts an exact visible 32-bit unconditional read of the original physical register with all four low bytes still identified; conditional reads and clearing idioms do not qualify. A conventional 64-bit save of an intact, nonvolatile register with one implicit stack write is allowed. A memory PUSH, unknown stack coordinate, other memory operand, branch before use, or unproven original lane does not certify the read. Final use still requires the existing normal-return, exact observed-width and uncertainty checks. This is neither a complete calling signature nor a proof that all later paths return.

On the 493130ff baseline and stripped Debian liblz4.so.1 (SHA-256 prefix 67bf8b84), the direct call +80ed → +73e0 now retains the two unchanged low dwords. Its peer +80b7 calls that same entry with different caller state (including R9D=1) and stays unchanged. Verify in both session modes with:

```sh
printf 'explain 80e0\nexplain 8070 24\nexplain 80e0\norigin 80ed,r8d\norigin 80ed,r9d\n' |
  dfa /lib/x86_64-linux-gnu/liblz4.so.1 --session --json --gpu=off
```

The first, repeated and reverse-order checks preserve page boundaries, the other caller and the original Origin replies. The first reply adds 33 bytes and removes the need for two follow-up Origin queries when the question is where these two input slices come from. No latency claim or coverage extrapolation.

The portable stripped-ELF regression runs in `native_call_inputs`. It fails on the original positive and passes with the change, alongside 16/64-bit, overwritten, branch-bypassed and memory-PUSH controls. Reverse-order same-target queries check site independence and stable memo behavior. The analyzed ELF is never executed. Revert the production and regression changes together to restore the previous output.
