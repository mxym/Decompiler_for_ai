# Show the x86-64 counter condition in explicit Branch queries

`branch` previously returned the decoded JRCXZ/JECXZ without the condition. These instructions use the current RCX or ECX, selected by the address size. They do not consume condition flags. The response now states the exact test without adding flag-producer rows, tracing the counter back to entry, or choosing a path.

This changes only the explicit Branch row. Target text, RVA, scope, and fall-through behavior stay as before. Ordinary Explain, raw instruction disassembly and CFG discovery are unchanged. LOOP/LOOPE/LOOPNE and unsupported counter widths are outside scope. This note does not cover the independent formatter correction for a high absolute VA.

## Real checks

Static CPU analyzer only; no library code was executed. Baseline CLI SHA-256 `6597e6335970a97e30477b070c73cb4440e62d88404149759894865496c4a991`, candidate `4c6a20d7465b73dba792295294556aab62cc621e3dec88b1aa7896a7b79c08e8`.

```sh
printf 'branch 532e5\nbranch 54df5\n' |
  "$dfa" /lib/x86_64-linux-gnu/libc.so.6 --session --gpu=off
printf 'branch 2f18e\nbranch 2f1a9\nbranch 2f58e\nbranch 2f5a9\n' |
  "$dfa" /lib/x86_64-linux-gnu/libgmp.so.10 --session --gpu=off
```

- glibc `libc.so.6` SHA-256 `c66a84daaeb6dc9e981282f22685037ba36914860f749c45dff6ab4273f4ffde`. At +532e5 and +54df5 the normal arithmetic loops returned only a raw JRCXZ row in A. B appends `(taken when rcx == 0)` and leaves their exact branch destinations (+53290 and +54da0), single-row location and scope unchanged. The nearby ADC/SBB carry chain does not decide these transfers.
- Independent GMP `libgmp.so.10` SHA-256 `d15e1585c6c267296459570c8ac217ca9123044bcd4e896d2f686b32333445d2`. At +2f18e/+2f1a9 and +2f58e/+2f5a9 the four responses each changed from 88 to 111 bytes including LF, only the new suffix. For example, `__gmpn_add_nc` has `shr rcx, 2` and a later BT to set CF before JRCXZ; the result names the counter at the branch, not the entry value or CF.

## Controls

The registered regression encloses the same short arithmetic branch in ELF and PE and checks ordinary/compact queries before and after an assembly query. The fixture sets RCX to `0x100000000` (nonzero) while ECX is zero. JRCXZ must show RCX, and address-prefixed JECXZ must show ECX; neither can use the previous TEST as a flag source. A separate JZ still shows both the old ZF condition and original TEST row. Raw decoding is intact.

Focused tests 4/4, JUnit SHA-256 `2f1ba21d9562c1cd69d2440c2687afd831663a1e4cd9d40116995c76cbfb54cf`. This adds a physical predicate to one request, not a recovered operand value, ABI signature or speedup.

The same isolated candidate passed all 52 selected Linux CPU tests (zero skips), JUnit SHA-256 `640cd78a3deb11fd7509a0e1a47b68eaaef1b340073869124b328961a4499cf4`. The selection excludes standalone packaging and two GPU tests. This is a GCC 14 compatibility build, not hosted CI or Windows runtime validation.
