# Keep live RAX in a folded loop predicate

A folded loop condition still executes its original call once per evaluation. When an unchanged version of the full physical RAX can travel along a verified continuation to a normal near RET, retain that write in the condition. A later RAX write (including an implicit or partial write), a call, or an unknown effect stops that path. The check uses the existing bounded local graph and does not inspect callees. An unknown path alone is not a reason to add a binding. This does not infer a source-level return type, an executed edge, or an argument value.

## Real reproduction

A: PR #25 commit `12407aba` (CLI SHA-256 `24ba9c63c95398aad67a26dfc53d1d8d04f448807fabd69f69ef322ded63f83c`).
B: while-only candidate, CLI SHA-256 `1c55c790f9800d9d58003f2afa82c78dcbeedc48a6c780dbfb739297bb9eaba1`.
Analyzed bytes: system x86-64 `libc.so.6`, SHA-256 `c66a84daaeb6dc9e981282f22685037ba36914860f749c45dff6ab4273f4ffde`.

```sh
printf 'explain bf190\nnext\nasm bf1b6 3\nexplain bf190\nnext\n' |
  dfa /usr/lib/x86_64-linux-gnu/libc.so.6 --session --json --gpu=off
```

In `wcspbrk`, the original CALL at `+bf1b6` is followed by TEST at `+bf1bb` and JE at `+bf1be`. On that zero edge, the loop can encounter its terminator and return at `+bf1c9` without rewriting RAX. The other exit replaces RAX with RBX at `+bf1c0`; the separate empty-entry path zeros EAX at `+bf1ca`. The B first page changes only `while (!call(...).rax)` to `while (!(rax=call(...).rax))` (253 to 259 bytes including LF). Continuation (120 bytes), raw CALL/TEST/JE, scope, cursor and repeated queries are unchanged. No dynamic target resolution or library execution was used.

Controls were compared byte-for-byte on the same ordinary first and next pages: libc `wcscspn +be500` overwrites RAX before the ordinary return and does not get the binding; GLib `g_strv_equal +84be0` keeps its short-circuit EAX comparison; `g_strv_contains +84b40` keeps the separate call and branch. GLib ELF SHA-256 `980ab64e995225de1543779e3bafafac9d705904d42ca3b5eb76e7a336cc5e1d`.

## Verification

The tracked `native_callsite` fixtures cover retained RAX, an explicit overwrite, a narrow EAX test, an unknown reentered call with overwritten exits, and raw/original page anchors. The selected CPU run passed 52/52 with zero failures or skips; three other registered tests were outside this run. JUnit SHA-256 `5bf94ae227c32a0c61303e5af3772e6b3ac5c387f4bac6db74a2cfe1c5107bf8`. No timing or token conclusion.
