# Bind the physical return value in a live call predicate

Ordinary Explain could fold a call and its zero test while leaving a later use of the full physical accumulator unbound. The same register can hold a pre-call input and a distinct post-call result. In LZ4 HC compression, the call at +21676 is tested at +2167b/+2167e, and the nonzero route copies that RAX at +21680 and +21686. The default answer had the call and live copy on one page, so this was not a pagination issue.

Keep the single existing folded call, but bind its full physical RAX inside the original positive or negated predicate when the existing bounded proof cannot show that RAX is dead on both successors. A proven dead value keeps the old rendering. This only applies to an already eligible untyped/observed standalone full-width TEST RAX,RAX. It does not affect declared typed paths, narrow tests, inner expression forms, original instruction anchors, result prototypes or target recovery. The predicate now invokes the existing bounded liveness check; there is no new whole-function pass or raised limit. The nested pseudo-C assignment evaluates the same call once and only then writes RAX; inputs inside the call still use the old values.

## Reproduce

```sh
dfa /usr/lib/x86_64-linux-gnu/liblz4.so.1 --explain=21650 --json --gpu=off
dfa /usr/lib/x86_64-linux-gnu/libc.so.6 --explain=a9390 --json --gpu=off
dfa /usr/lib/x86_64-linux-gnu/libc.so.6 --explain=be540 --json --gpu=off
dfa /usr/lib/x86_64-linux-gnu/libc.so.6 --explain=aa030 --json --gpu=off
ctest --test-dir build -R '^(native_callsite|native_rejoin|native_scalar_ssa|native_returns)$' --no-tests=error --output-on-failure
```

The LZ4 ELF SHA-256 was `67bf8b84af77e962e09be661944f7c61393c4806746734e36db9fbdaebc1de36`. The independent glibc ELF was `c66a84daaeb6dc9e981282f22685037ba36914860f749c45dff6ab4273f4ffde`. Ordinary LZ4 +21650, glibc strdup +a9390 and wcsdup +be540 now make the same new RAX binding explicit (+6 JSON bytes including LF, 269 to 275, 264 to 270, and 283 to 289 respectively). Removing only the binding restores the exact old replies. The old RAX-derived allocation sizes, subsequent uses, and output paging are unchanged. The already explicit strndup +aa030 result is byte-identical (273 bytes), retaining its separate call and tested byte store. The imported allocator target is nominal, not a claim about runtime binding; the libraries were not executed.

All four targeted CPU suites passed, including true/false polarity, full and low register aliases, unchanged narrow/dead cases, repeated pagination, and original assembly. Both binaries were built from the same a120792 source family with the same Debian GCC14 compatibility adjustment. The original #25 executable SHA-256 was `6a7484e5c8c14d013f8ebf2be4a9cd0aa80236539e7392bdabad80e12e5c446f`; this isolated candidate was `24ba9c63c95398aad67a26dfc53d1d8d04f448807fabd69f69ef322ded63f83c`. Output bytes are not tokens or timing. Revert this follow-on to keep the original live-copy fix but restore old predicate presentation.
