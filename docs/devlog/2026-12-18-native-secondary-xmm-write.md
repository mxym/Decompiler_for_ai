# Preserve an independent XMM1 write in an untyped ELF leaf

This is the XMM1 portion of #22, based on main 6e636e4. The single-XMM0 expression previously hid an independent physical XMM1 write. Track the latest real writer of each low dword of XMM1: refuse that projection when the writer is not represented; leave neutral self copies eligible. This is physical machine evidence, not an inferred second source-level result or signature. No change to parameter analysis or ABI declarations.

On Debian x64, GCC 14.2 Release, the added native_returns regression fails against the original CLI and passes against the independently linked candidate. It checks independent zeroing, a partial overwrite that must not kill a live writer, and a neutral self-copy. With #13 at f0dfc93, native_returns and native_stack_inputs both pass (combined code tree cb524513925fc559a9a9f447a96f24c71ee8f96b before this log).

Real input: distro libalglib.so.4.2.0 SHA-256 c332be8446fa170fe64eb89e49e00fbbdfa80c761ee77e83042d5d142d47f08a. In ordinary and compact sessions, `explain 15aea0` now preserves the XMM1 zeroing at +15aea8. The previous answer was only `return f64(i64(arg1))`; the revised answer falls back to a longer instruction-level summary. `function-asm 15aea0` is byte-identical as a CLI response. No latency or token gain is claimed.

Reproduce with `cmake -S . -B build -DCMAKE_BUILD_TYPE=Release && cmake --build build --target dfa && ctest --test-dir build -R '^native_(returns|stack_inputs)$' --output-on-failure`. The real queries can be piped as session commands to `build/dfa /path/to/libalglib.so.4.2.0 --session --json --gpu=off`; repeat with `--session-compact`. No target program was run. Windows was not tested. Roll back by reverting this single cut, not all of #22.
