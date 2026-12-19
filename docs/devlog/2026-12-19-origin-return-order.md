# Preserve a proven return arm independently of Jcc layout

Both equivalent helper bodies use the same caller and untouched child.
The replay keeps an opaque first fall-through only as an internal guard
witness. It emits the opposite proved return only if the next replay
succeeds through that same single guard (RVA, owner and original condition).
The existing rules for alternate entries, narrow writes, and accepted opaque
stops are unchanged. Both unknown arms still leave the original CALL only.
No claim that the sibling returns.

Focused Linux A/B: the JZ layout is byte-identical (346 B with LF); the JNZ
layout grows 156→340 B in both Origin modes, linking the known value to
the taken edge. Raw caller assembly, function assembly, and ordinary
Explain are byte-identical for both layouts. Fully resolved, both opaque,
alternate caller entry, AL-only writer and instruction-budget negatives pass
in the focused check_one_paid_return_arm on B; A fails at the new inverse
layout. The isolated link combines the 493130ff build's existing objects
with the local #30 checkout's flow/local objects; full suite has a shared
unrelated call-navigation expectation mismatch in this mixed link, so don't
claim a full pass or exact public-head build. No target execution.
