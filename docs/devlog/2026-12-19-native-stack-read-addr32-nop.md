# Keep stack-read evidence across address-size-prefixed NOPs

The stack-read proof already recognizes decoded legacy NOP/WIDENOP, but
it rejected address width 32 before checking that the instruction never
evaluates its address. Check the existing NOP predicate first. The address
width restriction still applies to all modeled data operations. This
does not admit address-size-prefixed MOV, writes, or control transfers.

For the same Win64 stack-read body, the old #13 leaf kept both reads for
no padding, `90`, `90 90`, `66 90`, and `0f 1f 00`. It omitted the
first read in Explain for `67 90`, `67 0f 1f 00`, and
`67 0f 1f 44 00 00`. The updated leaf keeps both reads in all eight
fixtures, in ordinary and compact sessions, without changing any raw
assembly frame. The restored first read is at +1010; the second is
at +101f, +1021, or +1023 for the three new forms.

The existing declared/undeclared cases are retained. Address-size-prefixed
real read and write, conditional overwrite, register read/modify/write,
unknown alias store, and a third stack read still keep their physical effects.
The fixture binaries are inspected, never executed.

Focused Linux GCC Release verification: the exact old f0dfc93 leaf on
the 6e636e4 core and the candidate on 493130f each used their matching
unchanged object archives. The portable gate completed with the candidate;
493130f with unmodified #13 reproduced the new assertion failure. No
full CTest, Windows, or latency claim is made by this isolated run.

Run the registered test containing `native_leaf_slots.check` or invoke it
directly with `PYTHONPATH=tests python3 - <build>/dfa`:

```python
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from native_leaf_slots import check

with TemporaryDirectory() as directory:
    check(sys.argv[1], Path(directory))
```
