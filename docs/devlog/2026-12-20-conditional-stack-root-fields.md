# Observe guarded writes through a loaded entry stack pointer

An untyped SysV ELF field query can identify a narrow additional
write: the base is loaded with one m64 MOV from an aligned positive
entry-RSP offset before any stack write or alternate entry, and a
short, exclusively entered, non-null fall-through uses that same
base for an m32 MOV. The guard is an exact 64-bit TEST-self or CMP
against zero. The side proof holds only the original physical
register. A modeled overwrite or opaque effect kills it. It does
not alter the regular path table, joined-base machinery or call
budget, and does not infer a parameter number or object layout.

In libFLAC, Fields for the encoder diagnostic getter +48e00 adds
only the conditional write at +48e83, with m64 pointer load +48e10
and JZ guard +48e76. The previous twelve observations are unchanged.
Ordinary JSON+LF grows from 806 to 913 bytes; compact grows from
626 to 718. The first 12 observations keep their order; the added
row can be read with next. Explain, ASM and Origin are unchanged.

The portable native_fields test covers both session modes, two entry
stack offsets, both guards, pagination, narrow and overwritten values,
a preexisting stack write, an alternate branch into the guarded body
and CMOV. The CMOV result must retain the original unknown arm.
Linux GCC Release 49a0689 baseline failed the new test and the
combined build passed. The source and test patches were recovered
byte-for-byte after a cloud reset and apply unchanged on c600f0f.
No target binary is executed.

V5 also requires the short branch's bypass target to be inside the
same bounded owner. A portable boundary control changes only JZ's
relative displacement: its target becomes the exclusive end of the
unwind range. The original argument read remains, but the optional
stack-root write observation is withheld. The store address check
uses widened arithmetic.

Exact 1017342 Release stock and V5 with the separate VPINSRD change
each passed 53 CTests with two GPU skips. Real FLAC gave the same
sole guarded row in both modes. Windows and throughput were not measured.

Retested on 46a12c5: stock and combined GNU/Linux Release
each passed 53 CTests (two GPU skips), and the updated test failed as
expected on stock. The matching real-program A/B retained the result above.
