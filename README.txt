S.A.I.L.  /  PROBLEM 02  /  PREPRINT v1.0
When finite pinwheel schedules cannot be split into rounds
Michael S. Moniz  /  Solo Artificial Intelligence Laboratory
17 December 2026

Start with the five-page PDF. Its complete text is also in the TXT file.
Section 5 maps the claims to Lean declaration names. Positions in the
word start at zero in Lean. Rows in the manuscript start at one.

What the result establishes

For k = 5 and n >= 15, and for k >= 6 and n >= 3k - 4, the example admits
a permutation in its first row but no schedule consisting entirely of
permutations. Among feasible instances with no round schedule, the least
possible number of tasks of requirement below n is k - 1 for each k >= 5.
The example attains that minimum. In the family, changing the requirement
of any one of the k - 2 tasks of gap d restores rounds exactly when its
new requirement a satisfies a <= d - 1, with 1 <= a <= kn.

The bounds on n suffice for the construction. The smallest n, the
three- and four-visit cases and the universal first-row question are
outside these results.

Reproduction

Run these commands from the folder containing this README. Check the
files first. The manifest covers every other file in this folder.

    sha256sum -c SHA256SUMS

The tested build uses Python 3, Lean 4.19.0 and an already built Mathlib
v4.19.0 with its dependencies on LEAN_PATH. Put lean on PATH. The
following command builds the 17 modules in a fresh temporary directory,
treats warnings as errors, checks the declaration names and examines their
axiom reports.

    python3 -I check_lean.py

With the dependencies already configured through Lake, one can instead
use the following command.

    lake env python3 -I check_lean.py

A fresh online dependency fetch and standalone lake build were not part
of this verification. The archive contains the project sources and
version pins. The compiler, Mathlib and compiled objects are separate.
ReadBack.lean is an optional import and statement check for use with
compiled modules. Its output appears in records/combined_import.txt.

Checks that need only Python 3

    python3 -I check_lean.py --reports-only
    python3 -I p02_witness.py
    python3 -I tools/formula_check.py p02_witness.py 12 12
    python3 -I tools/check_threshold.py

The first command reads the stored axiom reports without running Lean.
The second checks witnesses, including literal finite windows and
deliberately failing controls. The third compares a Python transcription
of the Lean placement formulas with the manuscript construction. The
fourth swaps the name A with each eligible task in turn and verifies
every row and every gap in the resulting word. These finite checks
illustrate the general results. The exclusion of every possible round
schedule comes from the proof.

An optional earlier regression test covers the first 16 modules and
11 deliberately incorrect variants. It also requires the Lean environment.

    python3 -I tools/lean_build.py .

Its historical output is in records/original_expected_lean.txt. The 17th
module, Problem02/Relabel.lean, adds the general choice of task. Use
check_lean.py for the full project. Earlier version labels inside the
unchanged code record its provenance.

Verification

The 17 Lean modules, ReadBack.lean and the existing checkers are identical
to the reviewed v0.7 files. A fresh build produced the same 163 axiom
reports as records/axioms.txt. Only propext, Classical.choice and
Quot.sound occur. The theorem statements and proofs are unchanged.

The formula comparison covered 656 sizes and 881,128 visits across the
two constructions, including 681,824 visits by the F tasks of formula (2)
and its tail rule. The additional threshold check covered 4,740 choices of the
modified task over those sizes. The chosen task always attains d - 1 and
every other task meets its original requirement.

Author and licenses

Michael S. Moniz, Solo Artificial Intelligence Laboratory (S.A.I.L.)
https://orcid.org/0009-0002-7869-5183

This preprint has not undergone external peer review. See the last page
for references, contributions and the scope of the result.

Copyright 2026 Michael S. Moniz. The paper in PDF and TXT, README and
accompanying documentation are licensed under Creative Commons Attribution-
NonCommercial-ShareAlike 4.0 International (CC BY-NC-SA 4.0).
https://creativecommons.org/licenses/by-nc-sa/4.0/

The Lean sources, Python code and build configuration are licensed under
the Apache License, Version 2.0. See LICENSE-CODE.txt. External dependencies
retain their own licenses and are obtained separately.
