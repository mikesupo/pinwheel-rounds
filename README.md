# When finite pinwheel schedules cannot be split into rounds

[Michael S. Moniz](https://orcid.org/0009-0002-7869-5183) · Solo Artificial Intelligence Laboratory (S.A.I.L.) · Problem 02

**Preprint v1.0 · 17 December 2026 · Not peer reviewed**

[Zenodo DOI](https://doi.org/10.5281/zenodo.25315527) · [Read the paper (PDF)](https://zenodo.org/records/25315527/files/SAIL_Problem_02_Rounds_v1_0.pdf?download=1) · [Download the proofs and plain-text paper (ZIP)](https://zenodo.org/records/25315527/files/SAIL_Problem_02_Proofs_v1_0.zip?download=1)

Each of $n$ tasks must appear $k$ times in a schedule of $kn$ slots. Each task has a minimum gap between visits. If a schedule exists, can we always divide the work into $k$ consecutive rounds of $n$ slots, visiting every task once in every round?

**For every $k \ge 5$, the answer can be no.** Our examples even allow a permutation in the first block. The obstruction appears when we require a permutation in every block.

## One unit changes the answer

Take six visits to each of fourteen tasks. The minimum gaps are 2 for T, 7 for A through D, 14 for digits 1 through 5, 15 for X, Y and W, and 16 for Z. Read each column of schedules from top to bottom.

| Block | Feasible with A at 7 | All rounds with A at 6 |
| --- | --- | --- |
| 1 | `XYWZ1A2B3D4C5A` | `XYWZ1B2C3D4A5T` |
| 2 | `BXYW1Z2C3D4T5A` | `BXYW1Z2C3D4A5T` |
| 3 | `BCXYW12Z3D4T5A` | `BCXYW12Z3D4A5T` |
| 4 | `BCDXYW123Z4T5B` | `BCDXYW123Z4A5T` |
| 5 | `CADTXYW1234Z5T` | `BCDAXYW1234Z5T` |
| 6 | `CBDTAXYW12345Z` | `BCDATXYW12345Z` |

A appears twice in the first block on the left. The last block contains every task exactly once, so reversing the entire schedule gives a valid permutation first. Section 2 proves that **no rearrangement** can give six complete rounds at the original requirements. Two consecutive transitions would force T into disjoint parts of the same block.

On the right, A moves from column 12 in block 4 to column 4 in block 5. Its gap is $14+4-12=6$. This schedule works as soon as A's requirement drops by one. The same conclusion holds for B, C or D by exchanging names.

## General result

- **Theorem 1.** The construction works for $k=5$ with $n \ge 15$, and for each $k \ge 6$ with $n \ge 3k-4$. These bounds on $n$ are sufficient. At every such $k$, the minimum number of tasks with required gap below $n$ in any counterexample is exactly $k-1$.
- **Corollary 2.** In the constructed family, choose any one of the $k-2$ tasks of common gap $d$. Keep all other requirements fixed. For an integer replacement $1 \le a \le kn$, a round schedule exists exactly when $a \le d-1$.

The results leave the three- and four-visit cases, the smallest possible task counts and the universal first-block question unresolved.

## Reproduce the checks

Run these commands in the directory containing `lean-toolchain` and `SHA256SUMS`. In the Zenodo ZIP that directory is `Problem02/`. The example and finite checks need only Python 3.

```sh
sha256sum -c SHA256SUMS
python3 -I p02_witness.py
python3 -I tools/formula_check.py p02_witness.py 12 12
python3 -I tools/check_threshold.py
python3 -I check_lean.py --reports-only
```

The formula test compares 881,128 visits over 656 sizes. The threshold test checks 4,740 choices of the modified task. The last command reads the recorded axiom reports.

For a fresh build, use Lean 4.19.0 and a built Mathlib v4.19.0 with its dependencies on `LEAN_PATH`. Run `python3 -I check_lean.py`, or `lake env python3 -I check_lean.py` in a configured Lake environment. The release build compiled 17 modules and checked the axiom reports for all 163 theorem and lemma declarations.

| Claim | Lean file | Declaration |
| --- | --- | --- |
| Minimum-gap and window equivalence | `Problem02/Window.lean` | `window_iff` |
| Lower bound on short tasks | `Problem02/Word.lean` | `counterexample_short` |
| Impossibility of rounds | `Problem02/NoRounds.lean` | `no_round_pos` |
| Feasible construction | `Problem02/Sec3Proof.lean` | `sec3_schedule` |
| Main theorem | `Problem02/Theorems.lean` | `theorem1`, `theorem1_window` |
| Any eligible task | `Problem02/Relabel.lean` | `corollary2_any`, `corollary2_any_window` |

## Citation and licenses

Moniz, M. S. (2026). *When finite pinwheel schedules cannot be split into rounds* (Version 1.0) [Preprint]. Zenodo. [10.5281/zenodo.25315527](https://doi.org/10.5281/zenodo.25315527)

This work studies the all-round extension of the two-visit disconnection property in [Kanellopoulos, Finite Pinwheel Covering](https://doi.org/10.4230/LIPIcs.ISAAC.2026.45), Lemma 3 and Section 6. The corresponding result is Lemma 1 in [arXiv v5](https://arxiv.org/abs/2607.28574v5).

Michael S. Moniz directed the project. Neon and Grok assisted exploration. Astra (ChatGPT) developed the family and proof and formalized relabelling. Claude formalized the main results.

© 2026 Michael S. Moniz. The paper and documentation use [CC BY-NC-SA 4.0](https://creativecommons.org/licenses/by-nc-sa/4.0/). The Lean sources, Python code and build configuration use [Apache 2.0](https://www.apache.org/licenses/LICENSE-2.0).
