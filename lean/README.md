<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Five supporting results of the paper are proved unconditionally in Lean 4, and Theorem 1.1 is proved given one explicit typed external computational premise for the length-845 exclusion (listed below; no axiom added).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda | a second proof checker, written independently, agrees with Lean | passed |
| Comparator | the 6 compared theorems match their stated Lean declarations in RegistryChallenge.lean | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_palindromic-van-der-waerden-3-30-threshold/
<!-- LIVE-LINKS-END -->

# The First Palindromic van der Waerden Threshold for Three Reds and Thirty Blues Equals 844: Lean 4 proofs

Theorem numbers as in version 1 of the paper.

In Lean 4 (`v4.37.1`), 5 of the 6 compared theorems — Lemma 2.1, Proposition 2.2, Section 1 existence and uniqueness of the threshold pair `(p, q)`, Section 3 exact CNF encoding equivalence and counts (with forced blue center), and Section 3 case-partition coverage and UNSAT transfer soundness — are proved unconditionally from Lean's three standard axioms with no external hypotheses and no custom axioms. Theorem 1.1 deduces that length `845` is inadmissible, `p = 844`, the admissible odd lengths are precisely the positive odd integers `≤ 843`, all positive even lengths `≤ 854` are admissible, in `[845, 855]` precisely `846, 848, 850, 852, 854` are admissible, and the second coordinate `q` exists uniquely, is odd with `q ≥ 855`, and satisfies `q = 855 ↔ ¬ HasAdmissible 856`, given ONE explicit typed computational hypothesis (`h_unsat : ¬ CNF.Satisfiable (phiCNF 845)`). The second coordinate `q` remains open (`q = 855` is not claimed), and no exact value is claimed for the unrestricted van der Waerden number `w(2; 3, 30)`.

**Proved unconditionally (5 compared theorems, zero external hypotheses):**

- **Lemma 2.1** (`PalindromicVDW.Paper.lemma_2_1`): parity-preserving end deletion (`n ≥ 3 → n - 2`), iterated same-parity descent to all positive `m ≤ n` with `m ≡ n (mod 2)`, and its contrapositive propagating inadmissibility upward within each parity class.
- **Proposition 2.2** (`PalindromicVDW.Paper.proposition_2_2`): kernel-checked admissibility of the reflected published half-lists `S_{843}` (`36` entries, `72` red positions total, blue center `422`) and `S_{854}` (`39` entries, `78` red positions total), derived length-844 witness `witness844` via fivefold end deletion of `witness854`, exact progression counts `(177,241; 11,832)` at `843` and `(181,902; 12,151)` at `854`, and admissibility of every positive odd length `≤ 843`, every positive even length `≤ 854`, and every positive length `≤ 844`.
- **Section 1 threshold existence** (`PalindromicVDW.Paper.section_1_thresholds_exist`): proves (via Mathlib's Hales–Jewett theorem) that there exists `N` such that no length `n ≥ N` is admissible (`HasAdmissible`), yielding unconditional existence and uniqueness of both `p` (`IsFirstThreshold p`) and `q` (`IsSecondThreshold q`).
- **Section 3 exact Boolean problem** (`PalindromicVDW.Paper.section_3_cnf_equivalence`): explicit bijection between satisfying assignments of `phiCNF n` and admissible palindromic `(3, 30)` colorings (`true` = red), giving `CNF.Satisfiable (phiCNF 845) ↔ HasAdmissible 845` (and for all `n ≥ 1`); exact clause widths (`2`, `3`, `30`) with no unit center clause; exact clause counts for `phiCNF 845` (`844 + 178,084 + 11,890 = 190,818`); general progression count formula `n * D - (k - 1) * (D * (D + 1) / 2)` for all `n` and `k ≥ 2` with `D = (n - 1) / (k - 1)`; and forced blue center at position `423`.
- **Section 3 case-partition soundness** (`PalindromicVDW.Paper.section_3_case_partition_sound`): child-division partition soundness (given a parent case and child cases each with distinct fixed positions `NoDupVars`, where each child preserves the parent `Preserves`, children pairwise conflict `PairwiseConflict`, and their sizes `Case.size = 2^(n - length)` sum to the parent's size, every assignment matching the parent matches a unique child), full-coverage UNSAT transfer (for pairwise-conflicting cases with distinct fixed positions `NoDupVars` whose sizes sum to `2^n` and that each make `φ.withCase C` unsatisfiable, `φ` is unsatisfiable), and a concrete two-case non-vacuity witness for every `n ≥ 1`. (The cardinality lemma `|caseSet C| = 2^(n - C.length)` is proved internally in `CasePartition.lean`.)

**Proved given one explicit external computational premise (1 compared theorem, no axiom added):**

- **Theorem 1.1** (`PalindromicVDW.Paper.theorem_1_1`): takes `h_unsat : ¬ CNF.Satisfiable (phiCNF 845)` as a single explicit typed hypothesis (never an axiom) and deduces `¬ HasAdmissible 845`, `p = 844`, exact characterization of admissible odd lengths (`≤ 843`), admissibility of all positive even lengths `≤ 854`, exact admissible set `{846, 848, 850, 852, 854}` in `[845, 855]`, and existence, uniqueness, oddness, lower bound `q ≥ 855`, and `q = 855 ↔ ¬ HasAdmissible 856` for the second coordinate `q`.

**External computational premise (not formalized or replayed in Lean):**

- **Length-845 CNF exclusion (`Section 3`, `939,854` final cases):** the unsatisfiability of the `845`-variable, `190,818`-clause Boolean formula `phiCNF 845` is an external computational premise reported in Section 3 of the paper. The full contradiction proof files were not retained, and no Lean verification or public replay of the SAT refutation is claimed; independent verification of the exclusion requires a new computation.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the files, definitions, and verification commands. The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_palindromic-van-der-waerden-3-30-threshold).

`RegistryChallenge.lean` is the one file with open proofs. It states all 6 compared theorems together with all definitions for independent verification with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 6 distinct declarations across 6 mapped rows (1 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

To print the kernel axiom dependencies of all 6 compared theorems directly, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. All rights reserved.
