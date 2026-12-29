# What to read in this Lean 4 library

This folder formalizes the mathematical results of *The First Palindromic van der Waerden Threshold for Three Reds and Thirty Blues Equals 844* (version 1) in Lean 4 (`v4.37.1`).

The comments above the compared theorems summarize their hypotheses (the exact Lean statement below each comment is authoritative, including all structural preconditions such as `Case.NoDupVars` on child cases). All other comments of the library, also those at the head of a file, are short descriptions. What is proved is the Lean statement below each comment.

## File guide

- `RegistryChallenge.lean` — Single self-contained statement file importing Mathlib only, with all definitions and the 6 compared theorems left open (`sorry`) for independent comparison with `lake comparator`.
- `RegistrySolution.lean` — Publicly re-exports `PalindromicVDW` (zero new declarations) as the comparator solution target.
- `PalindromicVDW/Defs.lean` — All definitions used by the compared statements: `Color`, `Coloring`, `IsPalindromic`, `HasRedAP3`, `HasBlueAP30`, `IsAdmissible`, `HasAdmissible`, `IsFirstThreshold`, `IsSecondThreshold`, `trimColoring`, published half-lists `leftReds843` and `leftReds854`, colorings `witness843`, `witness854`, and `witness844`, `redCount`, propositional CNF types (`Lit`, `Clause`, `CNF`, `symClauses`, `redAP3Clauses`, `blueAP30Clause`, `blueAP30Clauses`, `phiCNF`, `centerLit845`, `CNF.withCase`), and case-partition predicates (`Case`, `Case.NoDupVars`, `Case.Sat`, `Case.Preserves`, `Case.Conflicts`, `Case.PairwiseConflict`, `Case.size`, `casesTotalSize`).
- `PalindromicVDW/Parity.lean` — Proves Lemma 2.1 (end deletion `n ≥ 3 → n - 2`, iterated same-parity descent, and contrapositive).
- `PalindromicVDW/VanDerWaerden.lean` — Uses Mathlib's Hales–Jewett theorem (`Combinatorics.Line.exists_mono_in_high_dimension`) to prove `∃ N, ∀ n ≥ N, ¬ HasAdmissible n`, establishing unconditional existence and uniqueness of both `p` (`IsFirstThreshold p`) and `q` (`IsSecondThreshold q`).
- `PalindromicVDW/Witnesses.lean` — Proves Proposition 2.2 directly in Lean's kernel (no trusted compiler reduction): admissibility of `witness843` (`72` reds, blue center `422`) and `witness854` (`78` reds) via a soundness-proved binary search tree check for red 3-APs and a residue-class gap checker `coversGaps30` for blue 30-APs; admissibility of `witness844` via five end deletions of `witness854`; exact symbolic/kernel red counts; and parity descent covering all positive odd lengths `≤ 843`, all positive even lengths `≤ 854`, and all positive lengths `≤ 844`.
- `PalindromicVDW/CNF.lean` — Proves Section 3's exact Boolean encoding equivalence (`phiCNFEquiv`, `CNF.Satisfiable (phiCNF 845) ↔ HasAdmissible 845`, and for all `n ≥ 1`), clause widths (`2`, `3`, `30`; no unit center clause), general progression count formula `n * D - (k - 1) * (D * (D + 1) / 2)` for all `n` and `k ≥ 2` with `D = (n - 1) / (k - 1)`, exact clause counts for `phiCNF 845` (`844 + 178,084 + 11,890 = 190,818`), progression counts for `843` (`177,241`; `11,832`) and `854` (`181,902`; `12,151`), and the forced blue center remark at position `423`.
- `PalindromicVDW/CasePartition.lean` — Proves Section 3's case-partition soundness: internally establishes that a case fixing `b` distinct positions matches `2^(n - b)` assignments, and exports child-division partitioning (for parent and child cases each satisfying `NoDupVars`, with preservation, pairwise conflict, and size summation), full-coverage UNSAT transfer (for pairwise-conflicting `NoDupVars` leaves whose sizes sum to `2^n` and that each contradict `φ`), and a concrete two-case non-vacuity witness for every `n ≥ 1`.
- `PalindromicVDW/Paper.lean` — Assembles all 6 compared theorems in `PalindromicVDW.Paper`, including Theorem 1.1 conditional on the single explicit typed computational hypothesis `h_unsat : ¬ CNF.Satisfiable (phiCNF 845)`.
- `PrintAxioms.lean` — Prints `#check` and `#print axioms` for all 6 compared theorems.

## Mathematical and indexing notes

- **0-based vs. 1-based indexing:** A coloring of `[n] = {1, ..., n}` is represented as `w : Fin n → Color`, where `i : Fin n` encodes 1-based position `i.val + 1`. Reflection `k ↦ n + 1 - k` pairs `i, j : Fin n` with `i.val + j.val + 1 = n`. Center position `422` of length `843` is `(421 : Fin 843)`, and center position `423` of length `845` is `(422 : Fin 845)`. The half-lists `leftReds843` and `leftReds854` store the exact 1-based indices printed in Proposition 2.2.
- **Alternative proof route for Proposition 2.2:** Instead of iterating over all `177,241` / `181,902` triples and `11,832` / `12,151` thirty-term progressions explicitly in the kernel, `Witnesses.lean` checks red 3-APs over the 72 / 78 red positions via a BST lookup (`noRedAP3Check`) and checks blue 30-APs along each step `1 ≤ d ≤ 29` and residue class `0 ≤ r < d` via a gap checker (`coversGaps30`), with complete soundness proofs connecting both checkers to `¬ HasRedAP3` and `¬ HasBlueAP30`. The exact progression counts from the Proposition 2.2 table are separately proved in `CNF.lean`.
- **Unconditional existence of `(p, q)`:** Van der Waerden finiteness for `(3, 30)` is proved inside Lean from Mathlib's Hales–Jewett theorem, so `Theorem 1.1` requires no external hypothesis for the existence of `q`.
- **Open second coordinate:** Given `h_unsat : ¬ CNF.Satisfiable (phiCNF 845)`, `Theorem 1.1` proves `q` exists uniquely, is odd with `q ≥ 855`, and satisfies `q = 855 ↔ ¬ HasAdmissible 856`. Whether `q = 855` remains open (excluding `856` is not claimed), and no exact value is claimed for the unrestricted van der Waerden number `w(2; 3, 30)`.

## External computational premise (not formalized or replayed in Lean)

Theorem 1.1 (`PalindromicVDW.Paper.theorem_1_1`) takes `h_unsat : ¬ CNF.Satisfiable (phiCNF 845)` as a single explicit typed hypothesis (never an axiom). In Section 3 of the paper, this finite exclusion of the `845`-variable, `190,818`-clause formula was checked externally across `939,854` final cases (with `483` retained sample proofs later rechecked). The full proof files were too large to retain, and no Lean verification or public replay of the SAT refutation is claimed; independent verification of the exclusion requires a new computation.

## Verification

- **Lean 4 (`v4.37.1`):** `./scripts/check.sh` verifies frozen statement hashes, scans all Lean files for forbidden constructs, builds the library, and verifies every mapped declaration's kernel axioms against Lean's three standard axioms.
- **`lake comparator` (standard and bounded paranoid):** independently compares `RegistryChallenge` against `RegistrySolution` under `comparator.json`, verifying exact definitional and statement agreement and confirming only the three permitted axioms are used.
- **`nanoda`:** independent proof checker run alongside `lake comparator` on the exported declarations.

Copyright (C) Dave Goel 2026–now. All rights reserved.
