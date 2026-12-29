-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Author: Dave Goel
module

public import PalindromicVDW.Defs
import PalindromicVDW.Parity
import PalindromicVDW.VanDerWaerden
import PalindromicVDW.Witnesses
import PalindromicVDW.CNF
import PalindromicVDW.CasePartition

/-!
# Compared Theorems for Paper Version 1

Proves every mathematical result of *The First Palindromic van der Waerden Threshold for Three
Reds and Thirty Blues Equals 844* (version 1) under the exact names and signatures matched by
`RegistryChallenge.lean`.
-/

@[expose] public section

namespace PalindromicVDW.Paper

open PalindromicVDW

/-- **Lemma 2.1** (End deletion, Ahmed–Kullmann–Snevily Lemma 5.1):
    for every `n ≥ 3`, deleting one position from each end of an admissible palindromic `(3, 30)`
    coloring of length `n` yields an admissible coloring of length `n - 2`; hence if `n ≥ 3` is
    admissible then `n - 2` is admissible. Iterated same-parity descent gives admissibility for
    every positive `m ≤ n` with `m % 2 = n % 2`, and the contrapositive propagates inadmissibility
    upward within each parity class. -/
theorem lemma_2_1 :
    (∀ (n : ℕ), 3 ≤ n → ∀ (w : Coloring n), IsAdmissible n w →
      IsAdmissible (n - 2) (trimColoring w)) ∧
    (∀ (n : ℕ), 3 ≤ n → HasAdmissible n → HasAdmissible (n - 2)) ∧
    (∀ (m n : ℕ), 1 ≤ m → m ≤ n → m % 2 = n % 2 → HasAdmissible n → HasAdmissible m) ∧
    (∀ (n₀ n : ℕ), 1 ≤ n₀ → n₀ ≤ n → n % 2 = n₀ % 2 → ¬ HasAdmissible n₀ → ¬ HasAdmissible n) := by
  exact ⟨fun _ hn _ hw => isAdmissible_trimColoring hn hw,
         fun _ hn hadm => hasAdmissible_sub_two hn hadm,
         fun _ _ hm hmn hpar hn => hasAdmissible_of_le_of_parity hm hmn hpar hn,
         fun _ _ hn₀ hle hpar hfail => not_hasAdmissible_of_ge_of_parity hn₀ hle hpar hfail⟩

/-- **Proposition 2.2** (Certified lower examples at lengths 843 and 854, and parity consequences):
    the reflected colorings `witness843` (`36` half-list entries, `72` red positions total, blue
    center `422`) and `witness854` (`39` half-list entries, `78` red positions total) are kernel-
    verified admissible for `(3, 30)`, with exact progression counts `(177,241; 11,832)` for `843`
    and `(181,902; 12,151)` for `854`. Deleting five positions from each end of `witness854`
    yields an admissible length-844 coloring `witness844`. Consequently every positive odd length
    `≤ 843`, every positive even length `≤ 854`, and every positive length `≤ 844` is admissible. -/
theorem proposition_2_2 :
    IsAdmissible 843 witness843 ∧
    IsAdmissible 854 witness854 ∧
    IsAdmissible 844 witness844 ∧
    HasAdmissible 843 ∧
    HasAdmissible 854 ∧
    HasAdmissible 844 ∧
    leftReds843.length = 36 ∧ redCount witness843 = 72 ∧
    witness843 (421 : Fin 843) = Color.blue ∧
    leftReds854.length = 39 ∧ redCount witness854 = 78 ∧
    (redAP3Clauses 843).length = 177241 ∧
    (blueAP30Clauses 843).length = 11832 ∧
    (redAP3Clauses 854).length = 181902 ∧
    (blueAP30Clauses 854).length = 12151 ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 843 → Odd n → HasAdmissible n) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ 854 → Even n → HasAdmissible n) ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 844 → HasAdmissible n) := by
  rcases witness843_meta with ⟨h843l, h843r, h843c⟩
  rcases witness854_meta with ⟨h854l, h854r⟩
  rcases progression_counts_843_854 with ⟨hc1, hc2, hc3, hc4⟩
  exact ⟨isAdmissible_witness843, isAdmissible_witness854, isAdmissible_witness844,
         ⟨by omega, witness843, isAdmissible_witness843⟩,
         ⟨by omega, witness854, isAdmissible_witness854⟩,
         ⟨by omega, witness844, isAdmissible_witness844⟩,
         h843l, h843r, h843c, h854l, h854r,
         hc1, hc2, hc3, hc4,
         fun _ h1 hle hodd => hasAdmissible_odd_le_843 h1 hle hodd,
         fun _ h2 hle heven => hasAdmissible_even_le_854 h2 hle heven,
         fun _ h1 hle => hasAdmissible_le_844 h1 hle⟩

/-- **Section 1** (Existence and uniqueness of `pdw(2; 3, 30) = (p, q)` via Van der Waerden):
    proved unconditionally in Lean via Mathlib's Hales–Jewett theorem: there exists `N` such that
    no length `n ≥ N` is admissible, and hence both coordinates `p` (`IsFirstThreshold p`) and `q`
    (`IsSecondThreshold q`) exist and are unique. -/
theorem section_1_thresholds_exist :
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ HasAdmissible n) ∧
    (∃! p : ℕ, IsFirstThreshold p) ∧
    (∃! q : ℕ, IsSecondThreshold q) :=
  ⟨exists_forall_not_hasAdmissible, existsUnique_isFirstThreshold, existsUnique_isSecondThreshold⟩

/-- **Section 3** (Exact Boolean problem at length 845):
    (1) for every `n`, truth assignments satisfying `phiCNF n` are in explicit bijection with
    admissible palindromic `(3, 30)` colorings of `[n]` (`true` = red), so `phiCNF 845` is
    satisfiable iff length `845` is admissible (and similarly for every `n ≥ 1`);
    (2) clauses of Groups 1, 2, 3 have widths `2`, `3`, `30` respectively, with no unit center
    clause, and `phiCNF 845` has `844 + 178,084 + 11,890 = 190,818` clauses;
    (3) the general progression count formula `n * D - (k - 1) * (D * (D + 1) / 2)` holds for
    every `n` and `k ≥ 2` with `D = (n - 1) / (k - 1)`; and
    (4) forcing center position `423` (`422 : Fin 845`) red makes `phiCNF 845` unsatisfiable, so
    every admissible length-845 coloring colors position `423` blue. -/
theorem section_3_cnf_equivalence :
    (∀ n : ℕ, ∃ e : {τ : Fin n → Bool // CNF.Satisfies τ (phiCNF n)} ≃
          {w : Coloring n // IsAdmissible n w},
      ∀ (τ : Fin n → Bool) (hτ : CNF.Satisfies τ (phiCNF n)) (i : Fin n),
        (e ⟨τ, hτ⟩).val i = if τ i then Color.red else Color.blue) ∧
    (CNF.Satisfiable (phiCNF 845) ↔ HasAdmissible 845) ∧
    (∀ n : ℕ, 1 ≤ n → (CNF.Satisfiable (phiCNF n) ↔ HasAdmissible n)) ∧
    (∀ n : ℕ, ∀ c ∈ symClauses n, c.length = 2) ∧
    (∀ n : ℕ, ∀ c ∈ redAP3Clauses n, c.length = 3) ∧
    (∀ n : ℕ, ∀ c ∈ blueAP30Clauses n, c.length = 30) ∧
    (∀ c ∈ phiCNF 845, c.length ≠ 1) ∧
    (symClauses 845).length = 844 ∧
    (redAP3Clauses 845).length = 178084 ∧
    (blueAP30Clauses 845).length = 11890 ∧
    (phiCNF 845).length = 190818 ∧
    (∀ n k : ℕ, 2 ≤ k →
      let D := (n - 1) / (k - 1)
      ((List.range D).map fun d0 => n - (k - 1) * (d0 + 1)).sum =
        n * D - (k - 1) * (D * (D + 1) / 2)) ∧
    ¬ CNF.Satisfiable ((phiCNF 845).withCase [centerLit845]) ∧
    (∀ w : Coloring 845, IsAdmissible 845 w → w (422 : Fin 845) = Color.blue) := by
  rcases phiCNF_845_counts with ⟨c1, c2, c3, c4⟩
  exact ⟨fun n => ⟨phiCNFEquiv n, fun _ _ _ => rfl⟩,
         satisfiable_phiCNF_iff (by omega),
         fun _ hn => satisfiable_phiCNF_iff hn,
         symClauses_width, redAP3Clauses_width, blueAP30Clauses_width,
         phiCNF_no_unit_clause 845,
         c1, c2, c3, c4,
         ap_count_formula,
         not_satisfiable_phiCNF_845_centerRed,
         fun _ hw => center_blue_of_isAdmissible_845 hw⟩

/-- **Section 3** (Case-partition coverage and UNSAT transfer soundness, Computational check):
    (1) at any division of a parent case (with distinct fixed positions) into child cases that
    preserve the parent's conditions, pairwise differ on a shared fixed position, and whose sizes
    `2^(n - b)` sum to the parent's size, every assignment matching the parent belongs to a unique
    child case;
    (2) if a family of pairwise-conflicting cases (each fixing distinct positions) has sizes summing
    to `2^n` and every case contradicts `φ`, then `φ` is unsatisfiable; and
    (3) non-vacuity: for every `n ≥ 1`, a nontrivial two-case partition of `2^n` assignments exists. -/
theorem section_3_case_partition_sound :
    (∀ (n : ℕ) (parent : Case n) (children : List (Case n)),
      parent.NoDupVars →
      (∀ C ∈ children, C.NoDupVars) →
      (∀ C ∈ children, C.Preserves parent) →
      Case.PairwiseConflict children →
      casesTotalSize children = parent.size →
      ∀ τ : Fin n → Bool, Case.Sat τ parent →
        ∃! i : Fin children.length, Case.Sat τ (children.get i)) ∧
    (∀ (n : ℕ) (φ : CNF n) (leaves : List (Case n)),
      (∀ C ∈ leaves, C.NoDupVars) →
      Case.PairwiseConflict leaves →
      casesTotalSize leaves = 2 ^ n →
      (∀ C ∈ leaves, ¬ CNF.Satisfiable (φ.withCase C)) →
      ¬ CNF.Satisfiable φ) ∧
    (∀ n : ℕ, 1 ≤ n →
      ∃ leaves : List (Case n),
        leaves.length = 2 ∧
        (∀ C ∈ leaves, C.NoDupVars) ∧
        Case.PairwiseConflict leaves ∧
        casesTotalSize leaves = 2 ^ n) :=
  ⟨fun _ => case_division_partition,
   fun _ => unsat_of_case_partition,
   exists_nontrivial_case_partition⟩

/-- **Theorem 1.1** (First coordinate `p = 844`, conditional on the single explicit computational
    premise `h_unsat : ¬ CNF.Satisfiable (phiCNF 845)` reported in Section 3):
    given that the 845-variable, 190,818-clause palindromic CNF `phiCNF 845` is unsatisfiable
    (an external computer check not replayed in Lean; zero custom axioms), we have:
    (1) length `845` is inadmissible;
    (2) the first palindromic van der Waerden coordinate is `p = 844` (`IsFirstThreshold 844`);
    (3) the admissible odd lengths are precisely the positive odd integers `≤ 843`;
    (4) all positive even lengths `≤ 854` are admissible;
    (5) in `[845, 855]`, precisely `846, 848, 850, 852, 854` are admissible; and
    (6) the second coordinate `q` exists uniquely, is odd with `q ≥ 855`, and satisfies
    `q = 855 ↔ ¬ HasAdmissible 856` (leaving whether `q = 855` open). -/
theorem theorem_1_1
    (h_unsat : ¬ CNF.Satisfiable (phiCNF 845)) :
    ¬ HasAdmissible 845 ∧
    IsFirstThreshold 844 ∧
    (∀ n : ℕ, Odd n → (HasAdmissible n ↔ 1 ≤ n ∧ n ≤ 843)) ∧
    (∀ n : ℕ, 2 ≤ n → n ≤ 854 → Even n → HasAdmissible n) ∧
    (∀ n : ℕ, 845 ≤ n → n ≤ 855 →
      (HasAdmissible n ↔ n = 846 ∨ n = 848 ∨ n = 850 ∨ n = 852 ∨ n = 854)) ∧
    (∃! q : ℕ, IsSecondThreshold q) ∧
    (∀ q : ℕ, IsSecondThreshold q → Odd q ∧ 855 ≤ q ∧ (q = 855 ↔ ¬ HasAdmissible 856)) := by
  have hno845 : ¬ HasAdmissible 845 := fun h => h_unsat ((satisfiable_phiCNF_iff (by omega)).mpr h)
  have hodd_fail : ∀ n : ℕ, 845 ≤ n → Odd n → ¬ HasAdmissible n := by
    intro n hge hodd
    rcases hodd with ⟨k, rfl⟩
    exact not_hasAdmissible_of_ge_of_parity (by omega) hge (by omega) hno845
  have hodd_iff : ∀ n : ℕ, Odd n → (HasAdmissible n ↔ 1 ≤ n ∧ n ≤ 843) := by
    intro n hodd
    constructor
    · intro hadm
      refine ⟨hadm.1, ?_⟩
      by_contra hgt
      have hge : 845 ≤ n := by
        rcases hodd with ⟨k, rfl⟩
        omega
      exact hodd_fail n hge hodd hadm
    · rintro ⟨h1, hle⟩
      exact hasAdmissible_odd_le_843 h1 hle hodd
  have hfirst : IsFirstThreshold 844 := by
    refine ⟨fun _ h1 hle => hasAdmissible_le_844 h1 hle, ?_⟩
    intro m hm
    by_contra hgt
    exact hno845 (hm 845 (by omega) (by omega))
  have hinterval : ∀ n : ℕ, 845 ≤ n → n ≤ 855 →
      (HasAdmissible n ↔ n = 846 ∨ n = 848 ∨ n = 850 ∨ n = 852 ∨ n = 854) := by
    intro n hlo hhi
    constructor
    · intro hadm
      rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
      · omega
      · exact False.elim (hodd_fail n hlo hodd hadm)
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact hasAdmissible_even_le_854 (by omega) (by omega) ⟨423, by omega⟩
      · exact hasAdmissible_even_le_854 (by omega) (by omega) ⟨424, by omega⟩
      · exact hasAdmissible_even_le_854 (by omega) (by omega) ⟨425, by omega⟩
      · exact hasAdmissible_even_le_854 (by omega) (by omega) ⟨426, by omega⟩
      · exact hasAdmissible_even_le_854 (by omega) (by omega) ⟨427, by omega⟩
  have hq_props : ∀ q : ℕ, IsSecondThreshold q →
      Odd q ∧ 855 ≤ q ∧ (q = 855 ↔ ¬ HasAdmissible 856) := by
    intro q hq
    rcases hq with ⟨⟨hq1, hq_all⟩, hq_min⟩
    have hq_ge : 855 ≤ q := by
      by_contra hlt
      exact hq_all 854 (by omega) ⟨by omega, witness854, isAdmissible_witness854⟩
    have hq_odd : Odd q := by
      rcases Nat.even_or_odd q with ⟨k, rfl⟩ | hodd
      · exfalso
        have hpred_mem : k + k - 1 ∈ {m : ℕ | 1 ≤ m ∧ ∀ n : ℕ, m ≤ n → ¬ HasAdmissible n} := by
          refine ⟨by omega, ?_⟩
          intro n hn
          by_cases hnq : k + k ≤ n
          · exact hq_all n hnq
          · have hneq : n = k + k - 1 := by omega
            subst hneq
            exact hodd_fail (k + k - 1) (by omega) ⟨k - 1, by omega⟩
        have hle := hq_min hpred_mem
        omega
      · exact hodd
    have hq_iff : q = 855 ↔ ¬ HasAdmissible 856 := by
      constructor
      · intro heq
        subst heq
        exact hq_all 856 (by omega)
      · intro hno856
        have h855_mem : 855 ∈ {m : ℕ | 1 ≤ m ∧ ∀ n : ℕ, m ≤ n → ¬ HasAdmissible n} := by
          refine ⟨by omega, ?_⟩
          intro n hn
          rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
          · exact not_hasAdmissible_of_ge_of_parity (by omega) (by omega) (by omega) hno856
          · exact hodd_fail n (by omega) hodd
        have hle : q ≤ 855 := hq_min h855_mem
        omega
    exact ⟨hq_odd, hq_ge, hq_iff⟩
  exact ⟨hno845, hfirst, hodd_iff,
         fun _ h2 hle heven => hasAdmissible_even_le_854 h2 hle heven,
         hinterval, existsUnique_isSecondThreshold, hq_props⟩

end PalindromicVDW.Paper
