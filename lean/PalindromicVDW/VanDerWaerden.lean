-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Author: Dave Goel
module

public import PalindromicVDW.Defs
import Mathlib.Combinatorics.HalesJewett
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

/-!
# Van der Waerden Finiteness and Existence of Thresholds `(p, q)` (Section 1)

Deduces finitary two-color Van der Waerden finiteness for `(3, 30)` directly from Mathlib's
Hales–Jewett theorem (`Combinatorics.Line.exists_mono_in_high_dimension`), proving unconditionally
that sufficiently large lengths are inadmissible and that both coordinates `p` and `q` of
`pdw(2; 3, 30)` exist and are unique.
-/

@[expose] public section

namespace PalindromicVDW

private instance : Finite Color :=
  Finite.of_equiv Bool
    { toFun := fun b => if b then Color.red else Color.blue
      invFun := fun c => match c with | Color.red => true | Color.blue => false
      left_inv := fun b => by cases b <;> rfl
      right_inv := fun c => by cases c <;> rfl }

/-- Finitary Van der Waerden bound for `(3, 30)`: there exists `N` such that every two-coloring
    of `[n]` with `n ≥ N` contains either a red 3-term AP or a blue 30-term AP, hence is
    inadmissible. -/
theorem exists_forall_not_hasAdmissible :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ¬ HasAdmissible n := by
  classical
  obtain ⟨ι, hfin, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension (Fin 30) Color
  let _ : Fintype ι := Fintype.ofFinite ι
  refine ⟨Fintype.card ι * 29 + 1, ?_⟩
  intro n hn ⟨_, w, _, hred, hblue⟩
  have hsum_lt : ∀ v : ι → Fin 30, (∑ i : ι, (v i).val) < n := by
    intro v
    have hle : (∑ i : ι, (v i).val) ≤ ∑ _i : ι, 29 :=
      Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (v i).isLt
    rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at hle
    omega
  let C : (ι → Fin 30) → Color := fun v => w ⟨∑ i : ι, (v i).val, hsum_lt v⟩
  obtain ⟨l, col, hmono⟩ := hHJ C
  let S_none : Finset ι := Finset.univ.filter fun i => l.idxFun i = none
  let S_some : Finset ι := Finset.univ.filter fun i => l.idxFun i ≠ none
  let a : ℕ := ∑ i ∈ S_some, ((l.idxFun i).getD (0 : Fin 30)).val
  let d : ℕ := S_none.card
  have hd_pos : 1 ≤ d := by
    rcases l.proper with ⟨i₀, hi₀⟩
    have hmem : i₀ ∈ S_none := by simp [S_none, hi₀]
    exact Finset.card_pos.mpr ⟨i₀, hmem⟩
  have hline_sum : ∀ j : Fin 30, (∑ i : ι, (l j i).val) = a + j.val * d := by
    intro j
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset ι))
      (p := fun i => l.idxFun i = none) (f := fun i => (l j i).val)).symm
    rw [hsplit]
    have hnone_sum : (∑ i ∈ S_none, (l j i).val) = j.val * d := by
      have hcongr : (∑ i ∈ S_none, (l j i).val) = ∑ _i ∈ S_none, j.val := by
        apply Finset.sum_congr rfl
        intro i hi
        have hEq : l.idxFun i = none := (Finset.mem_filter.mp hi).2
        simp [Combinatorics.Line.coe_apply, hEq]
      rw [hcongr, Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
    have hsome_sum : (∑ i ∈ S_some, (l j i).val) = a := by
      apply Finset.sum_congr rfl
      intro i hi
      have hne : l.idxFun i ≠ none := (Finset.mem_filter.mp hi).2
      cases hval : l.idxFun i with
      | none => exact absurd hval hne
      | some c => simp [Combinatorics.Line.coe_apply, hval]
    change (∑ i ∈ S_none, (l j i).val) + (∑ i ∈ S_some, (l j i).val) = a + j.val * d
    rw [hnone_sum, hsome_sum, Nat.add_comm]
  have hbound : a + 29 * d < n := by
    have hlt := hsum_lt (l ⟨29, by omega⟩)
    rwa [hline_sum ⟨29, by omega⟩] at hlt
  have hcolor : ∀ (j : ℕ) (hj : j < 30) (hlt : a + j * d < n),
      w ⟨a + j * d, hlt⟩ = col := by
    intro j hj hlt
    have hEq : w ⟨∑ i : ι, (l ⟨j, hj⟩ i).val, hsum_lt (l ⟨j, hj⟩)⟩ = col := hmono ⟨j, hj⟩
    have hidx : (⟨∑ i : ι, (l ⟨j, hj⟩ i).val, hsum_lt (l ⟨j, hj⟩)⟩ : Fin n) = ⟨a + j * d, hlt⟩ :=
      Fin.ext (hline_sum ⟨j, hj⟩)
    rwa [hidx] at hEq
  cases col with
  | red =>
    apply hred
    exact ⟨a, d, hd_pos, by omega, by omega, by omega,
      by simpa using hcolor 0 (by omega) (by omega),
      by simpa using hcolor 1 (by omega) (by omega),
      by simpa using hcolor 2 (by omega) (by omega)⟩
  | blue =>
    apply hblue
    exact ⟨a, d, hd_pos, hbound, fun j hj hlt => hcolor j hj hlt⟩

/-- Unconditional existence and uniqueness of the second coordinate `q` of `pdw(2; 3, 30)`. -/
theorem existsUnique_isSecondThreshold : ∃! q : ℕ, IsSecondThreshold q := by
  classical
  obtain ⟨N, hN⟩ := exists_forall_not_hasAdmissible
  have hex : ∃ m : ℕ, 1 ≤ m ∧ ∀ n : ℕ, m ≤ n → ¬ HasAdmissible n :=
    ⟨max 1 N, le_max_left 1 N, fun n hn => hN n (le_trans (le_max_right 1 N) hn)⟩
  let q := Nat.find hex
  have hq : IsSecondThreshold q := by
    refine ⟨Nat.find_spec hex, ?_⟩
    intro m hm
    exact Nat.find_min' hex hm
  exact ⟨q, hq, fun q' hq' => hq'.unique hq⟩

/-- Unconditional existence and uniqueness of the first coordinate `p` of `pdw(2; 3, 30)`. -/
theorem existsUnique_isFirstThreshold : ∃! p : ℕ, IsFirstThreshold p := by
  classical
  obtain ⟨N, hN⟩ := exists_forall_not_hasAdmissible
  have hfail_pos : ∃ m : ℕ, 1 ≤ m ∧ ¬ HasAdmissible m :=
    ⟨max 1 N, le_max_left 1 N, hN (max 1 N) (le_max_right 1 N)⟩
  let m₀ := Nat.find hfail_pos
  have hm₀_spec : 1 ≤ m₀ ∧ ¬ HasAdmissible m₀ := Nat.find_spec hfail_pos
  have hp : IsFirstThreshold (m₀ - 1) := by
    refine ⟨?_, ?_⟩
    · intro n h1 hle
      have hlt : n < m₀ := by omega
      by_contra hnot
      exact Nat.find_min hfail_pos hlt ⟨h1, hnot⟩
    · intro m hm
      by_contra hgt
      have hle : m₀ ≤ m := by omega
      exact hm₀_spec.2 (hm m₀ hm₀_spec.1 hle)
  exact ⟨m₀ - 1, hp, fun p' hp' => hp'.unique hp⟩

end PalindromicVDW
