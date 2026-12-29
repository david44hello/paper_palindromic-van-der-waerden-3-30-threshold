-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Author: Dave Goel
module

public import PalindromicVDW.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Case-Partition Coverage and UNSAT Transfer Soundness (Section 3, Computational Check)

Formalizes the finite case-partition argument of Section 3:
- A case `C` specifying `b` distinct positions in `[n]` matches exactly `2^(n - b)` truth
  assignments in `Fin n → Bool`.
- If a list of child cases preserves a parent case's conditions, any two distinct children differ
  in the color assigned to a position fixed in both, and their sizes sum to the parent case's size,
  then the child cases partition the parent case's assignment set.
- Consequently, if a list of final cases covers all `2^n` assignments (pairwise conflicting with
  total size `2^n`) and each case formula `φ.withCase C` is unsatisfiable, then `φ` is
  unsatisfiable.
-/

@[expose] public section

namespace PalindromicVDW

private theorem eval_lit_neg {n : ℕ} (τ : Fin n → Bool) (l : Lit n) :
    Lit.eval τ l.neg = !(Lit.eval τ l) := by
  cases l with
  | mk v p => cases p <;> simp [Lit.neg, Lit.eval]

/-- The finite set of truth assignments matching a case `C`. -/
private noncomputable def caseSet {n : ℕ} (C : Case n) : Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter (fun τ => Case.Sat τ C)

private theorem mem_caseSet {n : ℕ} {C : Case n} {τ : Fin n → Bool} :
    τ ∈ caseSet C ↔ Case.Sat τ C := by
  classical
  simp [caseSet]

/-- Exact assignment count of a case fixing `b` distinct positions: `|caseSet C| = 2^(n - b)`. -/
private theorem card_caseSet {n : ℕ} :
    ∀ (C : Case n), C.NoDupVars → (caseSet C).card = C.size := by
  classical
  intro C
  induction C with
  | nil =>
    intro _
    have hEq : caseSet ([] : Case n) = Finset.univ := by
      ext τ
      simp [mem_caseSet, Case.Sat]
    rw [hEq, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rfl
  | cons l rest ih =>
    intro hnd
    have hnd_vars : l.var ∉ rest.map Lit.var ∧ (rest.map Lit.var).Nodup :=
      List.nodup_cons.mp hnd
    have hrest_card : (caseSet rest).card = 2 ^ (n - rest.length) := ih hnd_vars.2
    have hlen_le : (l :: rest).length ≤ n := by
      have h1 : ((l :: rest).map Lit.var).length ≤ Fintype.card (Fin n) :=
        List.Nodup.length_le_card hnd
      simpa [Fintype.card_fin] using h1
    let S := caseSet rest
    let S_pos := S.filter (fun τ => Lit.eval τ l = true)
    let S_neg := S.filter (fun τ => Lit.eval τ l = false)
    have hcons_eq : caseSet (l :: rest) = S_pos := by
      ext τ
      simp only [mem_caseSet, S_pos, S, Finset.mem_filter, Case.Sat, List.mem_cons]
      constructor
      · intro h
        exact ⟨fun l' hl' => h l' (Or.inr hl'), h l (Or.inl rfl)⟩
      · rintro ⟨hrest, hl⟩ l' (rfl | hl')
        · exact hl
        · exact hrest l' hl'
    have hpart : S_pos.card + S_neg.card = S.card := by
      have hdisj : Disjoint S_pos S_neg := by
        rw [Finset.disjoint_left]
        intro τ h1 h2
        simp only [S_pos, S_neg, Finset.mem_filter] at h1 h2
        rw [h1.2] at h2
        cases h2.2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext τ
      simp only [S_pos, S_neg, Finset.mem_union, Finset.mem_filter]
      cases Lit.eval τ l <;> simp
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun τ => Function.update τ l.var (!(τ l.var))
    have hflip_sat_rest : ∀ τ, Case.Sat τ rest → Case.Sat (flip τ) rest := by
      intro τ hτ l' hl'
      have hne : l'.var ≠ l.var := by
        intro heq
        apply hnd_vars.1
        rw [← heq]
        exact List.mem_map.mpr ⟨l', hl', rfl⟩
      have hupd : flip τ l'.var = τ l'.var := Function.update_of_ne hne _ τ
      have hprev := hτ l' hl'
      cases l' with
      | mk v p =>
        cases p <;> simpa [Lit.eval, hupd] using hprev
    have hflip_eval_l : ∀ τ, Lit.eval (flip τ) l = !(Lit.eval τ l) := by
      intro τ
      have hupd : flip τ l.var = !(τ l.var) := Function.update_self l.var (!(τ l.var)) τ
      cases l with
      | mk v p =>
        cases p <;> simp [Lit.eval, hupd]
    have hflip_inv : ∀ τ, flip (flip τ) = τ := by
      intro τ
      funext v
      by_cases hv : v = l.var
      · subst hv
        simp [flip]
      · simp [flip, Function.update_of_ne hv]
    have hcard_eq : S_pos.card = S_neg.card := by
      apply Finset.card_bij (fun τ _ => flip τ)
      · intro τ hτ
        simp only [S_pos, S_neg, S, Finset.mem_filter, mem_caseSet] at hτ ⊢
        exact ⟨hflip_sat_rest τ hτ.1, by rw [hflip_eval_l, hτ.2]; rfl⟩
      · intro τ₁ _ τ₂ _ heq
        have := congrArg flip heq
        rwa [hflip_inv, hflip_inv] at this
      · intro τ hτ
        refine ⟨flip τ, ?_, hflip_inv τ⟩
        simp only [S_pos, S_neg, S, Finset.mem_filter, mem_caseSet] at hτ ⊢
        exact ⟨hflip_sat_rest τ hτ.1, by rw [hflip_eval_l, hτ.2]; rfl⟩
    have hpow : 2 ^ (n - rest.length) = 2 * 2 ^ (n - (l :: rest).length) := by
      have hexp : n - rest.length = (n - (l :: rest).length) + 1 := by
        simp only [List.length_cons] at hlen_le ⊢
        omega
      rw [hexp, pow_succ']
    rw [hcons_eq, Case.size]
    have hScard : S.card = 2 * 2 ^ (n - (l :: rest).length) := by
      change (caseSet rest).card = 2 * 2 ^ (n - (l :: rest).length)
      rw [hrest_card, hpow]
    omega

private theorem conflicts_symm {n : ℕ} {C₁ C₂ : Case n} (h : Case.Conflicts C₁ C₂) :
    Case.Conflicts C₂ C₁ := by
  rcases h with ⟨l, hl1, hl2⟩
  refine ⟨l.neg, hl2, ?_⟩
  cases l with
  | mk v p => cases p <;> simpa [Lit.neg] using hl1

private theorem disjoint_caseSet_of_conflicts {n : ℕ} {C₁ C₂ : Case n}
    (h : Case.Conflicts C₁ C₂) : Disjoint (caseSet C₁) (caseSet C₂) := by
  classical
  rw [Finset.disjoint_left]
  intro τ h1 h2
  rw [mem_caseSet] at h1 h2
  rcases h with ⟨l, hl1, hl2⟩
  have he1 := h1 l hl1
  have he2 := h2 l.neg hl2
  rw [eval_lit_neg, he1] at he2
  simp at he2

private theorem pairwise_conflicts_get {n : ℕ} {cs : List (Case n)}
    (h : Case.PairwiseConflict cs) {i j : Fin cs.length} (hne : i ≠ j) :
    Case.Conflicts (cs.get i) (cs.get j) := by
  have hlt_or : i.val < j.val ∨ j.val < i.val := by
    have : i.val ≠ j.val := fun heq => hne (Fin.ext heq)
    omega
  rcases hlt_or with hlt | hlt
  · exact List.pairwise_iff_getElem.mp h i.val j.val i.isLt j.isLt hlt
  · exact conflicts_symm (List.pairwise_iff_getElem.mp h j.val i.val j.isLt i.isLt hlt)

private theorem sum_fin_get_eq_list_sum {α : Type} (l : List α) (f : α → ℕ) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    change (∑ i : Fin (t.length + 1), f ((a :: t).get i)) = (List.map f (a :: t)).sum
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
    rfl

/-- Section 3 case-division partition theorem: if child cases preserve a parent case's conditions,
    pairwise conflict on a shared fixed position, and their sizes sum to the parent's size, then
    they partition the parent case's assignment set. -/
theorem case_division_partition {n : ℕ} (parent : Case n) (children : List (Case n))
    (hparent : parent.NoDupVars)
    (hnd : ∀ C ∈ children, C.NoDupVars)
    (hpres : ∀ C ∈ children, C.Preserves parent)
    (hdisj : Case.PairwiseConflict children)
    (hsum : casesTotalSize children = parent.size) :
    ∀ τ : Fin n → Bool, Case.Sat τ parent →
      ∃! i : Fin children.length, Case.Sat τ (children.get i) := by
  classical
  let U : Finset (Fin n → Bool) := Finset.univ.biUnion fun i : Fin children.length => caseSet (children.get i)
  have hsub : U ⊆ caseSet parent := by
    intro τ hτ
    rw [Finset.mem_biUnion] at hτ
    rcases hτ with ⟨i, _, hi⟩
    rw [mem_caseSet] at hi ⊢
    intro l hl
    exact hi l (hpres (children.get i) (List.get_mem _ _) l hl)
  have hcardU : U.card = (caseSet parent).card := by
    rw [Finset.card_biUnion (fun i _ j _ hne => disjoint_caseSet_of_conflicts (pairwise_conflicts_get hdisj hne))]
    have hcongr : (∑ i : Fin children.length, (caseSet (children.get i)).card) =
        ∑ i : Fin children.length, (children.get i).size := by
      apply Finset.sum_congr rfl
      intro i _
      exact card_caseSet (children.get i) (hnd _ (List.get_mem _ _))
    rw [hcongr, sum_fin_get_eq_list_sum children Case.size]
    change casesTotalSize children = (caseSet parent).card
    rw [hsum, card_caseSet parent hparent]
  have hEq : U = caseSet parent :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcardU.symm)
  intro τ hτ
  have hmemU : τ ∈ U := by
    rw [hEq, mem_caseSet]
    exact hτ
  rw [Finset.mem_biUnion] at hmemU
  rcases hmemU with ⟨i, _, hi⟩
  refine ⟨i, mem_caseSet.mp hi, ?_⟩
  intro j hj
  by_contra hne
  have hd := disjoint_caseSet_of_conflicts (pairwise_conflicts_get hdisj hne)
  exact Finset.disjoint_left.mp hd (mem_caseSet.mpr hj) hi

/-- Section 3 full-coverage UNSAT transfer: if pairwise-conflicting cases with distinct fixed
    positions have total size `2^n` and every case contradicts `φ`, then `φ` is unsatisfiable. -/
theorem unsat_of_case_partition {n : ℕ} (φ : CNF n) (leaves : List (Case n))
    (hnd : ∀ C ∈ leaves, C.NoDupVars)
    (hdisj : Case.PairwiseConflict leaves)
    (hsum : casesTotalSize leaves = 2 ^ n)
    (hunsat : ∀ C ∈ leaves, ¬ CNF.Satisfiable (φ.withCase C)) :
    ¬ CNF.Satisfiable φ := by
  rintro ⟨τ, hsat⟩
  have hpart := case_division_partition ([] : Case n) leaves
    (by simp [Case.NoDupVars])
    hnd
    (fun _ _ l hl => by cases hl)
    hdisj
    (by simpa [Case.size] using hsum)
    τ
    (fun l hl => by cases hl)
  rcases hpart with ⟨i, hcase, _⟩
  apply hunsat (leaves.get i) (List.get_mem _ _)
  refine ⟨τ, ?_⟩
  intro c hc
  rw [CNF.withCase, List.mem_append] at hc
  rcases hc with hc | hc
  · exact hsat c hc
  · rw [List.mem_map] at hc
    rcases hc with ⟨l, hl, rfl⟩
    simp [Clause.eval, hcase l hl]

/-- Non-vacuity witness for case partitioning on length `n ≥ 1`: splitting on position `1`
    (`0 : Fin n`) produces two conflicting cases of size `2^(n - 1)` summing to `2^n`. -/
theorem exists_nontrivial_case_partition (n : ℕ) (hn : 1 ≤ n) :
    ∃ leaves : List (Case n),
      leaves.length = 2 ∧
      (∀ C ∈ leaves, C.NoDupVars) ∧
      Case.PairwiseConflict leaves ∧
      casesTotalSize leaves = 2 ^ n := by
  let v : Fin n := ⟨0, by omega⟩
  refine ⟨[[⟨v, true⟩], [⟨v, false⟩]], rfl, ?_, ?_, ?_⟩
  · intro C hC
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> simp [Case.NoDupVars]
  · exact List.pairwise_pair.mpr ⟨⟨v, true⟩, List.mem_cons_self, by simp [Lit.neg]⟩
  · simp only [casesTotalSize, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Case.size, List.length_singleton, Nat.add_zero]
    have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      have hexp : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ, Nat.mul_two]
    omega

end PalindromicVDW
