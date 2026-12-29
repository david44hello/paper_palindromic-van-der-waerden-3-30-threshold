-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Author: Dave Goel
module

public import PalindromicVDW.Defs
public import PalindromicVDW.Parity

/-!
# Kernel-Checked Lower Examples at Lengths 843, 854, and 844 (Proposition 2.2)

Verifies directly in Lean's kernel (using only Lean's standard axioms, with no trusted compiler
reduction) that the reflected half-lists `S_{843}` and `S_{854}` yield admissible palindromic
`(3, 30)` colorings of lengths 843 (72 red positions, blue center 422) and 854 (78 red positions),
that deleting five positions from each end of `witness854` yields an admissible coloring of
length 844, and hence that every positive odd length `≤ 843`, every positive even length `≤ 854`,
and every positive length `≤ 844` is admissible.
-/

@[expose] public section

namespace PalindromicVDW

/-- Every coloring defined by `coloringFromLeftReds` obeys reflection symmetry. -/
theorem isPalindromic_coloringFromLeftReds (n : ℕ) (leftReds : List ℕ) :
    IsPalindromic (coloringFromLeftReds n leftReds) := by
  intro i j hij
  simp only [coloringFromLeftReds]
  have h1 : j.val + 1 = n - i.val := by omega
  have h2 : n - j.val = i.val + 1 := by omega
  rw [h1, h2]
  by_cases ha : (i.val + 1) ∈ leftReds <;> by_cases hb : (n - i.val) ∈ leftReds <;> simp [ha, hb]

/-- All 0-based red positions corresponding to a 1-based half-list. -/
private def allReds0 (n : ℕ) (leftReds : List ℕ) : List ℕ :=
  (leftReds.map fun k => k - 1) ++ (leftReds.map fun k => n - k)

/-- Binary search tree over `ℕ` for fast kernel red 3-AP verification. -/
private inductive NatBST : Type
  | leaf : NatBST
  | node (val : ℕ) (left right : NatBST) : NatBST

private def NatBST.mem : NatBST → ℕ → Bool
  | .leaf, _ => false
  | .node v l r, x =>
    if x == v then true
    else if x < v then l.mem x
    else r.mem x

private def NatBST.build : ℕ → List ℕ → NatBST
  | 0, _ => .leaf
  | _, [] => .leaf
  | fuel + 1, xs =>
    let mid := xs.length / 2
    match xs.drop mid with
    | [] => .leaf
    | v :: hi => .node v (NatBST.build fuel (xs.take mid)) (NatBST.build fuel hi)

private def sortInsert (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: sortInsert x ys

private def insertionSort : List ℕ → List ℕ
  | [] => []
  | x :: xs => sortInsert x (insertionSort xs)

private def mkSortedReds (n : ℕ) (leftReds : List ℕ) : List ℕ :=
  insertionSort (allReds0 n leftReds)

private def mkRedBST (sorted : List ℕ) : NatBST :=
  NatBST.build (sorted.length + 1) sorted

private def isRedBool (n : ℕ) (leftReds : List ℕ) (x : ℕ) : Bool :=
  decide ((x + 1) ∈ leftReds ∨ (n - x) ∈ leftReds)

private theorem coloringFromLeftReds_eq_red_of_isRedBool {n : ℕ} {leftReds : List ℕ}
    {i : Fin n} (h : isRedBool n leftReds i.val = true) :
    coloringFromLeftReds n leftReds i = Color.red := by
  simp only [isRedBool, decide_eq_true_eq] at h
  simp [coloringFromLeftReds, h]

private theorem mem_allReds0_of_eq_red {n : ℕ} {leftReds : List ℕ}
    {i : Fin n} (h : coloringFromLeftReds n leftReds i = Color.red) :
    i.val ∈ allReds0 n leftReds := by
  simp only [coloringFromLeftReds] at h
  split at h
  · rename_i hor
    simp only [allReds0, List.mem_append, List.mem_map]
    rcases hor with hL | hR
    · left
      exact ⟨i.val + 1, hL, by omega⟩
    · right
      refine ⟨n - i.val, hR, ?_⟩
      have := i.isLt
      omega
  · cases h

private def noRedAP3Check (t : NatBST) (reds : List ℕ) : Bool :=
  reds.all fun x => reds.all fun y =>
    if x < y then !(t.mem (2 * y - x)) else true

private theorem noRedAP3_of_check {n : ℕ} {leftReds : List ℕ} (t : NatBST)
    (hcov : (allReds0 n leftReds).all t.mem = true)
    (hchk : noRedAP3Check t (allReds0 n leftReds) = true) :
    ¬ HasRedAP3 (coloringFromLeftReds n leftReds) := by
  rintro ⟨a, d, hd, h0, h1, h2, hr0, hr1, hr2⟩
  have ha : a ∈ allReds0 n leftReds := mem_allReds0_of_eq_red hr0
  have hb : a + d ∈ allReds0 n leftReds := mem_allReds0_of_eq_red hr1
  have hc : a + 2 * d ∈ allReds0 n leftReds := mem_allReds0_of_eq_red hr2
  have htc : t.mem (a + 2 * d) = true := List.all_eq_true.mp hcov (a + 2 * d) hc
  have h1' := List.all_eq_true.mp hchk a ha
  have h2' := List.all_eq_true.mp h1' (a + d) hb
  have hlt : a < a + d := by omega
  have heq : 2 * (a + d) - a = a + 2 * d := by omega
  simp only [hlt, ↓reduceIte, heq, htc, Bool.not_true, Bool.false_eq_true] at h2'

/-- Gap checker along a residue class: if `coversGaps30 limit prev qs = true`, then
    the red quotient indices `qs` leave no gap of 30 consecutive uncovered indices in
    `[prev, limit)`. -/
private def coversGaps30 (limit : ℕ) : ℕ → List ℕ → Bool
  | prev, [] => limit < prev + 30
  | prev, q :: qs => (q < prev + 30) && coversGaps30 limit (q + 1) qs

private theorem coversGaps30_sound {limit : ℕ} :
    ∀ (qs : List ℕ) (prev s : ℕ),
      coversGaps30 limit prev qs = true →
      prev ≤ s → s + 30 ≤ limit →
      ∃ q ∈ qs, s ≤ q ∧ q < s + 30
  | [], prev, s, h, hps, hlim => by
    simp only [coversGaps30, decide_eq_true_eq] at h
    omega
  | q :: rest, prev, s, h, hps, hlim => by
    simp only [coversGaps30, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨hq, hrest⟩
    by_cases hsq : s ≤ q
    · exact ⟨q, List.mem_cons_self, hsq, by omega⟩
    · rcases coversGaps30_sound rest (q + 1) s hrest (by omega) hlim with ⟨q', hq', h1, h2⟩
      exact ⟨q', List.mem_cons_of_mem _ hq', h1, h2⟩

private def checkStepGaps (sortedReds : List ℕ) (n d : ℕ) : Bool :=
  (List.range d).all fun r =>
    let limit := if r < n then (n - 1 - r) / d + 1 else 0
    let qs := (sortedReds.filter fun x => x % d == r).map (· / d)
    coversGaps30 limit 0 qs

private def checkAllStepsGaps (sortedReds : List ℕ) (n dMax : ℕ) : Bool :=
  (List.range dMax).all fun d0 => checkStepGaps sortedReds n (d0 + 1)

private theorem noBlueAP30_of_gaps {n dMax : ℕ} {leftReds sortedReds : List ℕ}
    (hmax : ∀ d : ℕ, 29 * d < n → d ≤ dMax)
    (hsound : sortedReds.all (isRedBool n leftReds) = true)
    (hchk : checkAllStepsGaps sortedReds n dMax = true) :
    ¬ HasBlueAP30 (coloringFromLeftReds n leftReds) := by
  rintro ⟨a, d, hd, h29, hbl⟩
  have hd_le : d ≤ dMax := hmax d (by omega)
  have hstep : checkStepGaps sortedReds n d = true := by
    have hmem := List.all_eq_true.mp hchk (d - 1) (List.mem_range.mpr (by omega))
    have heq : d - 1 + 1 = d := by omega
    simpa [heq] using hmem
  set r := a % d
  set s := a / d
  have hr_lt_d : r < d := Nat.mod_lt a (by omega)
  have ha_eq : r + s * d = a := by
    have := Nat.mod_add_div a d
    simpa [r, s, Nat.mul_comm] using this
  have hr_lt_n : r < n := by omega
  have hgap : coversGaps30 ((n - 1 - r) / d + 1) 0
      ((sortedReds.filter fun x => x % d == r).map (· / d)) = true := by
    have hmem := List.all_eq_true.mp hstep r (List.mem_range.mpr hr_lt_d)
    simpa [hr_lt_n] using hmem
  have hs_le : s + 29 ≤ (n - 1 - r) / d := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
    have hmul : (s + 29) * d = s * d + 29 * d := Nat.add_mul s 29 d
    omega
  have hlim : s + 30 ≤ (n - 1 - r) / d + 1 := by omega
  rcases coversGaps30_sound _ 0 s hgap (Nat.zero_le s) hlim with ⟨q, hq_mem, hsq, hq_lt⟩
  rw [List.mem_map] at hq_mem
  rcases hq_mem with ⟨x, hx_filt, hxq⟩
  rw [List.mem_filter] at hx_filt
  rcases hx_filt with ⟨hx_in, hx_mod⟩
  have hx_r : x % d = r := eq_of_beq hx_mod
  have hx_eq : x = r + q * d := by
    have := Nat.mod_add_div x d
    rw [hx_r, hxq, Nat.mul_comm] at this
    exact this.symm
  set j := q - s
  have hj_lt : j < 30 := by omega
  have hpos_eq : a + j * d = x := by
    have hmul : (s + j) * d = s * d + j * d := Nat.add_mul s j d
    have hq_eq : s + j = q := by omega
    rw [← ha_eq, hx_eq, ← hq_eq, hmul]
    omega
  have hlt_j : a + j * d < n := by
    have : j * d ≤ 29 * d := Nat.mul_le_mul_right d (by omega)
    omega
  have hred_x : isRedBool n leftReds x = true := List.all_eq_true.mp hsound x hx_in
  have hcol_red : coloringFromLeftReds n leftReds ⟨a + j * d, hlt_j⟩ = Color.red :=
    coloringFromLeftReds_eq_red_of_isRedBool (by simpa [hpos_eq] using hred_x)
  have hcol_blue := hbl j hj_lt hlt_j
  rw [hcol_red] at hcol_blue
  cases hcol_blue

/-! ### Fast symbolic `redCount` calculation -/

private theorem filter_length_eq_add {α : Type} (l : List α) (p q : α → Bool)
    (hdisj : ∀ x ∈ l, !(p x && q x) = true) :
    (l.filter fun x => p x || q x).length = (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hd := hdisj a List.mem_cons_self
    have ih' := ih (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))
    cases hp : p a <;> cases hq : q a
    · simp [hp, hq, ih']
    · simp [hp, hq, ih']; omega
    · simp [hp, hq, ih']; omega
    · simp [hp, hq] at hd

private theorem filter_range_beq_length (m a : ℕ) (ha : a < m) :
    ((List.range m).filter fun x => x == a).length = 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.length_append]
    by_cases h : a = m
    · subst h
      have hzero : ((List.range a).filter fun x => x == a).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro x hx
        rw [List.mem_range] at hx
        simp only [beq_iff_eq]
        omega
      simp [hzero]
    · have hlt : a < m := by omega
      have hne : (m == a) = false := beq_false_of_ne (Ne.symm h)
      simp [ih hlt, hne]

private theorem filter_range_mem_length (m : ℕ) :
    ∀ L : List ℕ, L.Nodup → (∀ x ∈ L, x < m) →
      ((List.range m).filter fun x => decide (x ∈ L)).length = L.length
  | [], _, _ => by simp
  | a :: t, hnd, hlt => by
    have ha_notin : a ∉ t := (List.nodup_cons.mp hnd).1
    have ht_nd : t.Nodup := (List.nodup_cons.mp hnd).2
    have ha_lt : a < m := hlt a List.mem_cons_self
    have ht_lt : ∀ x ∈ t, x < m := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
    have heq_f : ((List.range m).filter fun x => decide (x ∈ a :: t)) =
        (List.range m).filter fun x => (x == a) || decide (x ∈ t) := by
      congr 1; funext x
      by_cases hxa : x = a <;> by_cases hxt : x ∈ t <;> simp [hxa, hxt]
    rw [heq_f, filter_length_eq_add, filter_range_beq_length m a ha_lt,
      filter_range_mem_length m t ht_nd ht_lt]
    · simp; omega
    · intro x _
      by_cases hxa : x = a
      · subst hxa; simp [ha_notin]
      · simp [beq_false_of_ne hxa]

private theorem redCount_eq_allReds0_length {n : ℕ} {leftReds : List ℕ}
    (hnd : (allReds0 n leftReds).Nodup)
    (hbnd : ∀ k ∈ leftReds, 1 ≤ k ∧ k ≤ n) :
    redCount (coloringFromLeftReds n leftReds) = (allReds0 n leftReds).length := by
  have hlt : ∀ x ∈ allReds0 n leftReds, x < n := by
    intro x hx
    simp only [allReds0, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have := hbnd k hk; omega
    · have := hbnd k hk; omega
  have hiff : ∀ i : Fin n,
      decide (coloringFromLeftReds n leftReds i = Color.red) =
        decide (i.val ∈ allReds0 n leftReds) := by
    intro i
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · exact mem_allReds0_of_eq_red
    · intro hx
      simp only [allReds0, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
      · have := hbnd k hk
        have h1 : i.val + 1 = k := by omega
        simp [coloringFromLeftReds, h1, hk]
      · have := hbnd k hk
        have h2 : n - i.val = k := by omega
        simp [coloringFromLeftReds, h2, hk]
  have hlen_fin :
      redCount (coloringFromLeftReds n leftReds) =
        ((List.finRange n).map Fin.val |>.filter fun x => decide (x ∈ allReds0 n leftReds)).length := by
    unfold redCount
    rw [List.filter_map, List.length_map]
    congr 2
    funext i
    exact hiff i
  have hmap_fin : (List.finRange n).map Fin.val = List.range n :=
    List.ext_getElem (by simp) (fun i _ _ => by simp)
  rw [hlen_fin, hmap_fin]
  exact filter_range_mem_length n (allReds0 n leftReds) hnd hlt

/-! ### Kernel-checked verification for `witness843` -/

private def sortedReds843 : List ℕ := mkSortedReds 843 leftReds843
private def bst843 : NatBST := mkRedBST sortedReds843

private theorem bst843_cov : (allReds0 843 leftReds843).all bst843.mem = true := by decide
private theorem redAP3_843 : noRedAP3Check bst843 (allReds0 843 leftReds843) = true := by decide
private theorem sorted843_sound : sortedReds843.all (isRedBool 843 leftReds843) = true := by decide
private theorem blueAP30_843 : checkAllStepsGaps sortedReds843 843 29 = true := by decide

/-- The published length-843 coloring built from `S_{843}` is admissible for `(3, 30)`. -/
theorem isAdmissible_witness843 : IsAdmissible 843 witness843 :=
  ⟨isPalindromic_coloringFromLeftReds 843 leftReds843,
   noRedAP3_of_check bst843 bst843_cov redAP3_843,
   noBlueAP30_of_gaps (fun _ h => by omega) sorted843_sound blueAP30_843⟩

/-! ### Kernel-checked verification for `witness854` -/

private def sortedReds854 : List ℕ := mkSortedReds 854 leftReds854
private def bst854 : NatBST := mkRedBST sortedReds854

private theorem bst854_cov : (allReds0 854 leftReds854).all bst854.mem = true := by decide
private theorem redAP3_854 : noRedAP3Check bst854 (allReds0 854 leftReds854) = true := by decide
private theorem sorted854_sound : sortedReds854.all (isRedBool 854 leftReds854) = true := by decide
private theorem blueAP30_854 : checkAllStepsGaps sortedReds854 854 29 = true := by decide

/-- The published length-854 coloring built from `S_{854}` is admissible for `(3, 30)`. -/
theorem isAdmissible_witness854 : IsAdmissible 854 witness854 :=
  ⟨isPalindromic_coloringFromLeftReds 854 leftReds854,
   noRedAP3_of_check bst854 bst854_cov redAP3_854,
   noBlueAP30_of_gaps (fun _ h => by omega) sorted854_sound blueAP30_854⟩

/-- Deleting five positions from each end of `witness854` gives an admissible length-844 coloring. -/
theorem isAdmissible_witness844 : IsAdmissible 844 witness844 :=
  isAdmissible_trimColoring (by omega)
    (isAdmissible_trimColoring (by omega)
      (isAdmissible_trimColoring (by omega)
        (isAdmissible_trimColoring (by omega)
          (isAdmissible_trimColoring (by omega) isAdmissible_witness854))))

private theorem nodup_allReds0_843 : (allReds0 843 leftReds843).Nodup := by decide
private theorem bnd_leftReds843 : ∀ k ∈ leftReds843, 1 ≤ k ∧ k ≤ 843 := by decide
private theorem nodup_allReds0_854 : (allReds0 854 leftReds854).Nodup := by decide
private theorem bnd_leftReds854 : ∀ k ∈ leftReds854, 1 ≤ k ∧ k ≤ 854 := by decide

theorem witness843_meta :
    leftReds843.length = 36 ∧ redCount witness843 = 72 ∧
      witness843 (421 : Fin 843) = Color.blue := by
  refine ⟨by decide, ?_, by decide⟩
  rw [witness843, redCount_eq_allReds0_length nodup_allReds0_843 bnd_leftReds843]
  decide

theorem witness854_meta :
    leftReds854.length = 39 ∧ redCount witness854 = 78 := by
  refine ⟨by decide, ?_⟩
  rw [witness854, redCount_eq_allReds0_length nodup_allReds0_854 bnd_leftReds854]
  decide

/-- Every positive odd length `n ≤ 843` is admissible. -/
theorem hasAdmissible_odd_le_843 {n : ℕ} (h1 : 1 ≤ n) (hle : n ≤ 843) (hodd : Odd n) :
    HasAdmissible n := by
  rcases hodd with ⟨k, rfl⟩
  exact hasAdmissible_of_le_of_parity h1 hle (by omega) ⟨by omega, witness843, isAdmissible_witness843⟩

/-- Every positive even length `n ≤ 854` is admissible. -/
theorem hasAdmissible_even_le_854 {n : ℕ} (h2 : 2 ≤ n) (hle : n ≤ 854) (heven : Even n) :
    HasAdmissible n := by
  rcases heven with ⟨k, rfl⟩
  exact hasAdmissible_of_le_of_parity (by omega) hle (by omega) ⟨by omega, witness854, isAdmissible_witness854⟩

/-- Every positive length `1 ≤ n ≤ 844` is admissible. -/
theorem hasAdmissible_le_844 {n : ℕ} (h1 : 1 ≤ n) (hle : n ≤ 844) : HasAdmissible n := by
  rcases Nat.even_or_odd n with heven | hodd
  · rcases heven with ⟨k, rfl⟩
    have h2 : 2 ≤ k + k := by omega
    exact hasAdmissible_even_le_854 h2 (by omega) ⟨k, rfl⟩
  · have h843 : n ≤ 843 := by
      rcases hodd with ⟨k, rfl⟩
      omega
    exact hasAdmissible_odd_le_843 h1 h843 hodd

end PalindromicVDW
