-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Author: Dave Goel
module

public import PalindromicVDW.Defs

/-!
# End Deletion and Same-Parity Descent (Lemma 2.1)

Proves that deleting one position from each end of an admissible palindromic `(3, 30)` coloring
of length `n ≥ 3` yields an admissible palindromic `(3, 30)` coloring of length `n - 2`, together
with iterated same-parity descent and its contrapositive.
-/

@[expose] public section

namespace PalindromicVDW

/-- Lemma 2.1 (coloring form): trimming one position from each end preserves admissibility. -/
theorem isAdmissible_trimColoring {n : ℕ} (hn : 3 ≤ n) {w : Coloring n}
    (hw : IsAdmissible n w) : IsAdmissible (n - 2) (trimColoring w) := by
  rcases hw with ⟨hpal, hred, hblue⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hi : i.val + 1 < n := Nat.lt_of_succ_lt ((Nat.lt_sub_iff_add_lt (b := 2)).mp i.isLt)
    have hj : j.val + 1 < n := Nat.lt_of_succ_lt ((Nat.lt_sub_iff_add_lt (b := 2)).mp j.isLt)
    exact hpal ⟨i.val + 1, hi⟩ ⟨j.val + 1, hj⟩ (by dsimp; omega)
  · rintro ⟨a, d, hd, h0, h1, h2, hr0, hr1, hr2⟩
    apply hred
    refine ⟨a + 1, d, hd, by omega, by omega, by omega, ?_, ?_, ?_⟩
    · exact hr0
    · simpa [trimColoring, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr1
    · simpa [trimColoring, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr2
  · rintro ⟨a, d, hd, h29, hbl⟩
    apply hblue
    refine ⟨a + 1, d, hd, by omega, ?_⟩
    intro j hj hlt
    have hjd : j * d ≤ 29 * d := Nat.mul_le_mul_right d (by omega)
    have hlt' : a + j * d < n - 2 := by omega
    have hmem := hbl j hj hlt'
    simpa [trimColoring, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hmem

/-- Lemma 2.1 (length form): if `n ≥ 3` is admissible, then `n - 2` is admissible. -/
theorem hasAdmissible_sub_two {n : ℕ} (hn : 3 ≤ n) (hadm : HasAdmissible n) :
    HasAdmissible (n - 2) := by
  rcases hadm with ⟨_, w, hw⟩
  exact ⟨by omega, trimColoring w, isAdmissible_trimColoring hn hw⟩

/-- Iterating end deletion `k` times yields an admissible length `n - 2 * k`. -/
theorem hasAdmissible_sub_two_mul {n : ℕ} (k : ℕ) (hk : 2 * k + 1 ≤ n)
    (hn : HasAdmissible n) : HasAdmissible (n - 2 * k) := by
  induction k with
  | zero => simpa using hn
  | succ k ih =>
    have hk' : 2 * k + 1 ≤ n := by omega
    have hprev := ih hk'
    have hge3 : 3 ≤ n - 2 * k := by omega
    have hstep := hasAdmissible_sub_two hge3 hprev
    have heq : n - 2 * (k + 1) = (n - 2 * k) - 2 := by omega
    rwa [heq]

/-- Same-parity descent: if `n` is admissible, every positive `m ≤ n` with `m % 2 = n % 2`
    is admissible. -/
theorem hasAdmissible_of_le_of_parity {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hpar : m % 2 = n % 2) (hn : HasAdmissible n) : HasAdmissible m := by
  have hsub : n - 2 * ((n - m) / 2) = m := by omega
  have hk : 2 * ((n - m) / 2) + 1 ≤ n := by omega
  rw [← hsub]
  exact hasAdmissible_sub_two_mul ((n - m) / 2) hk hn

/-- Contrapositive of same-parity descent: if `n₀ ≥ 1` is inadmissible, then no `n ≥ n₀` with
    `n % 2 = n₀ % 2` is admissible. -/
theorem not_hasAdmissible_of_ge_of_parity {n₀ n : ℕ} (hn₀ : 1 ≤ n₀) (hle : n₀ ≤ n)
    (hpar : n % 2 = n₀ % 2) (hfail : ¬ HasAdmissible n₀) : ¬ HasAdmissible n := by
  intro hn
  exact hfail (hasAdmissible_of_le_of_parity hn₀ hle hpar.symm hn)

end PalindromicVDW
