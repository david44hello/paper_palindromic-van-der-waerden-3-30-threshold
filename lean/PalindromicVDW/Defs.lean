-- Copyright (C) Dave Goel 2026--now. See LICENSE.
-- Author: Dave Goel
module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Bounds.Defs

/-!
# Definitions for Palindromic van der Waerden Colorings (3, 30)

All definitions used by the compared theorems in `PalindromicVDW.Paper` and
`RegistryChallenge.lean`. Indexing convention: `i : Fin n` encodes the 1-based position
`i.val + 1` in `[n] = {1, ..., n}`, so reflection `k ↦ n + 1 - k` pairs indices `i, j : Fin n`
satisfying `i.val + j.val + 1 = n`.
-/

@[expose] public section

namespace PalindromicVDW

/-- Red–blue color palette for `[n] = {1, ..., n}`. -/
inductive Color : Type
  | red
  | blue
  deriving DecidableEq, Repr

/-- A red–blue coloring of `[n] = {1, ..., n}` (`i : Fin n` encodes 1-based position `i.val + 1`). -/
abbrev Coloring (n : ℕ) : Type := Fin n → Color

/-- A coloring obeys reflection symmetry if positions `i, j : Fin n` with `i.val + j.val + 1 = n`
    (equivalently 1-based `I + J = n + 1`) receive the same color. -/
def IsPalindromic {n : ℕ} (w : Coloring n) : Prop :=
  ∀ (i j : Fin n), i.val + j.val + 1 = n → w i = w j

/-- A coloring contains a monochromatic red three-term arithmetic progression `a, a + d, a + 2d`
    with positive step `d ≥ 1`. -/
def HasRedAP3 {n : ℕ} (w : Coloring n) : Prop :=
  ∃ (a d : ℕ), 1 ≤ d ∧
    ∃ (h0 : a < n) (h1 : a + d < n) (h2 : a + 2 * d < n),
      w ⟨a, h0⟩ = Color.red ∧ w ⟨a + d, h1⟩ = Color.red ∧ w ⟨a + 2 * d, h2⟩ = Color.red

/-- A coloring contains a monochromatic blue thirty-term arithmetic progression `a + j*d`
    (`0 ≤ j < 30`) with positive step `d ≥ 1`. -/
def HasBlueAP30 {n : ℕ} (w : Coloring n) : Prop :=
  ∃ (a d : ℕ), 1 ≤ d ∧ a + 29 * d < n ∧
    ∀ (j : ℕ), j < 30 → ∀ (h : a + j * d < n), w ⟨a + j * d, h⟩ = Color.blue

/-- A coloring of `[n]` is admissible for `(3, 30)` if it obeys reflection symmetry and contains
    neither a red three-term arithmetic progression nor a blue thirty-term arithmetic progression
    (Section 1). -/
def IsAdmissible (n : ℕ) (w : Coloring n) : Prop :=
  IsPalindromic w ∧ ¬ HasRedAP3 w ∧ ¬ HasBlueAP30 w

/-- A positive length `n` is admissible if it admits an admissible palindromic `(3, 30)` coloring
    (Section 1). -/
def HasAdmissible (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ w : Coloring n, IsAdmissible n w

/-- The first coordinate `p` of `pdw(2; 3, 30)`: the greatest nonnegative integer for which every
    positive length through `p` is admissible (Section 1). -/
def IsFirstThreshold (p : ℕ) : Prop :=
  IsGreatest {m : ℕ | ∀ n : ℕ, 1 ≤ n → n ≤ m → HasAdmissible n} p

/-- The second coordinate `q` of `pdw(2; 3, 30)`: the least positive integer for which every
    length from `q` onward is inadmissible (Section 1). -/
def IsSecondThreshold (q : ℕ) : Prop :=
  IsLeast {m : ℕ | 1 ≤ m ∧ ∀ n : ℕ, m ≤ n → ¬ HasAdmissible n} q

/-- Trimming one position from each end of a length-`n` coloring (intended for `n ≥ 3`; returns
    the empty coloring when `n ≤ 2`), yielding a coloring of length `n - 2` via `w'_j = w_{j+1}`
    (Lemma 2.1). -/
def trimColoring {n : ℕ} (w : Coloring n) : Coloring (n - 2) :=
  fun j => w ⟨j.val + 1, Nat.lt_of_succ_lt ((Nat.lt_sub_iff_add_lt (b := 2)).mp j.isLt)⟩

/-- Left-half red positions `S_{843}` (1-based, 36 entries in `{1, ..., 421}`) of the published
    length-843 certificate (Proposition 2.2). -/
def leftReds843 : List ℕ :=
  [30, 56, 57, 75, 85, 91, 92, 115, 123, 134, 144, 149,
   159, 160, 178, 192, 201, 230, 236, 247, 249, 260, 266, 275,
   295, 308, 333, 347, 352, 363, 366, 382, 392, 394, 395, 411]

/-- Left-half red positions `S_{854}` (1-based, 39 entries in `{1, ..., 427}`) of the published
    length-854 certificate (Proposition 2.2). -/
def leftReds854 : List ℕ :=
  [30, 32, 35, 37, 45, 50, 67, 86, 101, 123, 124, 132, 136,
   139, 153, 168, 173, 190, 194, 206, 231, 236, 247, 255, 281, 292,
   293, 298, 317, 318, 334, 346, 352, 354, 359, 363, 385, 404, 414]

/-- Palindromic coloring of `[n]` defined from a 1-based half-list `S`: position `k = i.val + 1`
    is red iff `k ∈ S` or `n + 1 - k = n - i.val ∈ S`, and blue otherwise (Proposition 2.2). -/
def coloringFromLeftReds (n : ℕ) (leftReds : List ℕ) : Coloring n :=
  fun i =>
    if (i.val + 1) ∈ leftReds ∨ (n - i.val) ∈ leftReds then Color.red else Color.blue

/-- Reflected length-843 coloring built from `S_{843}` (Proposition 2.2). -/
def witness843 : Coloring 843 := coloringFromLeftReds 843 leftReds843

/-- Reflected length-854 coloring built from `S_{854}` (Proposition 2.2). -/
def witness854 : Coloring 854 := coloringFromLeftReds 854 leftReds854

/-- Derived length-844 coloring obtained by deleting five positions from each end of `witness854`
    (Proof of Theorem 1.1). -/
def witness844 : Coloring 844 :=
  trimColoring (trimColoring (trimColoring (trimColoring (trimColoring witness854))))

/-- Number of red positions `|A_n|` in a length-`n` coloring. -/
def redCount {n : ℕ} (w : Coloring n) : ℕ :=
  ((List.finRange n).filter fun i => decide (w i = Color.red)).length

/-- A signed Boolean literal on variable `var : Fin n` (`pos = true` is `X_{var+1}`,
    `pos = false` is `¬ X_{var+1}`). -/
structure Lit (n : ℕ) where
  var : Fin n
  pos : Bool
  deriving DecidableEq, Repr

/-- Negation of a literal. -/
def Lit.neg {n : ℕ} (l : Lit n) : Lit n :=
  ⟨l.var, !l.pos⟩

/-- Evaluation of a literal under a truth assignment `τ : Fin n → Bool`. -/
def Lit.eval {n : ℕ} (τ : Fin n → Bool) (l : Lit n) : Bool :=
  if l.pos then τ l.var else !(τ l.var)

/-- A disjunctive clause of literals on `Fin n`. -/
abbrev Clause (n : ℕ) : Type := List (Lit n)

/-- A CNF formula on `Fin n` (conjunction of clauses). -/
abbrev CNF (n : ℕ) : Type := List (Clause n)

/-- Evaluation of a clause under a truth assignment `τ`. -/
def Clause.eval {n : ℕ} (τ : Fin n → Bool) (c : Clause n) : Bool :=
  c.any (Lit.eval τ)

/-- Satisfaction of a CNF formula by a truth assignment `τ`. -/
def CNF.Satisfies {n : ℕ} (τ : Fin n → Bool) (φ : CNF n) : Prop :=
  ∀ c ∈ φ, Clause.eval τ c = true

/-- Satisfiability of a CNF formula. -/
def CNF.Satisfiable {n : ℕ} (φ : CNF n) : Prop :=
  ∃ τ : Fin n → Bool, CNF.Satisfies τ φ

/-- Group 1 of `F` (reflection symmetry, Section 3): for each `0 ≤ i < ⌊n/2⌋`
    (1-based `1 ≤ I ≤ ⌊n/2⌋`), the two binary clauses `(¬ X_I ∨ X_{n+1-I})` and
    `(X_I ∨ ¬ X_{n+1-I})`. -/
def symClauses (n : ℕ) : CNF n :=
  (List.range (n / 2)).flatMap fun i =>
    if h1 : i < n then
      if h2 : n - 1 - i < n then
        [ [⟨⟨i, h1⟩, false⟩, ⟨⟨n - 1 - i, h2⟩, true⟩],
          [⟨⟨i, h1⟩, true⟩,  ⟨⟨n - 1 - i, h2⟩, false⟩] ]
      else []
    else []

/-- Group 2 of `F` (forbidden red three-term arithmetic progressions, Section 3): for each
    `d ∈ {1, ..., ⌊(n-1)/2⌋}` and `a ∈ {0, ..., n - 2d - 1}`, the clause
    `¬ X_{a+1} ∨ ¬ X_{a+d+1} ∨ ¬ X_{a+2d+1}`. -/
def redAP3Clauses (n : ℕ) : CNF n :=
  (List.range ((n - 1) / 2)).flatMap fun d0 =>
    let d := d0 + 1
    (List.range (n - 2 * d)).flatMap fun a =>
      if h0 : a < n then
        if h1 : a + d < n then
          if h2 : a + 2 * d < n then
            [[⟨⟨a, h0⟩, false⟩, ⟨⟨a + d, h1⟩, false⟩, ⟨⟨a + 2 * d, h2⟩, false⟩]]
          else []
        else []
      else []

/-- For `a + 29 * d < n`, the 30-literal positive clause `X_{a+1} ∨ X_{a+d+1} ∨ ... ∨ X_{a+29d+1}`
    forbidding a blue thirty-term arithmetic progression starting at 0-based `a` with step `d`. -/
def blueAP30Clause (n a d : ℕ) : Clause n :=
  (List.range 30).flatMap fun j =>
    if h : a + j * d < n then [⟨⟨a + j * d, h⟩, true⟩] else []

/-- Group 3 of `F` (forbidden blue thirty-term arithmetic progressions, Section 3): for each
    `d ∈ {1, ..., ⌊(n-1)/29⌋}` and `a ∈ {0, ..., n - 29d - 1}`, the 30-literal positive clause
    `X_{a+1} ∨ X_{a+d+1} ∨ ... ∨ X_{a+29d+1}`. -/
def blueAP30Clauses (n : ℕ) : CNF n :=
  (List.range ((n - 1) / 29)).flatMap fun d0 =>
    let d := d0 + 1
    (List.range (n - 29 * d)).flatMap fun a =>
      if a + 29 * d < n then [blueAP30Clause n a d] else []

/-- Exact Boolean CNF formula `F` encoding admissible palindromic `(3, 30)` colorings of `[n]`
    (Section 3; for `n = 845`, `844 + 178,084 + 11,890 = 190,818` clauses, no center clause). -/
def phiCNF (n : ℕ) : CNF n :=
  symClauses n ++ redAP3Clauses n ++ blueAP30Clauses n

/-- Positive literal `X_{423}` (0-based index `422`) for the center position of length 845. -/
def centerLit845 : Lit 845 :=
  ⟨(422 : Fin 845), true⟩

/-- Appending a case's fixed position assignments as unit clauses to a CNF formula `φ`. -/
def CNF.withCase {n : ℕ} (φ : CNF n) (cs : List (Lit n)) : CNF n :=
  φ ++ cs.map fun l => [l]

/-- A partial assignment specifying colors at a list of positions (Section 3, Computational check). -/
abbrev Case (n : ℕ) : Type := List (Lit n)

/-- A case specifies distinct positions when its literal variables have no duplicates. -/
def Case.NoDupVars {n : ℕ} (C : Case n) : Prop :=
  (C.map Lit.var).Nodup

/-- A truth assignment `τ : Fin n → Bool` belongs to a case `C` iff it agrees with every literal
    fixed in `C`. -/
def Case.Sat {n : ℕ} (τ : Fin n → Bool) (C : Case n) : Prop :=
  ∀ l ∈ C, Lit.eval τ l = true

/-- A child case preserves all conditions of a parent case. -/
def Case.Preserves {n : ℕ} (child parent : Case n) : Prop :=
  ∀ l ∈ parent, l ∈ child

/-- Two cases differ in the color they assign to a position fixed in both. -/
def Case.Conflicts {n : ℕ} (C₁ C₂ : Case n) : Prop :=
  ∃ l ∈ C₁, l.neg ∈ C₂

/-- Every pair of distinct cases in a list differs on a position fixed in both. -/
def Case.PairwiseConflict {n : ℕ} (cs : List (Case n)) : Prop :=
  cs.Pairwise Case.Conflicts

/-- Number of Boolean assignments matching a case specifying `b` distinct positions: `2^(n - b)`. -/
def Case.size {n : ℕ} (C : Case n) : ℕ :=
  2 ^ (n - C.length)

/-- Sum of assignment sizes across a list of cases. -/
def casesTotalSize {n : ℕ} (cs : List (Case n)) : ℕ :=
  (cs.map Case.size).sum

end PalindromicVDW
