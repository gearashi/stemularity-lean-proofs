module

public import Mathlib

@[expose] public section

/-!
# The weak Pach–Tardos conjecture for acyclic 0-1 matrix patterns: statement

This file only states the result. The proofs are in `WeakPachTardos.lean`.

A *pattern* `P` is a fixed `s × t` matrix of zeros and ones. A larger 0-1 matrix `A` *contains* `P`
if some `s` rows and `t` columns of `A`, taken in their order, have a one wherever `P` has a one (the
other chosen entries are free). `Ex n P` is the largest number of ones in an `n × n` 0-1 matrix that
does not contain `P`. The pattern is *acyclic* if the bipartite graph whose vertices are the rows and
columns of `P`, and whose edges are the ones of `P`, has no cycle.

J. Pach and G. Tardos (Israel J. Math. 155, 2006) conjectured `Ex n P ≤ n (log n)^{O(1)}` for every
acyclic pattern. S. Pettie and G. Tardos (Combinatorica 45, 2025, no. 59) disproved that bound and
proposed the weaker `Ex n P ≤ n^{1 + o(1)}`. L. Gishboliner and X. Li (arXiv:2609.20726, 2026)
proved the weaker bound in the sharper form `n · 2^{O(√(log n))}`. The two theorems below are these two
bounds, for every acyclic pattern and with no other hypothesis.

The entries `0` and `1` are the Booleans `false` and `true`.
-/

namespace PachTardos
open Finset

/-- `A` contains the pattern `P`: some rows `f 1 < f 2 < ...` and columns `g 1 < g 2 < ...` of `A`
have a one wherever `P` has a one. -/
def Contains {m n s t : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin s) (Fin t) Bool) : Prop :=
  ∃ (f : Fin s → Fin m) (g : Fin t → Fin n), StrictMono f ∧ StrictMono g ∧
    ∀ i j, P i j = true → A (f i) (g j) = true

/-- The number of ones of a 0-1 matrix. -/
def weight {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  (univ.filter fun p : Fin m × Fin n => A p.1 p.2 = true).card

/-- The bipartite graph of a pattern: rows and columns are the vertices, ones are the edges. -/
def patternGraph {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool) : SimpleGraph (Fin s ⊕ Fin t) where
  Adj x y := match x, y with
    | .inl i, .inr j => P i j = true
    | .inr j, .inl i => P i j = true
    | _, _ => False
  symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩

/-- A pattern is acyclic when its bipartite graph has no cycle, that is, when it is a forest. -/
def IsAcyclicPattern {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool) : Prop := (patternGraph P).IsAcyclic

open Classical in
/-- `Ex n P` is the largest number of ones in an `n × n` 0-1 matrix that does not contain `P`. It is
the maximum of `weight` over the finite set of these matrices. If no `n × n` matrix avoids `P` (this
happens only when `P` has no ones and fits into an `n × n` matrix), the value is `0`. -/
noncomputable def Ex {s t : ℕ} (n : ℕ) (P : Matrix (Fin s) (Fin t) Bool) : ℕ :=
  (univ.filter fun A : Matrix (Fin n) (Fin n) Bool => ¬ Contains A P).sup weight

/-- **The weak Pach–Tardos conjecture.** For every acyclic pattern `P` there is a function `o` with
`o n → 0` such that `Ex n P ≤ n ^ (1 + o n)` for all `n ≥ 1`. -/
theorem weak_pach_tardos {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool) (hP : IsAcyclicPattern P) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, 1 ≤ n → (Ex n P : ℝ) ≤ (n:ℝ) ^ (1 + o n) := by
  sorry

/-- **The bound of Gishboliner and Li.** For every acyclic pattern `P` there is a constant `C`,
depending on `P` only, such that `Ex n P ≤ n · 2 ^ (C √(log₂ n))` for all `n ≥ 1`. This is stronger
than `weak_pach_tardos`. It is not the bound `n (log n)^{O(1)}` of the original conjecture of Pach and
Tardos, which is false. -/
theorem ex_le_mul_two_rpow_sqrt_logb {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool)
    (hP : IsAcyclicPattern P) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (Ex n P : ℝ) ≤ n * (2:ℝ) ^ (C * √(Real.logb 2 n)) := by
  sorry

end PachTardos
