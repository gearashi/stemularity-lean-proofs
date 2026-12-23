module

public import RotaBaxter20125.Basic
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Data.Fintype.Perm

@[expose] public section

/-!
# The example of van Doorn, Judin, Monticone and Morrison (arXiv:2607.17477v2, Theorem 5.1)

`G = S₃ × ℤ^ℕ` and `B(σ, f) = (σ⁻¹, f(· + 1))`, checked against the statement in `Basic.lean`
without using the authors' own Lean files.
-/

open Function

namespace Kourovka20125

/-- `S₃ × ℤ^ℕ`, written multiplicatively. -/
abbrev PaperGroup := Equiv.Perm (Fin 3) × (ℕ → Multiplicative ℤ)

/-- Inversion on `S₃`, left shift on the sequences. -/
def paperB (g : PaperGroup) : PaperGroup := (g.1⁻¹, fun n ↦ g.2 (n + 1))

/-- In the `S₃` coordinate the argument of `B` on the right-hand side is `h * g`. -/
theorem paper_argument_fst (g h : PaperGroup) :
    (g * paperB g * h * (paperB g)⁻¹).1 = h.1 * g.1 := by
  simp [paperB]

/-- In the sequence coordinate the argument of `B` on the right-hand side is `g + h`. -/
theorem paper_argument_snd (g h : PaperGroup) :
    (g * paperB g * h * (paperB g)⁻¹).2 = g.2 * h.2 := by
  simp only [Prod.snd_mul, Prod.snd_inv]
  rw [mul_right_comm, mul_inv_cancel_right]

theorem paperB_isRotaBaxter : IsRotaBaxter paperB := fun g h ↦ by
  refine Prod.ext ?_ ?_
  · change g.1⁻¹ * h.1⁻¹ = (g * paperB g * h * (paperB g)⁻¹).1⁻¹
    rw [paper_argument_fst, mul_inv_rev]
  · change _ = fun n ↦ (g * paperB g * h * (paperB g)⁻¹).2 (n + 1)
    rw [paper_argument_snd]; rfl

/-- For every first entry `c`, `(τ⁻¹, (c, f 0, f 1, …))` is a preimage of `(τ, f)`. -/
theorem paperB_lift (y : PaperGroup) (c : Multiplicative ℤ) :
    paperB (y.1⁻¹, fun n ↦ Nat.casesOn n c y.2) = y := by
  simp [paperB]

theorem paperB_surjective : Surjective paperB := fun y ↦ ⟨_, paperB_lift y 1⟩

theorem paperB_not_injective : ¬ Injective paperB := fun h ↦ by
  have := congrFun (congrArg Prod.snd (h ((paperB_lift 1 1).trans
    (paperB_lift 1 (Multiplicative.ofAdd 1)).symm))) 0
  exact absurd this (by decide)

theorem paper_not_comm : ∃ a b : PaperGroup, a * b ≠ b * a :=
  ⟨(Equiv.swap 0 1, 1), (Equiv.swap 0 2, 1), fun h ↦
    absurd (show Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 = Equiv.swap 0 2 * Equiv.swap 0 1 from
      congrArg Prod.fst h) (by decide)⟩

/-- **Problem 20.125 has a positive answer.** -/
theorem question_answered_yes : Question :=
  ⟨PaperGroup, inferInstance, paperB, paper_not_comm, paperB_isRotaBaxter, paperB_surjective,
    paperB_not_injective⟩

end Kourovka20125
