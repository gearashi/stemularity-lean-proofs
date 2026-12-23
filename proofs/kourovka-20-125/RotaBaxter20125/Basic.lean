module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic.Group

@[expose] public section

/-!
# Kourovka Notebook, Problem 20.125: the question, and a way to build Rota–Baxter operators

The Notebook (21st issue, arXiv:1401.0300v51, p. 177) defines in Problem 20.124: "A Rota–Baxter
operator on a group `G` is a mapping `B : G → G` such that `B(g)B(h) = B(gB(g)hB(g)⁻¹)` for all
`g, h ∈ G`", and asks in Problem 20.125 (V. G. Bardakov): "Does there exist a non-abelian group `G`
and a Rota–Baxter operator `B : G → G` such that `B` is surjective but not injective?"
-/

open Function

namespace Kourovka20125

/-- The definition of Problem 20.124, with the product order used there. -/
def IsRotaBaxter {G : Type*} [Group G] (B : G → G) : Prop :=
  ∀ g h : G, B g * B h = B (g * B g * h * (B g)⁻¹)

/-- Problem 20.125, word for word. -/
def Question : Prop :=
  ∃ (G : Type) (_ : Group G) (B : G → G),
    (∃ a b : G, a * b ≠ b * a) ∧ IsRotaBaxter B ∧ Surjective B ∧ ¬ Injective B

/-- **Splitting lemma.** Let `α β : P → G` be such that the pairs `(α w, β w)` are closed under
multiplication and every element of `G` is `α w * (β w)⁻¹` for exactly one `w`. Then
`α w * (β w)⁻¹ ↦ β w` is a Rota–Baxter operator on `G`. -/
theorem exists_isRotaBaxter_of_splitting {G P : Type*} [Group G] (α β : P → G)
    (hmul : ∀ v w, ∃ u, α u = α v * α w ∧ β u = β v * β w)
    (hbij : Bijective fun w ↦ α w * (β w)⁻¹) :
    ∃ B : G → G, IsRotaBaxter B ∧ ∀ w, B (α w * (β w)⁻¹) = β w := by
  let e := Equiv.ofBijective _ hbij
  have he : ∀ w, e w = α w * (β w)⁻¹ := fun _ ↦ rfl
  have hB : ∀ w, β (e.symm (α w * (β w)⁻¹)) = β w := fun w ↦ by
    rw [← he, Equiv.symm_apply_apply]
  refine ⟨fun g ↦ β (e.symm g), fun g h ↦ ?_, hB⟩
  obtain ⟨v, rfl⟩ := e.surjective g
  obtain ⟨w, rfl⟩ := e.surjective h
  obtain ⟨u, hu₁, hu₂⟩ := hmul v w
  have key : e v * β v * e w * (β v)⁻¹ = α u * (β u)⁻¹ := by
    rw [he, he, hu₁, hu₂]; group
  simp only [Equiv.symm_apply_apply]
  rw [key, hB, hu₂]

/-- In the situation of the splitting lemma, `B` is onto if `β` is, and not injective if `β` is
not. -/
theorem exists_surjective_not_injective_of_splitting {G P : Type*} [Group G] (α β : P → G)
    (hmul : ∀ v w, ∃ u, α u = α v * α w ∧ β u = β v * β w)
    (hbij : Bijective fun w ↦ α w * (β w)⁻¹) (hsurj : Surjective β) (hinj : ¬ Injective β) :
    ∃ B : G → G, IsRotaBaxter B ∧ Surjective B ∧ ¬ Injective B := by
  obtain ⟨B, hB, hBw⟩ := exists_isRotaBaxter_of_splitting α β hmul hbij
  refine ⟨B, hB, fun y ↦ ?_, fun h ↦ hinj fun v w hvw ↦ ?_⟩
  · obtain ⟨w, rfl⟩ := hsurj y
    exact ⟨_, hBw w⟩
  · exact hbij.1 (h ((hBw v).trans (hvw.trans (hBw w).symm)))

end Kourovka20125
