module

public import Kourovka1994.Instance
public import Kourovka1994.NonConj
public import Kourovka1994.RankOne

@[expose] public section

/-!
# Kourovka Notebook 19.94: the answer is no, in every rank `n ≥ 2`
-/

namespace Kourovka1994

universe u

/-- In every rank `n ≥ 2` there are two elements with the same distribution on all finite
metabelian groups such that no endomorphism (in particular no automorphism) sends the first to
the second. -/
theorem exists_same_not_endomorphic {n : ℕ} (hn : 2 ≤ n) :
    ∃ g₁ g₂ : FreeMetabelianGroup n, SameDistribution.{u} g₁ g₂ ∧
      ¬ ∃ φ : FreeMetabelianGroup n →* FreeMetabelianGroup n, φ g₁ = g₂ := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  exact ⟨word 1 (gen ⟨0, by omega⟩) (gen ⟨1, by omega⟩),
    word 2 (gen ⟨0, by omega⟩) (gen ⟨1, by omega⟩), sameDistribution_words h01,
    fun ⟨φ, h⟩ => no_endomorphism h01 φ h⟩

/-- **Kourovka Notebook 19.94.** For the free metabelian group of rank `n`, "two elements have
the same distribution if and only if they are conjugate by some automorphism" holds exactly when
`n ≤ 1`. -/
theorem kourovka_19_94 (n : ℕ) :
    (∀ g₁ g₂ : FreeMetabelianGroup n, SameDistribution.{u} g₁ g₂ ↔
      ∃ φ : FreeMetabelianGroup n ≃* FreeMetabelianGroup n, φ g₁ = g₂) ↔ n ≤ 1 := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨g₁, g₂, h1, h2⟩ := exists_same_not_endomorphic.{u} (n := n) (by omega)
    obtain ⟨φ, hφ⟩ := (h g₁ g₂).1 h1
    exact h2 ⟨φ.toMonoidHom, hφ⟩
  · intro hn g₁ g₂
    refine ⟨fun h => ?_, fun ⟨φ, h⟩ => sameDistribution_of_automorphic φ h⟩
    interval_cases n
    · have := rank_zero_subsingleton
      exact ⟨MulEquiv.refl _, Subsingleton.elim _ _⟩
    · exact automorphic_of_same_rank_one h

/-- The explicit pair of Ionin and Semidetnov (arXiv:2608.29219v1, Answer 2.2) in rank two. -/
theorem ionin_semidetnov_pair :
    let x : FreeMetabelianGroup 2 := gen 0
    let y : FreeMetabelianGroup 2 := gen 1
    let c := x⁻¹ * y⁻¹ * x * y
    let conj := fun a z : FreeMetabelianGroup 2 => z⁻¹ * a * z
    let g₁ := conj c (x ^ 2 * y ^ 7) * (conj c x)⁻¹ * (conj c (x * y ^ 7))⁻¹ * c
    let g₂ := conj c (x ^ 3 * y ^ 7) * (conj c x)⁻¹ * (conj c (x ^ 2 * y ^ 7))⁻¹ * c
    SameDistribution.{u} g₁ g₂ ∧
      ¬ ∃ φ : FreeMetabelianGroup 2 ≃* FreeMetabelianGroup 2, φ g₁ = g₂ := by
  intro x y c conj g₁ g₂
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have e1 : g₁ = word 1 x y := by simp only [g₁, conj, c, word, pow_one]
  have e2 : g₂ = word 2 x y := rfl
  rw [e1, e2]
  exact ⟨sameDistribution_words h01, fun ⟨φ, h⟩ => no_endomorphism h01 φ.toMonoidHom h⟩

end Kourovka1994
