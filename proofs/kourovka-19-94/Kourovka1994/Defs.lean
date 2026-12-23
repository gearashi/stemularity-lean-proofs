module

public import Mathlib

@[expose] public section

/-!
# Kourovka Notebook 19.94 (E. I. Timoshenko): definitions

"By definition two elements `g₁` and `g₂` of a free metabelian group `F` with basis
`{x₁, …, xₙ}` have the same distribution if the equations `g₁(x₁,…,xₙ) = g` and
`g₂(x₁,…,xₙ) = g` have the same number of solutions in any finite metabelian group `G` for
every `g ∈ G`. Is it true that elements `g₁` and `g₂` have the same distribution if and only
if they are conjugate by some automorphism of `F`?"
-/

namespace Kourovka1994

universe u

/-- A group is metabelian if its second derived subgroup is trivial. -/
def IsMetabelian (G : Type*) [Group G] : Prop := Subgroup.derivedSeries G 2 = ⊥

/-- The free metabelian group of rank `n`: the free group modulo its second derived subgroup. -/
abbrev FreeMetabelianGroup (n : ℕ) : Type :=
  FreeGroup (Fin n) ⧸ Subgroup.derivedSeries (FreeGroup (Fin n)) 2

/-- The basis element `xᵢ`. -/
def gen {n : ℕ} (i : Fin n) : FreeMetabelianGroup n := QuotientGroup.mk (FreeGroup.of i)

theorem derivedSeries_le_ker {n : ℕ} {G : Type*} [Group G] (hG : IsMetabelian G)
    (a : Fin n → G) :
    Subgroup.derivedSeries (FreeGroup (Fin n)) 2 ≤ (FreeGroup.lift a).ker := by
  intro w hw
  have h := Subgroup.map_derivedSeries_le_derivedSeries (FreeGroup.lift a) 2
    (Subgroup.mem_map_of_mem _ hw)
  rw [hG] at h
  exact h

/-- Substitution of a tuple `a` of elements of a metabelian group: `eval hG a w = w(a₁,…,aₙ)`. -/
def eval {n : ℕ} {G : Type*} [Group G] (hG : IsMetabelian G) (a : Fin n → G) :
    FreeMetabelianGroup n →* G :=
  QuotientGroup.lift _ (FreeGroup.lift a) (derivedSeries_le_ker hG a)

@[simp] theorem eval_gen {n : ℕ} {G : Type*} [Group G] (hG : IsMetabelian G) (a : Fin n → G)
    (i : Fin n) : eval hG a (gen i) = a i := by
  change FreeGroup.lift a (FreeGroup.of i) = a i
  exact FreeGroup.lift_apply_of

/-- The number of solutions of the equation `w(x₁,…,xₙ) = g` in `G`. -/
noncomputable def numSolutions {n : ℕ} {G : Type*} [Group G] (hG : IsMetabelian G)
    (w : FreeMetabelianGroup n) (g : G) : ℕ :=
  Nat.card {a : Fin n → G // eval hG a w = g}

/-- Two elements have the same distribution if for every finite metabelian group `G` and every
`g ∈ G` the equations `w₁ = g` and `w₂ = g` have the same number of solutions in `G`. -/
def SameDistribution {n : ℕ} (w₁ w₂ : FreeMetabelianGroup n) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (hG : IsMetabelian G) (g : G),
    numSolutions hG w₁ g = numSolutions hG w₂ g

/-- Two homomorphisms from the free metabelian group agree if they agree on the basis. -/
theorem hom_ext {n : ℕ} {G : Type*} [Group G] {f g : FreeMetabelianGroup n →* G}
    (h : ∀ i, f (gen i) = g (gen i)) : f = g := by
  apply QuotientGroup.monoidHom_ext
  apply FreeGroup.ext_hom
  intro i
  exact h i

theorem isMetabelian_free (n : ℕ) : IsMetabelian (FreeMetabelianGroup n) := by
  have h := Subgroup.map_derivedSeries_eq (f := QuotientGroup.mk' (Subgroup.derivedSeries (FreeGroup (Fin n)) 2))
    (QuotientGroup.mk'_surjective _) 2
  rw [IsMetabelian, ← h, QuotientGroup.map_mk'_self]

/-- The word `c^{x^{k+1} y^7} (c^x)⁻¹ (c^{x^k y^7})⁻¹ c` with `c = [x,y] = x⁻¹y⁻¹xy` and
`c^z = z⁻¹ c z`. The paper's `g₁` is `word 1 x y` and its `g₂` is `word 2 x y`. -/
def word {G : Type*} [Group G] (k : ℕ) (x y : G) : G :=
  (x ^ (k + 1) * y ^ 7)⁻¹ * (x⁻¹ * y⁻¹ * x * y) * (x ^ (k + 1) * y ^ 7)
    * (x⁻¹ * (x⁻¹ * y⁻¹ * x * y) * x)⁻¹
    * ((x ^ k * y ^ 7)⁻¹ * (x⁻¹ * y⁻¹ * x * y) * (x ^ k * y ^ 7))⁻¹
    * (x⁻¹ * y⁻¹ * x * y)

theorem map_word {G H : Type*} [Group G] [Group H] (f : G →* H) (k : ℕ) (x y : G) :
    f (word k x y) = word k (f x) (f y) := by
  simp only [word, map_mul, map_inv, map_pow]

end Kourovka1994
