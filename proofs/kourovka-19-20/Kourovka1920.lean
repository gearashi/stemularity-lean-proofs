module

public import K1920.Endo
public import K1920.Subgroups

@[expose] public section

/-!
# Kourovka Notebook 19.20 (P. J. Cameron): the answer is no

*For a finite group `G`, let `End(G)` denote the semigroup of endomorphisms of `G`, and `PIso(G)` the
semigroup of partial isomorphisms of `G` (isomorphisms between subgroups of `G`). If `G` is abelian,
then `|End(G)| = |PIso(G)|`. Is the converse true?*

The example `K1920.Gr` is a group of order 512 and nilpotency class 2. It has
2,164,260,864 endomorphisms and as many partial isomorphisms.
-/

namespace Kourovka1920

open K1920

/-- A finite non-abelian group with as many endomorphisms as partial isomorphisms. -/
theorem example_counts :
    Nat.card Gr = 512 ∧ (∃ x y : Gr, x * y ≠ y * x) ∧
      Nat.card (Gr →* Gr) = 2164260864 ∧
      Nat.card (Σ H : Subgroup Gr, Σ K : Subgroup Gr, (H ≃* K)) = 2164260864 := by
  refine ⟨?_, ⟨⟨eA, 0⟩, ⟨eB, 0⟩, fun h => ?_⟩, card_end_Gr, card_piso_Gr⟩
  · have e : Gr ≃ X 5 × Zt :=
      { toFun := fun g => (g.v, g.z)
        invFun := fun p => ⟨p.1, p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, card_Zt, Nat.card_eq_fintype_card, X.card]; norm_num
  · apply lift_AB
    have h1 := congrArg E.z h
    simp only [E.mul_z, zero_add] at h1
    rw [h1]
    exact add_self' _

/-- The statement that the question asks about: equal counts force the group to be abelian. -/
def EndPartialIsoCountImpliesAbelian : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    Nat.card (G →* G) = Nat.card (Σ H : Subgroup G, Σ K : Subgroup G, (H ≃* K)) →
      ∀ x y : G, x * y = y * x

/-- The answer to Kourovka 19.20 is no. -/
theorem kourovka_19_20 : ¬ EndPartialIsoCountImpliesAbelian := by
  intro h
  obtain ⟨-, ⟨x, y, hxy⟩, h1, h2⟩ := example_counts
  exact hxy (h Gr (h1.trans h2.symm) x y)

end Kourovka1920
