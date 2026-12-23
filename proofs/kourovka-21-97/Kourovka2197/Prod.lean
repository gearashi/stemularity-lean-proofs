module

public import Mathlib

@[expose] public section

/-!
# Kourovka 21.97, part 1: the ratio `|Aut G| / |G|` and direct products
-/

namespace Kourovka2197

/-- The ratio `|Aut G| / |G|`. -/
noncomputable def autRatio (G : Type*) [Group G] : ℚ :=
  (Nat.card (MulAut G) : ℚ) / Nat.card G

section Prod

variable {H B : Type*} [Group H] [Group B]

/-- If every automorphism of `H × B` maps `H × 1` into itself and `1 × B` into itself, then
`|Aut (H × B)| = |Aut H| * |Aut B|`. -/
theorem card_mulAut_prod
    (h1 : ∀ (θ : MulAut (H × B)) (b : B), (θ (1, b)).1 = 1)
    (h2 : ∀ (θ : MulAut (H × B)) (h : H), (θ (h, 1)).2 = 1) :
    Nat.card (MulAut (H × B)) = Nat.card (MulAut H) * Nat.card (MulAut B) := by
  rw [← Nat.card_prod]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun q : MulAut H × MulAut B => (MulEquiv.prodCongr q.1 q.2 : MulAut (H × B))) ⟨?_, ?_⟩)
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hq
    have key : ∀ x : H × B, (MulEquiv.prodCongr a b) x = (MulEquiv.prodCongr a' b') x :=
      fun x => DFunLike.congr_fun hq x
    refine Prod.ext (MulEquiv.ext fun x => ?_) (MulEquiv.ext fun x => ?_)
    · exact congrArg Prod.fst (key (x, 1))
    · exact congrArg Prod.snd (key (1, x))
  · intro θ
    have e1 : ∀ h, θ (h, 1) = ((θ (h, 1)).1, 1) := fun h => Prod.ext rfl (h2 θ h)
    have e2 : ∀ b, θ (1, b) = (1, (θ (1, b)).2) := fun b => Prod.ext (h1 θ b) rfl
    have i1 : ∀ h, θ.symm (h, 1) = ((θ.symm (h, 1)).1, 1) :=
      fun h => Prod.ext rfl (h2 (θ.symm : MulAut (H × B)) h)
    have i2 : ∀ b, θ.symm (1, b) = (1, (θ.symm (1, b)).2) :=
      fun b => Prod.ext (h1 (θ.symm : MulAut (H × B)) b) rfl
    let α : MulAut H :=
      { toFun := fun h => (θ (h, 1)).1
        invFun := fun h => (θ.symm (h, 1)).1
        left_inv := fun h => by
          have := θ.symm_apply_apply (h, 1)
          rw [e1] at this
          exact congrArg Prod.fst this
        right_inv := fun h => by
          have := θ.apply_symm_apply (h, 1)
          rw [i1] at this
          exact congrArg Prod.fst this
        map_mul' := fun x y => by
          have : ((x * y, 1) : H × B) = (x, 1) * (y, 1) := by simp
          rw [this, map_mul]; rfl }
    let β : MulAut B :=
      { toFun := fun b => (θ (1, b)).2
        invFun := fun b => (θ.symm (1, b)).2
        left_inv := fun b => by
          have := θ.symm_apply_apply (1, b)
          rw [e2] at this
          exact congrArg Prod.snd this
        right_inv := fun b => by
          have := θ.apply_symm_apply (1, b)
          rw [i2] at this
          exact congrArg Prod.snd this
        map_mul' := fun x y => by
          have : ((1, x * y) : H × B) = (1, x) * (1, y) := by simp
          rw [this, map_mul]; rfl }
    refine ⟨(α, β), MulEquiv.ext fun x => ?_⟩
    obtain ⟨h, b⟩ := x
    have hx : ((h, b) : H × B) = (h, 1) * (1, b) := by simp
    change ((θ (h, 1)).1, (θ (1, b)).2) = θ (h, b)
    rw [hx, map_mul, e1 h, e2 b]
    simp

end Prod

end Kourovka2197
