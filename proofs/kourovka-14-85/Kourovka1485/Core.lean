module

public import Kourovka1485.FreeGroupRow

@[expose] public section

/-!
The core step: if images of primitive elements of the free group stay primitive under `φ`, then no
nonzero derivation is killed by `φ`. This is where finite rank is used.
-/

namespace Kourovka1485

open Function

/-- An element `σ (x_i)` with `σ` an automorphism. This is equivalent to `IsPrimitive`. -/
def IsAutPrimitive {ι : Type} (u : FreeMetabelian ι) : Prop :=
  ∃ (σ : FreeMetabelian ι ≃* FreeMetabelian ι) (i : ι), u = σ (gen i)

/-- For every character, some derivation takes the value `1` at a given primitive element. -/
theorem IsAutPrimitive.exists_der {ι : Type} {u : FreeMetabelian ι} (hu : IsAutPrimitive u)
    {k : Type*} [Field k] (χ : FreeMetabelian ι →* kˣ) :
    ∃ f : FreeMetabelian ι → k, IsDer χ f ∧ f u = 1 := by
  obtain ⟨σ, i, rfl⟩ := hu
  obtain ⟨h, hh, hv⟩ := IsDer.exists_freeMetabelian (χ.comp σ.toMonoidHom) (fun _ => (1 : k))
  refine ⟨h ∘ σ.symm, ?_, by simp [hv]⟩
  have := hh.comp σ.symm.toMonoidHom
  have hc : (χ.comp σ.toMonoidHom).comp σ.symm.toMonoidHom = χ :=
    MonoidHom.ext fun w => congrArg χ (σ.apply_symm_apply w)
  rwa [hc] at this

variable {ι : Type} [Fintype ι]

/-- **Core of the proof.** Finite rank is used here, in the passage from a nonzero column kernel to
a nonzero row kernel of a square matrix. -/
theorem der_eq_zero_of_comp_eq_zero (φ : FreeMetabelian ι →* FreeMetabelian ι)
    (hφ : ∀ (σ : FreeGroup ι ≃* FreeGroup ι) (i : ι),
      IsAutPrimitive (φ (proj ι (σ (FreeGroup.of i)))))
    {k : Type*} [Field k] [Finite k] (χ : FreeMetabelian ι →* kˣ)
    (hspan : AddSubgroup.closure
      (Set.range fun w : FreeGroup ι => ((χ (φ (proj ι w)) : kˣ) : k)) = ⊤)
    {f : FreeMetabelian ι → k} (hf : IsDer χ f) (hfφ : ∀ w, f (φ w) = 0) : ∀ w, f w = 0 := by
  classical
  by_contra hne
  push Not at hne
  -- the character on the free group, and a good basis for it
  let ψ : FreeGroup ι →* kˣ := χ.comp (φ.comp (proj ι))
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := kˣ)
  choose a ha using fun i => Subgroup.mem_zpowers_iff.1 (hg (ψ (FreeGroup.of i)))
  obtain ⟨τ, hτ⟩ := exists_good_basis g _ a ψ (fun i => (ha i).symm) rfl
  -- the derivations with a single value `1` on the generators
  choose D hD hDv using fun j : ι => IsDer.exists_freeMetabelian χ (Pi.single j (1 : k))
  have hexp : ∀ h : FreeMetabelian ι → k, IsDer χ h → ∀ w, h w = ∑ j, h (gen j) * D j w := by
    intro h hh w
    refine congrFun (IsDer.ext_freeMetabelian hh
      (IsDer.sum Finset.univ (fun j => h (gen j)) D hD) fun i => ?_) w
    simp [hDv, Pi.single_apply]
  -- the square matrix
  let P : Matrix ι ι k := fun i j => D j (φ (proj ι (τ (FreeGroup.of i))))
  have hPf : P.mulVec (fun j => f (gen j)) = 0 := by
    funext i
    have := hexp f hf (φ (proj ι (τ (FreeGroup.of i))))
    rw [hfφ] at this
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, P]
    rw [this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hf0 : (fun j => f (gen j)) ≠ 0 := by
    intro h0
    obtain ⟨w, hw⟩ := hne
    refine hw ?_
    rw [hexp f hf w]
    exact Finset.sum_eq_zero fun j _ => by rw [show f (gen j) = 0 from congrFun h0 j, zero_mul]
  obtain ⟨q, hq, hqP⟩ := Matrix.exists_vecMul_eq_zero_iff.2
    (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hf0, hPf⟩)
  -- `q` kills all derivations pulled back along `φ`
  have hrow : ∀ h : FreeMetabelian ι → k, IsDer χ h →
      ∑ i, q i * h (φ (proj ι (τ (FreeGroup.of i)))) = 0 := by
    intro h hh
    calc ∑ i, q i * h (φ (proj ι (τ (FreeGroup.of i))))
        = ∑ i, ∑ j, h (gen j) * (q i * P i j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hexp h hh, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [P]; ring
      _ = ∑ j, h (gen j) * ∑ i, q i * P i j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
      _ = 0 := Finset.sum_eq_zero fun j _ => by
          rw [show ∑ i, q i * P i j = 0 from congrFun hqP j, mul_zero]
  -- hence `q` is supported where the character is trivial
  let ψ' : FreeGroup ι →* kˣ := ψ.comp τ.toMonoidHom
  have hq1 : ∀ i, q i ≠ 0 → ψ' (FreeGroup.of i) = 1 := by
    intro i hi
    by_contra hi1
    have h0 := hrow _ (IsDer.character_sub_one χ)
    rw [Finset.sum_eq_single i] at h0
    · rcases mul_eq_zero.1 h0 with h | h
      · exact hi h
      · exact hi1 (Units.ext (sub_eq_zero.1 h))
    · intro l _ hl
      rcases hτ l i hl with h | h
      · have : χ (φ (proj ι (τ (FreeGroup.of l)))) = 1 := h
        rw [this]; simp
      · exact absurd h hi1
    · simp
  have hspan' : AddSubgroup.closure (Set.range fun w => ((ψ' w : kˣ) : k)) = ⊤ := by
    rw [← hspan]
    congr 1
    ext x
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨τ w, rfl⟩
    · rintro ⟨w, rfl⟩; exact ⟨τ.symm w, congrArg (fun z => ((ψ z : kˣ) : k)) (τ.apply_symm_apply w)⟩
  obtain ⟨σ, j, c, hσ⟩ := exists_primitive_of_row hspan' q hq hq1
  -- the primitive element `u = τ (σ x_j)` is sent to an element killed by all derivations
  obtain ⟨h, hh, hh1⟩ := (hφ (σ.trans τ) j).exists_der χ
  have hcomp : IsDer ψ' (h ∘ (φ.comp ((proj ι).comp τ.toMonoidHom))) := hh.comp _
  have := hσ _ hcomp
  have h2 := hrow h hh
  simp only [comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at this
  rw [h2, mul_zero] at this
  exact one_ne_zero (hh1.symm.trans this)

end Kourovka1485
