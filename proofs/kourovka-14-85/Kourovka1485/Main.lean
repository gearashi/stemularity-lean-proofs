module

public import Kourovka1485.Endomorphism

@[expose] public section

/-!
Kourovka Notebook, Problem 14.85: an endomorphism of a free metabelian group of finite rank that
sends every primitive element to a primitive element is an automorphism.

The affirmative answer is due to V. Ionin and A. Semidetnov (arXiv:2608.29219v1, Section 1). The proof
here keeps their idea of a finite-field specialization, but works with derivations instead of the Fox
Jacobian and does not use Bachmuth's theorem.

The file also shows that finite rank is needed (`infinite_rank_counterexample` and
`infinite_rank_counterexample_IA`).
-/

namespace Kourovka1485

open Function
open scoped commutatorElement

/-- The family `b` is a free basis of the free metabelian group on `κ`: every map from the index
set to a metabelian group extends in exactly one way to a homomorphism. -/
def IsFreeBasis {ι κ : Type} (b : ι → FreeMetabelian κ) : Prop :=
  ∀ (G : Type) [Group G], Subgroup.derivedSeries G 2 = ⊥ → ∀ g : ι → G,
    ∃! f : FreeMetabelian κ →* G, ∀ i, f (b i) = g i

/-- An element of a free metabelian group is primitive if it can be included in a basis
(Kourovka Notebook, Problem 14.84). -/
def IsPrimitive {κ : Type} (u : FreeMetabelian κ) : Prop :=
  ∃ (ι : Type) (b : ι → FreeMetabelian κ), IsFreeBasis b ∧ u ∈ Set.range b

/-- The standard generators form a free basis. -/
theorem isFreeBasis_gen (κ : Type) : IsFreeBasis (gen : κ → FreeMetabelian κ) := by
  intro G _ hG g
  exact ⟨lift hG g, lift_gen hG g, fun f hf => hom_ext fun i => by rw [hf, lift_gen]⟩

/-- Automorphisms take bases to bases. -/
theorem IsFreeBasis.map {ι κ : Type} {b : ι → FreeMetabelian κ} (hb : IsFreeBasis b)
    (σ : FreeMetabelian κ ≃* FreeMetabelian κ) : IsFreeBasis fun i => σ (b i) := by
  intro G _ hG g
  obtain ⟨f, hf, huniq⟩ := hb G hG g
  refine ⟨f.comp σ.symm.toMonoidHom, fun i => by simp [hf], fun f' hf' => ?_⟩
  have := huniq (f'.comp σ.toMonoidHom) hf'
  rw [← this]
  exact MonoidHom.ext fun w => congrArg f' (σ.apply_symm_apply w).symm

theorem IsAutPrimitive.isPrimitive {κ : Type} {u : FreeMetabelian κ} (hu : IsAutPrimitive u) :
    IsPrimitive u := by
  obtain ⟨σ, i, rfl⟩ := hu
  exact ⟨κ, fun i => σ (gen i), (isFreeBasis_gen κ).map σ, i, rfl⟩

/-- A basis of the free metabelian group of finite rank `r` has `r` elements. -/
theorem IsFreeBasis.equiv {ι κ : Type} [Finite κ] {b : ι → FreeMetabelian κ}
    (hb : IsFreeBasis b) : Nonempty (ι ≃ κ) := by
  classical
  let G := Multiplicative (ZMod 2)
  have hG : Subgroup.derivedSeries G 2 = ⊥ := by
    rw [eq_bot_iff]
    refine (Subgroup.derivedSeries_antitone G one_le_two).trans ?_
    rw [Subgroup.derivedSeries_one, commutator_def, Subgroup.commutator_le]
    intro x _ y _
    rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm, mul_comm]
  have hbij : ∀ {α : Type} {c : α → FreeMetabelian κ}, IsFreeBasis c →
      Bijective (fun (f : FreeMetabelian κ →* G) (i : α) => f (c i)) := by
    intro α c hc
    refine ⟨fun f f' h => ?_, fun g => ?_⟩
    · obtain ⟨_, _, hu⟩ := hc G hG (fun i => f (c i))
      rw [hu f fun _ => rfl, hu f' fun i => (congrFun h i).symm]
    · obtain ⟨f, hf, _⟩ := hc G hG g
      exact ⟨f, funext hf⟩
  let e : (ι → G) ≃ (κ → G) :=
    (Equiv.ofBijective _ (hbij hb)).symm.trans (Equiv.ofBijective _ (hbij (isFreeBasis_gen κ)))
  have : Finite (ι → G) := Finite.of_equiv _ e.symm
  let g : G := Multiplicative.ofAdd 1
  have hg : g ≠ 1 := by decide
  have : Finite ι := Finite.of_injective (fun i : ι => (Pi.mulSingle i g : ι → G)) (by
    intro i j hij
    by_contra hne
    have := congrFun hij i
    simp only [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne] at this
    exact hg this)
  have hcard := Nat.card_congr e
  have h2 : Nat.card G = 2 := by simp [G]
  rw [Nat.card_fun, Nat.card_fun, h2] at hcard
  exact Finite.card_eq.1 (Nat.pow_right_injective le_rfl hcard)

theorem IsPrimitive.isAutPrimitive {κ : Type} [Finite κ] {u : FreeMetabelian κ}
    (hu : IsPrimitive u) : IsAutPrimitive u := by
  obtain ⟨ι, b, hb, i, rfl⟩ := hu
  obtain ⟨e⟩ := hb.equiv
  have hM := derivedSeries_two_eq_bot κ
  let s : FreeMetabelian κ →* FreeMetabelian κ := lift hM fun j => b (e.symm j)
  have hs : ∀ j, s (gen j) = b (e.symm j) := lift_gen hM _
  obtain ⟨t, ht, -⟩ := hb _ hM fun i => gen (e i)
  have h1 : t.comp s = MonoidHom.id _ := hom_ext fun j => by simp [hs, ht]
  have h2 : s.comp t = MonoidHom.id _ := by
    obtain ⟨f, _, hu⟩ := hb _ hM b
    rw [hu (s.comp t) fun i => by simp [hs, ht], hu (MonoidHom.id _) fun i => rfl]
  exact ⟨MonoidHom.toMulEquiv s t h1 h2, e i, by simp [hs]⟩

/-- In finite rank, primitive elements are the images of the generators under automorphisms. -/
theorem isPrimitive_iff {κ : Type} [Finite κ] {u : FreeMetabelian κ} :
    IsPrimitive u ↔ ∃ (σ : FreeMetabelian κ ≃* FreeMetabelian κ) (i : κ), u = σ (gen i) :=
  ⟨IsPrimitive.isAutPrimitive, IsAutPrimitive.isPrimitive⟩

/-- An automorphism of the free group induces one of the free metabelian group. -/
theorem isAutPrimitive_proj {κ : Type} (σ : FreeGroup κ ≃* FreeGroup κ) (i : κ) :
    IsAutPrimitive (proj κ (σ (FreeGroup.of i))) := by
  have hM := derivedSeries_two_eq_bot κ
  have key : ∀ s t : FreeGroup κ ≃* FreeGroup κ, (∀ w, s (t w) = w) →
      (lift hM fun j => proj κ (s (FreeGroup.of j))).comp
        (lift hM fun j => proj κ (t (FreeGroup.of j))) = MonoidHom.id _ := by
    intro s t hst
    have hproj : ∀ (s : FreeGroup κ ≃* FreeGroup κ) w,
        lift hM (fun j => proj κ (s (FreeGroup.of j))) (proj κ w) = proj κ (s w) := by
      intro s w
      have : (lift hM fun j => proj κ (s (FreeGroup.of j))).comp (proj κ) =
          (proj κ).comp s.toMonoidHom :=
        FreeGroup.ext_hom _ _ fun j => lift_gen hM (fun j => proj κ (s (FreeGroup.of j))) j
      exact DFunLike.congr_fun this w
    refine hom_ext fun j => ?_
    rw [MonoidHom.comp_apply, lift_gen, hproj, hst]
    rfl
  exact ⟨MonoidHom.toMulEquiv _ _ (key σ.symm σ fun w => σ.symm_apply_apply w)
    (key σ σ.symm fun w => σ.apply_symm_apply w), i,
    (lift_gen hM (fun j => proj κ (σ (FreeGroup.of j))) i).symm⟩

/-- Stronger form: it is enough that images of primitive elements of the free group are sent to
primitive elements. -/
theorem bijective_of_tame_primitive {κ : Type} [Finite κ]
    (φ : FreeMetabelian κ →* FreeMetabelian κ)
    (h : ∀ (σ : FreeGroup κ ≃* FreeGroup κ) (i : κ),
      IsPrimitive (φ (QuotientGroup.mk (σ (FreeGroup.of i))))) : Bijective φ := by
  have := Fintype.ofFinite κ
  exact bijective_of_tame φ fun σ i => (h σ i).isAutPrimitive

/-- **Kourovka Notebook, Problem 14.85** (E. I. Timoshenko, V. Shpilrain).
Suppose that an endomorphism `φ` of a free metabelian group of rank `r` takes every primitive
element to a primitive one. Then `φ` is an automorphism. -/
theorem kourovka_14_85 (r : ℕ) (φ : FreeMetabelian (Fin r) →* FreeMetabelian (Fin r))
    (h : ∀ u, IsPrimitive u → IsPrimitive (φ u)) : Bijective φ :=
  bijective_of_tame_primitive φ fun σ i => h _ (isAutPrimitive_proj σ i).isPrimitive

/-- Finite rank is needed: the shift `x_i ↦ x_{i+1}` on the free metabelian group of countable
rank preserves primitive elements and is not surjective. -/
theorem infinite_rank_counterexample :
    ∃ φ : FreeMetabelian ℕ →* FreeMetabelian ℕ,
      (∀ u, IsPrimitive u → IsPrimitive (φ u)) ∧ ¬ Surjective φ := by
  have hM := derivedSeries_two_eq_bot ℕ
  let S : FreeMetabelian ℕ →* FreeMetabelian ℕ := lift hM fun i => gen (i + 1)
  have hS : ∀ i, S (gen i) = gen (i + 1) := lift_gen hM _
  refine ⟨S, ?_, ?_⟩
  · rintro _ ⟨ι, b, hb, i, rfl⟩
    refine ⟨Option ι, fun o => o.elim (gen 0) fun i => S (b i), ?_, some i, rfl⟩
    intro G _ hG g
    obtain ⟨α, hα, huniq⟩ := hb G hG fun i => g (some i)
    let β : FreeMetabelian ℕ →* G := lift hG fun n => n.casesOn (g none) fun m => α (gen m)
    have hβ0 : β (gen 0) = g none := lift_gen hG _ 0
    have hβS : β.comp S = α := hom_ext fun m => by
      rw [MonoidHom.comp_apply, hS]; exact lift_gen hG _ (m + 1)
    refine ⟨β, ?_, fun β' hβ' => ?_⟩
    · rintro (_ | i)
      · exact hβ0
      · exact (DFunLike.congr_fun hβS (b i)).trans (hα i)
    · have h1 : β'.comp S = α := huniq _ fun i => hβ' (some i)
      refine hom_ext fun n => ?_
      cases n with
      | zero => rw [hβ0]; exact hβ' none
      | succ m =>
        rw [← hS m]
        exact (DFunLike.congr_fun h1 (gen m)).trans (DFunLike.congr_fun hβS (gen m)).symm
  · intro hsurj
    -- the homomorphism that kills all generators except `x_0`
    let G := Multiplicative (ZMod 2)
    have hG : Subgroup.derivedSeries G 2 = ⊥ := by
      rw [eq_bot_iff]
      refine (Subgroup.derivedSeries_antitone G one_le_two).trans ?_
      rw [Subgroup.derivedSeries_one, commutator_def, Subgroup.commutator_le]
      intro x _ y _
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm, mul_comm]
    let g : G := Multiplicative.ofAdd 1
    have hg : g ≠ 1 := by decide
    let β : FreeMetabelian ℕ →* G := lift hG fun n => if n = 0 then g else 1
    have hβS : β.comp S = 1 := hom_ext fun m => by
      rw [MonoidHom.comp_apply, hS]
      exact (lift_gen hG _ (m + 1)).trans (by simp)
    obtain ⟨w, hw⟩ := hsurj (gen 0)
    have h1 : β (gen 0) = g := (lift_gen hG _ 0).trans (by simp)
    rw [← hw] at h1
    exact hg (h1.symm.trans (DFunLike.congr_fun hβS w))

/-- The endomorphism of the free group of countable rank with `x_0 ↦ x_0` and
`x_i ↦ x_i [x_{i+1}, x_0]` for `i ≥ 1`. -/
def stairs : FreeGroup ℕ →* FreeGroup ℕ :=
  FreeGroup.lift fun i => if i = 0 then FreeGroup.of 0
    else FreeGroup.of i * ⁅FreeGroup.of (i + 1), FreeGroup.of 0⁆

/-- `stairs` agrees with some automorphism of the free group on the first `N` generators. -/
theorem exists_partial (N : ℕ) : ∃ σ : FreeGroup ℕ ≃* FreeGroup ℕ,
    (∀ i ≤ N, σ (FreeGroup.of i) = stairs (FreeGroup.of i)) ∧
      ∀ i, N < i → σ (FreeGroup.of i) = FreeGroup.of i := by
  induction N with
  | zero =>
    refine ⟨MulEquiv.refl _, fun i hi => ?_, fun _ _ => rfl⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    simp [stairs]
  | succ N ih =>
    obtain ⟨σ, h1, h2⟩ := ih
    have hv : ⁅FreeGroup.of (N + 1 + 1), FreeGroup.of 0⁆ ∈ others (N + 1) := by
      have a := of_mem_others (ι := ℕ) (j := N + 1) (l := N + 1 + 1) (by omega)
      have b := of_mem_others (ι := ℕ) (j := N + 1) (l := 0) (by omega)
      exact mul_mem (mul_mem (mul_mem a b) (inv_mem a)) (inv_mem b)
    obtain ⟨τ, t1, t2⟩ := exists_transvection (N + 1) hv
    have h0 : σ (FreeGroup.of 0) = FreeGroup.of 0 := by
      rw [h1 0 (Nat.zero_le _)]; simp [stairs]
    refine ⟨τ.trans σ, fun i hi => ?_, fun i hi => ?_⟩
    · rcases Nat.lt_or_ge N i with h | h
      · obtain rfl : i = N + 1 := by omega
        rw [MulEquiv.trans_apply, t1, map_mul, map_commutatorElement, h0, h2 _ h,
          h2 _ (by omega)]
        simp [stairs]
      · rw [MulEquiv.trans_apply, t2 _ (by omega), h1 i h]
    · rw [MulEquiv.trans_apply, t2 _ (by omega), h2 _ (by omega)]

theorem exists_agrees (w : FreeGroup ℕ) : ∃ N, ∀ σ : FreeGroup ℕ ≃* FreeGroup ℕ,
    (∀ i ≤ N, σ (FreeGroup.of i) = stairs (FreeGroup.of i)) → σ w = stairs w := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0, fun σ _ => by simp⟩
  | of i => exact ⟨i, fun σ h => h i le_rfl⟩
  | inv_of i h => obtain ⟨N, hN⟩ := h; exact ⟨N, fun σ h => by rw [map_inv, map_inv, hN σ h]⟩
  | mul x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨K, hK⟩ := hy
    exact ⟨max N K, fun σ h => by
      rw [map_mul, map_mul, hN σ fun i hi => h i (hi.trans (le_max_left _ _)),
        hK σ fun i hi => h i (hi.trans (le_max_right _ _))]⟩

/-- Every automorphism of the free group induces an automorphism of the free metabelian group. -/
theorem exists_induced {κ : Type} (σ : FreeGroup κ ≃* FreeGroup κ) :
    ∃ s : FreeMetabelian κ ≃* FreeMetabelian κ, ∀ w, s (proj κ w) = proj κ (σ w) := by
  have h : (Subgroup.derivedSeries (FreeGroup κ) 2).map σ.toMonoidHom =
      Subgroup.derivedSeries (FreeGroup κ) 2 := Subgroup.map_derivedSeries_eq σ.surjective 2
  exact ⟨QuotientGroup.congr _ _ σ h, fun w => rfl⟩

/-- Finite rank is needed even for endomorphisms that are injective and induce the identity on the
abelianization: in countable rank such an endomorphism can preserve primitive elements without
being surjective. -/
theorem infinite_rank_counterexample_IA :
    ∃ φ : FreeMetabelian ℕ →* FreeMetabelian ℕ,
      (∀ u, IsPrimitive u → IsPrimitive (φ u)) ∧ Injective φ ∧
      (∀ u, Group.Abelianization.of (φ u) = Group.Abelianization.of u) ∧ ¬ Surjective φ := by
  have hM := derivedSeries_two_eq_bot ℕ
  let S : FreeMetabelian ℕ →* FreeMetabelian ℕ := lift hM fun i => proj ℕ (stairs (FreeGroup.of i))
  have hS : ∀ i, S (gen i) = proj ℕ (stairs (FreeGroup.of i)) := lift_gen hM _
  have hSw : ∀ w, S (proj ℕ w) = proj ℕ (stairs w) := fun w =>
    DFunLike.congr_fun (show S.comp (proj ℕ) = (proj ℕ).comp stairs from
      FreeGroup.ext_hom _ _ hS) w
  have hlocal : ∀ u, ∃ s : FreeMetabelian ℕ ≃* FreeMetabelian ℕ, S u = s u := by
    intro u
    obtain ⟨w, rfl⟩ := proj_surjective ℕ u
    obtain ⟨N, hN⟩ := exists_agrees w
    obtain ⟨σ, hσ, -⟩ := exists_partial N
    obtain ⟨s, hs⟩ := exists_induced σ
    exact ⟨s, by rw [hSw, hs, hN σ hσ]⟩
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rintro u ⟨ι, b, hb, i, rfl⟩
    obtain ⟨s, hs⟩ := hlocal (b i)
    exact ⟨ι, fun i => s (b i), hb.map s, i, hs.symm⟩
  · rw [injective_iff_map_eq_one]
    intro u hu
    obtain ⟨s, hs⟩ := hlocal u
    rw [hs] at hu
    exact s.map_eq_one_iff.1 hu
  · intro u
    refine DFunLike.congr_fun (show Group.Abelianization.of.comp S = Group.Abelianization.of from
      hom_ext fun i => ?_) u
    rw [MonoidHom.comp_apply, hS]
    by_cases hi : i = 0
    · subst hi; simp [stairs]; rfl
    · have : stairs (FreeGroup.of i) =
          FreeGroup.of i * ⁅FreeGroup.of (i + 1), FreeGroup.of 0⁆ := by simp [stairs, hi]
      rw [this, map_mul, map_commutatorElement, map_mul, map_commutatorElement,
        commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _), mul_one]
      rfl
  · intro hsurj
    have hG := Aff.derivedSeries_two_eq_bot (k := ZMod 3)
    -- `x_0` goes to a reflection, all other generators to one rotation
    let β : FreeMetabelian ℕ →* Aff (ZMod 3) :=
      lift hG fun i => if i = 0 then ⟨-1, 0⟩ else ⟨1, 1⟩
    have hβ : ∀ i, β (gen i) = if i = 0 then ⟨-1, 0⟩ else ⟨1, 1⟩ := lift_gen hG _
    -- after `S` the second coordinate is always `0`
    have hzero : ∀ u, (β (S u)).b = 0 := by
      let H : Subgroup (Aff (ZMod 3)) :=
        { carrier := {x | x.b = 0}
          mul_mem' := fun {x y} hx hy => by
            change x.b + x.a * y.b = 0
            rw [show x.b = 0 from hx, show y.b = 0 from hy, mul_zero, add_zero]
          one_mem' := rfl
          inv_mem' := fun {x} hx => by
            change -((x.a⁻¹ : (ZMod 3)ˣ) : ZMod 3) * x.b = 0
            rw [show x.b = 0 from hx, mul_zero] }
      have hle : Subgroup.closure (Set.range (gen : ℕ → FreeMetabelian ℕ)) ≤
          H.comap (β.comp S) := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        change (β (S (gen i))).b = 0
        rw [hS]
        by_cases hi : i = 0
        · subst hi
          have : stairs (FreeGroup.of 0) = FreeGroup.of 0 := by simp [stairs]
          rw [this]
          exact congrArg Aff.b (hβ 0)
        · have : stairs (FreeGroup.of i) =
              FreeGroup.of i * ⁅FreeGroup.of (i + 1), FreeGroup.of 0⁆ := by simp [stairs, hi]
          rw [this, map_mul, map_commutatorElement]
          change (β (gen i * ⁅gen (i + 1), gen 0⁆)).b = 0
          rw [map_mul, map_commutatorElement, hβ, hβ, hβ]
          simp only [hi, ite_false, ite_true, Nat.succ_ne_zero, commutatorElement_def, Aff.mul_b,
            Aff.mul_a, Aff.inv_b, Aff.inv_a]
          decide
      exact fun u => hle (closure_range_gen (ι := ℕ) ▸ Subgroup.mem_top u)
    obtain ⟨w, hw⟩ := hsurj (gen 1)
    have h1 := hzero w
    rw [hw, hβ] at h1
    exact absurd h1 (by simp)

end Kourovka1485
