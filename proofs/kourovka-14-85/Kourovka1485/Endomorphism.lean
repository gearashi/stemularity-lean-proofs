module

public import Kourovka1485.DerivedSubgroup

@[expose] public section

/-!
An endomorphism that sends images of primitive elements of the free group to primitive elements is
surjective on the abelianization, then on the derived subgroup, hence bijective.
-/

namespace Kourovka1485

open Function
open scoped commutatorElement

variable {ι : Type}

theorem char_eq_one_of_mem {G A : Type*} [Group G] [CommGroup A] (χ : G →* A) {x : G}
    (hx : x ∈ commutator G) : χ x = 1 :=
  Group.Abelianization.commutator_le_ker χ hx

theorem mem_commutator_iff {G : Type*} [Group G] {x : G} :
    x ∈ commutator G ↔ Group.Abelianization.of x = 1 := by
  rw [← MonoidHom.mem_ker, Group.Abelianization.ker_of]

variable [Fintype ι]

instance : Group.FG (Group.Abelianization (FreeMetabelian ι)) :=
  Group.fg_of_surjective (f := Group.Abelianization.of)
    (QuotientGroup.mk'_surjective (commutator (FreeMetabelian ι)))

/-- Step 1: the induced endomorphism of the abelianization is surjective. -/
theorem abelianization_surjective (φ : FreeMetabelian ι →* FreeMetabelian ι)
    (hφ : ∀ (σ : FreeGroup ι ≃* FreeGroup ι) (i : ι),
      IsAutPrimitive (φ (proj ι (σ (FreeGroup.of i))))) :
    Surjective (Group.Abelianization.map φ) := by
  by_contra hns
  let V := Additive (Group.Abelianization (FreeMetabelian ι))
  let N : AddSubgroup V := (Group.Abelianization.map φ).toAdditive.range
  have hN : N ≠ ⊤ := fun h => hns fun x => by
    have : (Additive.ofMul x : V) ∈ N := h ▸ AddSubgroup.mem_top _
    obtain ⟨y, hy⟩ := this
    exact ⟨y.toMul, congrArg Additive.toMul hy⟩
  let ρ : PUnit.{1} →* Module.End ℤ V := 1
  obtain ⟨k, _, _, χ, l, hspan, -, hlN, v, hv⟩ := exists_character ρ
    (Set.range fun i : ι => (Additive.ofMul (Group.Abelianization.of (gen i)) : V))
    (Set.finite_range _) (by
      intro N' _ hS
      rw [eq_top_iff]
      intro x _
      obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective (commutator (FreeMetabelian ι)) x.toMul
      have hle : Subgroup.closure (Set.range (gen : ι → FreeMetabelian ι)) ≤
          (AddSubgroup.toSubgroup' N').comap Group.Abelianization.of := by
        rw [Subgroup.closure_le]
        rintro _ ⟨i, rfl⟩
        exact hS ⟨i, rfl⟩
      have := hle (closure_range_gen (ι := ι) ▸ Subgroup.mem_top w)
      have h2 : Additive.ofMul (Group.Abelianization.of w) ∈ N' := this
      rwa [show Group.Abelianization.of w = x.toMul from hw] at h2)
    N (fun a v hv => hv) hN
  have hχ : ∀ a, ((χ a : kˣ) : k) = 1 := fun a => by
    rw [Subsingleton.elim a 1, map_one]; rfl
  have hspan1 : AddSubgroup.closure (Set.range fun w : FreeGroup ι =>
      (((1 : FreeMetabelian ι →* kˣ) (φ (proj ι w)) : kˣ) : k)) = ⊤ := by
    rw [← hspan]
    congr 1
    ext x
    simp [hχ]
  have hder : IsDer (1 : FreeMetabelian ι →* kˣ)
      (fun w => l (Additive.ofMul (Group.Abelianization.of w))) := by
    intro u v
    simp
  have h0 := der_eq_zero_of_comp_eq_zero φ hφ 1 hspan1 hder (fun w =>
    hlN _ ⟨Additive.ofMul (Group.Abelianization.of w), rfl⟩)
  obtain ⟨w, hw⟩ := QuotientGroup.mk'_surjective (commutator (FreeMetabelian ι)) v.toMul
  apply hv
  have := h0 w
  rwa [show Group.Abelianization.of w = v.toMul from hw] at this

omit [Fintype ι] in
theorem exists_eq_mul (φ : FreeMetabelian ι →* FreeMetabelian ι)
    (hab : Surjective (Group.Abelianization.map φ)) (w : FreeMetabelian ι) :
    ∃ c ∈ commutator (FreeMetabelian ι), ∃ w', w = c * φ w' := by
  obtain ⟨x, hx⟩ := hab (Group.Abelianization.of w)
  obtain ⟨w', rfl⟩ := QuotientGroup.mk'_surjective (commutator (FreeMetabelian ι)) x
  refine ⟨w * (φ w')⁻¹, ?_, w', by group⟩
  rw [mem_commutator_iff, map_mul, map_inv, ← hx]
  exact mul_inv_cancel _

omit [Fintype ι] in
theorem map_mem_commutator (φ : FreeMetabelian ι →* FreeMetabelian ι) {m : FreeMetabelian ι}
    (hm : m ∈ commutator (FreeMetabelian ι)) : φ m ∈ commutator (FreeMetabelian ι) := by
  rw [mem_commutator_iff, ← Group.Abelianization.map_of, mem_commutator_iff.1 hm, map_one]

/-- Step 2: the endomorphism maps the derived subgroup onto itself. -/
theorem commutator_surjective (φ : FreeMetabelian ι →* FreeMetabelian ι)
    (hφ : ∀ (σ : FreeGroup ι ≃* FreeGroup ι) (i : ι),
      IsAutPrimitive (φ (proj ι (σ (FreeGroup.of i)))))
    (hab : Surjective (Group.Abelianization.map φ)) :
    ∀ m ∈ commutator (FreeMetabelian ι), ∃ m' ∈ commutator (FreeMetabelian ι), φ m' = m := by
  classical
  let M := FreeMetabelian ι
  let N : AddSubgroup (Additive (commutator M)) :=
    Subgroup.toAddSubgroup (((commutator M).map φ).subgroupOf (commutator M))
  have hNmem : ∀ v : commutator M, Additive.ofMul v ∈ N ↔ ∃ m' ∈ commutator M, φ m' = v :=
    fun v => Iff.rfl
  by_contra hcon
  have hNt : N ≠ ⊤ := by
    intro h
    apply hcon
    intro m hm
    exact (hNmem ⟨m, hm⟩).1 (h ▸ AddSubgroup.mem_top _)
  have hNstable : ∀ a, ∀ v ∈ N, abAct ι a v ∈ N := by
    intro a v hv
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (commutator M) a
    obtain ⟨m', hm', hmv⟩ := (hNmem v.toMul).1 hv
    obtain ⟨c, hc, w', rfl⟩ := exists_eq_mul φ hab w
    refine (hNmem (conjHom ι (c * φ w') v).toMul).2
      ⟨w' * m' * w'⁻¹, (inferInstance : (commutator M).Normal).conj_mem _ hm' _, ?_⟩
    change _ = c * φ w' * (v.toMul : M) * (c * φ w')⁻¹
    rw [← hmv]
    have h1 : φ (w' * m' * w'⁻¹) ∈ commutator M :=
      map_mem_commutator φ ((inferInstance : (commutator M).Normal).conj_mem _ hm' _)
    have h2 := commute_of_mem_commutator hc h1
    calc φ (w' * m' * w'⁻¹) = c * φ (w' * m' * w'⁻¹) * c⁻¹ := by rw [h2]; group
      _ = _ := by simp only [map_mul, map_inv]; group
  obtain ⟨k, _, _, χ₀, l, hspan, hl, hlN, v, hv⟩ := exists_character (abAct ι) (genComm ι)
    (Set.finite_range _) eq_top_of_genComm_subset N hNstable hNt
  -- the character on `M` and the functional as a function on `M`
  let χ : M →* kˣ := χ₀.comp Group.Abelianization.of
  let L : M → k := fun w => if h : w ∈ commutator M then l (Additive.ofMul ⟨w, h⟩) else 0
  have hL : ∀ v : commutator M, L v = l (Additive.ofMul v) := fun v =>
    dite_eq_left v.2
  have hLmul : ∀ x ∈ commutator M, ∀ y ∈ commutator M, L (x * y) = L x + L y := by
    intro x hx y hy
    have h1 := hL ⟨x, hx⟩
    have h2 := hL ⟨y, hy⟩
    have h3 := hL (⟨x, hx⟩ * ⟨y, hy⟩)
    rw [ofMul_mul, map_add, ← h1, ← h2] at h3
    exact h3
  have hLinv : ∀ x ∈ commutator M, L x⁻¹ = - L x := by
    intro x hx
    have h1 := hL ⟨x, hx⟩
    have h3 := hL (⟨x, hx⟩⁻¹)
    rw [ofMul_inv, map_neg, ← h1] at h3
    exact h3
  have hLconj : ∀ w, ∀ x ∈ commutator M, L (w * x * w⁻¹) = χ w * L x := by
    intro w x hx
    have h1 := hL ⟨x, hx⟩
    have h2 := hl (Group.Abelianization.of w) (Additive.ofMul ⟨x, hx⟩)
    rw [← h1] at h2
    exact (hL (conjHom ι w (Additive.ofMul ⟨x, hx⟩)).toMul).trans h2
  have hLφ : ∀ m ∈ commutator M, L (φ m) = 0 := by
    intro m hm
    have h1 := hL ⟨φ m, map_mem_commutator φ hm⟩
    exact h1.trans (hlN _ ((hNmem _).2 ⟨m, hm, rfl⟩))
  have hLv : L (v.toMul : M) ≠ 0 := by rw [hL]; exact hv
  have hcomm : ∀ x y : M, ⁅x, y⁆ ∈ commutator M := fun x y =>
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hconj : ∀ w, ∀ x ∈ commutator M, w * x * w⁻¹ ∈ commutator M := fun w x hx =>
    (inferInstance : (commutator M).Normal).conj_mem _ hx _
  by_cases hχ : ∀ w, χ w = 1
  · -- trivial character: the functional kills all commutators
    have hker : l.ker = ⊤ := by
      refine eq_top_of_genComm_subset _ ?_ ?_
      · intro a v hv
        rw [AddMonoidHom.mem_ker] at hv ⊢
        rw [hl, hv, mul_zero]
      · rintro _ ⟨⟨i, j⟩, rfl⟩
        change l _ = 0
        rw [← hL]
        change L ⁅gen i, gen j⁆ = 0
        obtain ⟨c, hc, a, ha⟩ := exists_eq_mul φ hab (gen i)
        obtain ⟨d, hd, b, hb⟩ := exists_eq_mul φ hab (gen j)
        have e : ⁅(gen i : M), gen j⁆ = c * ((φ a * d * (φ a)⁻¹) * (φ ⁅a, b⁆ *
            ((φ b * c⁻¹ * (φ b)⁻¹) * d⁻¹))) := by
          rw [ha, hb]
          simp only [commutatorElement_def, map_mul, map_inv]
          group
        have m1 := hconj (φ a) d hd
        have m2 := map_mem_commutator φ (hcomm a b)
        have m3 := hconj (φ b) _ (inv_mem hc)
        have m4 := inv_mem hd
        rw [e, hLmul _ hc _ (mul_mem m1 (mul_mem m2 (mul_mem m3 m4))),
          hLmul _ m1 _ (mul_mem m2 (mul_mem m3 m4)), hLmul _ m2 _ (mul_mem m3 m4),
          hLmul _ m3 _ m4, hLconj _ _ hd, hLφ _ (hcomm a b), hLconj _ _ (inv_mem hc),
          hLinv _ hc, hLinv _ hd, hχ, hχ]
        simp
    exact hv ((AddMonoidHom.mem_ker).1 (hker ▸ AddSubgroup.mem_top v))
  · push Not at hχ
    obtain ⟨t, ht⟩ := hχ
    have hsub : ∀ {x : kˣ}, x ≠ 1 → (x : k) - 1 ≠ 0 := fun hx h =>
      hx (Units.ext (sub_eq_zero.1 h))
    have ht0 := hsub ht
    -- extend the functional to a derivation of `M`
    let f₀ : M → k := fun w => L ⁅t, w⁆ * ((χ t : k) - 1)⁻¹
    have hf₀ : IsDer χ f₀ := by
      intro u w
      have e : ⁅t, u * w⁆ = ⁅t, u⁆ * (u * ⁅t, w⁆ * u⁻¹) := by
        simp only [commutatorElement_def]; group
      simp only [f₀]
      rw [e, hLmul _ (hcomm _ _) _ (hconj _ _ (hcomm _ _)), hLconj _ _ (hcomm _ _)]
      ring
    have hf₀L : ∀ m ∈ commutator M, f₀ m = L m := by
      intro m hm
      simp only [f₀]
      rw [commutatorElement_def, hLmul _ (hconj _ _ hm) _ (inv_mem hm), hLconj _ _ hm, hLinv _ hm]
      field_simp
      ring
    -- the pulled back derivation is inner
    obtain ⟨c, hc, s, hs⟩ := exists_eq_mul φ hab t
    have hψs : χ (φ s) ≠ 1 := by
      intro h
      apply ht
      rw [hs, map_mul, char_eq_one_of_mem χ hc, h, one_mul]
    have hs0 := hsub hψs
    have hf₀φ := hf₀.comp φ
    let e : k := f₀ (φ s) * ((χ (φ s) : k) - 1)⁻¹
    have hinner : ∀ w, f₀ (φ w) = e * ((χ (φ w) : k) - 1) := by
      intro w
      have h1 : f₀ (φ (s * w)) = f₀ (φ (w * s)) := by
        have e1 : s * w = ⁅s, w⁆ * (w * s) := by simp only [commutatorElement_def]; group
        have h2 := hf₀φ ⁅s, w⁆ (w * s)
        rw [← e1] at h2
        simp only [comp_apply, MonoidHom.comp_apply] at h2
        rw [h2, hf₀L _ (map_mem_commutator φ (hcomm s w)), hLφ _ (hcomm s w),
          char_eq_one_of_mem χ (map_mem_commutator φ (hcomm s w))]
        simp
      have h2 := hf₀φ s w
      have h3 := hf₀φ w s
      simp only [comp_apply, MonoidHom.comp_apply] at h2 h3
      rw [h2, h3] at h1
      simp only [e]
      field_simp
      linear_combination h1
    have hspan' : AddSubgroup.closure
        (Set.range fun w : FreeGroup ι => ((χ (φ (proj ι w)) : kˣ) : k)) = ⊤ := by
      rw [← hspan]
      congr 1
      ext x
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨Group.Abelianization.of (φ (proj ι w)), rfl⟩
      · rintro ⟨a, rfl⟩
        obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (commutator M) a
        obtain ⟨c, hc, w', hw⟩ := exists_eq_mul φ hab w
        obtain ⟨z, rfl⟩ := proj_surjective ι w'
        refine ⟨z, ?_⟩
        have : χ w = χ (φ (proj ι z)) := by
          rw [hw, map_mul, char_eq_one_of_mem χ hc, one_mul]
        exact congrArg Units.val this.symm
    have h0 := der_eq_zero_of_comp_eq_zero φ hφ χ hspan'
      (hf₀.sub_mul (IsDer.character_sub_one χ) e) (fun w => by rw [hinner w]; ring)
      (v.toMul : M)
    rw [char_eq_one_of_mem χ v.toMul.2, hf₀L _ v.toMul.2] at h0
    apply hLv
    simpa using h0

/-- Step 3: a surjective endomorphism is injective. -/
theorem injective_of_surjective (φ : FreeMetabelian ι →* FreeMetabelian ι)
    (hs : Surjective φ) : Injective φ := by
  let M := FreeMetabelian ι
  have hab : Surjective (Group.Abelianization.map φ) := by
    intro x
    obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (commutator M) x
    obtain ⟨w', rfl⟩ := hs w
    exact ⟨Group.Abelianization.of w', rfl⟩
  have habi : Injective (Group.Abelianization.map φ) := by
    have : Module.Finite ℤ (Additive (Group.Abelianization M)) :=
      Module.Finite.iff_addGroup_fg.2 inferInstance
    exact OrzechProperty.injective_of_surjective_endomorphism
      ((Group.Abelianization.map φ).toAdditive.toIntLinearMap) hab
  -- kernels of the powers lie in the derived subgroup
  let Φ : ℕ → Monoid.End M := fun n => (show Monoid.End M from φ) ^ n
  have hΦ : ∀ n w, Φ n w = φ^[n] w := fun n w => by
    simp only [Φ]; rfl
  have hker : ∀ n w, φ^[n] w = 1 → w ∈ commutator M := by
    intro n
    induction n with
    | zero => intro w hw; rw [show w = 1 from hw]; exact one_mem _
    | succ n ih =>
      intro w hw
      have h1 := ih (φ w) hw
      rw [mem_commutator_iff, ← Group.Abelianization.map_of] at h1
      rw [mem_commutator_iff]
      exact habi (h1.trans (map_one _).symm)
  let K : ℕ → AddSubgroup (Additive (commutator M)) := fun n =>
    Subgroup.toAddSubgroup ((MonoidHom.ker (Φ n)).subgroupOf (commutator M))
  have hK : ∀ n (v : commutator M), Additive.ofMul v ∈ K n ↔ φ^[n] (v : M) = 1 := by
    intro n v
    rw [← hΦ]
    exact Iff.rfl
  have hmono : Monotone K := by
    refine monotone_nat_of_le_succ fun n v hv => ?_
    have h1 := (hK n v.toMul).1 hv
    refine (hK (n + 1) v.toMul).2 ?_
    rw [iterate_succ_apply', h1, map_one]
  obtain ⟨n, hn⟩ := stable_chain (abAct ι) (genComm ι) (Set.finite_range _)
    eq_top_of_genComm_subset ⟨K, hmono⟩ (by
      intro n a v hv
      obtain ⟨w, rfl⟩ := QuotientGroup.mk'_surjective (commutator M) a
      have h1 := (hK n v.toMul).1 hv
      refine (hK n (conjHom ι w v).toMul).2 ?_
      change φ^[n] (w * (v.toMul : M) * w⁻¹) = 1
      rw [← hΦ] at h1 ⊢
      rw [map_mul, map_mul, h1, map_inv, mul_one, mul_inv_cancel])
  rw [injective_iff_map_eq_one]
  intro v hv
  obtain ⟨w, rfl⟩ := hs.iterate n v
  have h1 : φ^[n + 1] w = 1 := by rw [iterate_succ_apply']; exact hv
  have h2 : Additive.ofMul ⟨w, hker _ _ h1⟩ ∈ K (n + 1) := (hK _ _).2 h1
  have h3 : K n = K (n + 1) := hn
  rw [← h3] at h2
  exact (hK n _).1 h2

/-- The theorem in terms of automorphisms: it is enough to test images of primitive elements of the
free group. -/
theorem bijective_of_tame (φ : FreeMetabelian ι →* FreeMetabelian ι)
    (hφ : ∀ (σ : FreeGroup ι ≃* FreeGroup ι) (i : ι),
      IsAutPrimitive (φ (proj ι (σ (FreeGroup.of i))))) : Bijective φ := by
  have hab := abelianization_surjective φ hφ
  have hs : Surjective φ := by
    intro w
    obtain ⟨c, hc, w', rfl⟩ := exists_eq_mul φ hab w
    obtain ⟨m, -, rfl⟩ := commutator_surjective φ hφ hab c hc
    exact ⟨m * w', map_mul _ _ _⟩
  exact ⟨injective_of_surjective φ hs, hs⟩

end Kourovka1485
