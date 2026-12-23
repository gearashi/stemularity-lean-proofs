/-
Kourovka Notebook, Problem 3.22 (V. I. Kuz'minov): the two forms of the question,
and a proof that they are equivalent (for non-zero `A`).
-/
module

public import Mathlib

@[expose] public section

namespace Kourovka322

/-- `B` is pure in `A`: `nA ∩ B = nB` for every integer `n`. -/
def IsPure {A : Type} [AddCommGroup A] (B : AddSubgroup A) : Prop :=
  ∀ (n : ℤ) (a : A), n • a ∈ B → ∃ b ∈ B, n • b = n • a

/-- Every finite set of elements of `A` is contained in a pure finitely generated free
subgroup of `A`. -/
def LocallyPureFree (A : Type) [AddCommGroup A] : Prop :=
  ∀ S : Finset A, ∃ B : AddSubgroup A,
    (S : Set A) ⊆ B ∧ IsPure B ∧ B.FG ∧ Module.Free ℤ B

/-- `A` has a direct summand isomorphic to the infinite cyclic group. -/
def HasZSummand (A : Type) [AddCommGroup A] : Prop :=
  ∃ C D : AddSubgroup A, IsCompl C D ∧ Nonempty (C ≃+ ℤ)

/-- First form of 3.22. For every projective system `{G i, π i j}` over a directed set `I` of
non-zero finitely generated free abelian groups whose projections `π i j : G j → G i` (`i ≤ j`)
are all epimorphisms, the inverse limit is non-zero: there is a non-zero compatible family. -/
def FirstForm : Prop :=
  ∀ (I : Type) [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (G : I → Type) [∀ i, AddCommGroup (G i)]
    (π : ∀ i j, i ≤ j → G j →+ G i),
    (∀ i x, π i i le_rfl x = x) →
    (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) (x : G k),
      π i j hij (π j k hjk x) = π i k (hij.trans hjk) x) →
    (∀ i, AddGroup.FG (G i)) → (∀ i, Module.Free ℤ (G i)) → (∀ i, Nontrivial (G i)) →
    (∀ i j h, Function.Surjective (π i j h)) →
    ∃ x : ∀ i, G i, x ≠ 0 ∧ ∀ i j (h : i ≤ j), π i j h (x j) = x i

/-- The same with a partially ordered directed set `I`. -/
def FirstFormPoset : Prop :=
  ∀ (I : Type) [PartialOrder I] [IsDirectedOrder I] [Nonempty I]
    (G : I → Type) [∀ i, AddCommGroup (G i)]
    (π : ∀ i j, i ≤ j → G j →+ G i),
    (∀ i x, π i i le_rfl x = x) →
    (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) (x : G k),
      π i j hij (π j k hjk x) = π i k (hij.trans hjk) x) →
    (∀ i, AddGroup.FG (G i)) → (∀ i, Module.Free ℤ (G i)) → (∀ i, Nontrivial (G i)) →
    (∀ i j h, Function.Surjective (π i j h)) →
    ∃ x : ∀ i, G i, x ≠ 0 ∧ ∀ i j (h : i ≤ j), π i j h (x j) = x i

/-- Second form of 3.22, for non-zero `A` (the zero group satisfies the hypothesis for a trivial
reason and has no summand `ℤ`; it corresponds to the excluded systems of zero groups). -/
def SecondForm : Prop :=
  ∀ (A : Type) [AddCommGroup A], Nontrivial A → LocallyPureFree A → HasZSummand A

/-- A summand `ℤ` is the same thing as a non-zero homomorphism to `ℤ`. -/
theorem hasZSummand_iff (A : Type) [AddCommGroup A] :
    HasZSummand A ↔ ∃ ψ : A →+ ℤ, ψ ≠ 0 := by
  constructor
  · rintro ⟨C, D, hCD, ⟨e⟩⟩
    let p := AddSubgroup.toIntSubmodule C
    let q := AddSubgroup.toIntSubmodule D
    have hc : IsCompl p q := AddSubgroup.toIntSubmodule.isCompl hCD
    refine ⟨e.toAddMonoidHom.comp (p.projectionOnto q hc).toAddMonoidHom, fun h ↦ ?_⟩
    have h1 := DFunLike.congr_fun h (e.symm 1).val
    change e (p.projectionOnto q hc (e.symm 1).val) = 0 at h1
    have h2 : p.projectionOnto q hc (e.symm 1).val = e.symm 1 :=
      Submodule.projectionOnto_apply_left hc (e.symm 1)
    rw [h2, e.apply_symm_apply] at h1
    exact one_ne_zero h1
  · rintro ⟨ψ, hψ⟩
    obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal
      (LinearMap.range ψ.toIntLinearMap : Ideal ℤ)).principal
    have hmem (z : ℤ) : (∃ x, ψ x = z) ↔ d ∣ z := by
      rw [← Ideal.mem_span_singleton]
      change z ∈ LinearMap.range ψ.toIntLinearMap ↔ z ∈ Submodule.span ℤ {d}
      rw [hd]
    obtain ⟨a, ha⟩ := (hmem d).mpr dvd_rfl
    have hd0 : d ≠ 0 := by
      rintro rfl
      apply hψ
      ext x
      simpa using (hmem (ψ x)).mp ⟨x, rfl⟩
    have hdvd (x : A) : ∃ z : ℤ, ψ x = z * d := by
      obtain ⟨z, hz⟩ := (hmem (ψ x)).mp ⟨x, rfl⟩
      exact ⟨z, by rw [hz, mul_comm]⟩
    refine ⟨AddSubgroup.zmultiples a, ψ.ker, ⟨?_, ?_⟩, ?_⟩
    · rw [AddSubgroup.disjoint_def]
      rintro x ⟨z, rfl⟩ hx
      have hx' : ψ (z • a) = 0 := hx
      rw [map_zsmul, ha, smul_eq_mul, mul_eq_zero] at hx'
      rcases hx' with h | h
      · simp [h]
      · exact absurd h hd0
    · rw [codisjoint_iff, eq_top_iff]
      rintro x -
      obtain ⟨z, hz⟩ := hdvd x
      rw [AddSubgroup.mem_sup]
      refine ⟨z • a, ⟨z, rfl⟩, x - z • a, ?_, by abel⟩
      change ψ (x - z • a) = 0
      rw [map_sub, map_zsmul, ha, hz, smul_eq_mul, sub_self]
    · have hinj : Function.Injective (zmultiplesHom A a) := by
        rw [injective_iff_map_eq_zero]
        intro z hz
        have : ψ (z • a) = 0 := by
          rw [show z • a = 0 from hz, map_zero]
        rw [map_zsmul, ha, smul_eq_mul, mul_eq_zero] at this
        exact this.resolve_right hd0
      have hr : (zmultiplesHom A a).range = AddSubgroup.zmultiples a := rfl
      exact ⟨((AddMonoidHom.ofInjective hinj).trans (AddEquiv.addSubgroupCongr hr)).symm⟩

theorem firstFormPoset_of_firstForm : FirstForm → FirstFormPoset :=
  fun h I _ _ _ G _ π ↦ h I G π

/-! ### First form implies second form -/

/-- Homomorphisms to `ℤ` extend from a pure subgroup `B` to a finitely generated torsion-free
overgroup `B'`. -/
theorem extend_of_pure {A : Type} [AddCommGroup A] {B B' : AddSubgroup A} (hle : B ≤ B')
    (hB : IsPure B) (hfg : B'.FG) [Module.Free ℤ B'] (α : B →+ ℤ) :
    ∃ β : B' →+ ℤ, ∀ b : B, β (AddSubgroup.inclusion hle b) = α b := by
  let ι : B →ₗ[ℤ] B' := (AddSubgroup.inclusion hle).toIntLinearMap
  have hι : Function.Injective ι := AddSubgroup.inclusion_injective hle
  have : Module.Finite ℤ B' :=
    Module.Finite.iff_addGroup_fg.mpr ((AddGroup.fg_iff_addSubgroup_fg B').mpr hfg)
  have : Module.IsTorsionFree ℤ (B' ⧸ LinearMap.range ι) := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro n x hx
    by_cases hn : n = 0
    · exact Or.inl hn
    right
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨b, hb⟩ := hx
    have hb' : (b : A) = n • (y : A) := congrArg Subtype.val hb
    obtain ⟨c, hc, hcy⟩ := hB n y (hb' ▸ b.2)
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨⟨c, hc⟩, ?_⟩
    have h3 : n • (ι ⟨c, hc⟩ - y) = 0 := by
      apply Subtype.ext
      change n • (c - (y : A)) = 0
      rw [smul_sub, hcy, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h3).resolve_left hn)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (LinearMap.range ι).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  have hmem (y : B') : y - s ((LinearMap.range ι).mkQ y) ∈ LinearMap.range ι := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
    exact (LinearMap.congr_fun hs ((LinearMap.range ι).mkQ y)).symm
  let r : B' →ₗ[ℤ] LinearMap.range ι :=
    LinearMap.codRestrict _ (LinearMap.id - s ∘ₗ (LinearMap.range ι).mkQ) hmem
  let e := LinearEquiv.ofInjective ι hι
  refine ⟨(α.toIntLinearMap ∘ₗ e.symm.toLinearMap ∘ₗ r).toAddMonoidHom, fun b ↦ ?_⟩
  change α (e.symm (r (ι b))) = α b
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  apply Subtype.ext
  change ι b - s ((LinearMap.range ι).mkQ (ι b)) = ι b
  have : (LinearMap.range ι).mkQ (ι b) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ⟨b, rfl⟩
  rw [this, map_zero, sub_zero]

/-- The non-zero pure finitely generated free subgroups of `A`. -/
def Idx (A : Type) [AddCommGroup A] : Type :=
  {B : AddSubgroup A // B ≠ ⊥ ∧ IsPure B ∧ B.FG ∧ Module.Free ℤ B}

instance (A : Type) [AddCommGroup A] : PartialOrder (Idx A) :=
  inferInstanceAs (PartialOrder {B : AddSubgroup A // _})

theorem Idx.exists_mem {A : Type} [AddCommGroup A] [Nontrivial A] (hA : LocallyPureFree A)
    (S : Finset A) : ∃ B : Idx A, (S : Set A) ⊆ B.1 := by
  classical
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  obtain ⟨B, hS, hB⟩ := hA (insert a S)
  have haB : a ∈ B := hS (by simp)
  refine ⟨⟨B, ?_, hB⟩, fun x hx ↦ hS (by simp [Finset.mem_coe.mp hx])⟩
  rintro rfl
  exact ha (by simpa using haB)

theorem Idx.directed {A : Type} [AddCommGroup A] [Nontrivial A] (hA : LocallyPureFree A) :
    IsDirectedOrder (Idx A) := by
  classical
  refine ⟨fun B C ↦ ?_⟩
  have hBfg : B.1.FG := B.2.2.2.1
  have hCfg : C.1.FG := C.2.2.2.1
  obtain ⟨S, hS⟩ := AddSubgroup.exists_of_isAddFG (H := B.1)
  obtain ⟨T, hT⟩ := AddSubgroup.exists_of_isAddFG (H := C.1)
  obtain ⟨D, hD⟩ := Idx.exists_mem hA (S ∪ T)
  rw [Finset.coe_union, Set.union_subset_iff] at hD
  refine ⟨D, ?_, ?_⟩
  · change B.1 ≤ D.1
    rw [← hS]; exact (AddSubgroup.closure_le _).mpr hD.1
  · change C.1 ≤ D.1
    rw [← hT]; exact (AddSubgroup.closure_le _).mpr hD.2

theorem secondForm_of_firstFormPoset (h1 : FirstFormPoset) : SecondForm := by
  classical
  intro A _ _ hA
  rw [hasZSummand_iff]
  have := Idx.directed hA
  have : Nonempty (Idx A) := let ⟨B, _⟩ := Idx.exists_mem hA ∅; ⟨B⟩
  have hfree (B : Idx A) : Module.Free ℤ B.1 := B.2.2.2.2
  have hfin (B : Idx A) : Module.Finite ℤ B.1 :=
    Module.Finite.iff_addGroup_fg.mpr ((AddGroup.fg_iff_addSubgroup_fg B.1).mpr B.2.2.2.1)
  have hnt (B : Idx A) : Nontrivial B.1 := (AddSubgroup.nontrivial_iff_ne_bot _).mpr B.2.1
  obtain ⟨x, hx0, hx⟩ := h1 (Idx A) (fun B ↦ Module.Dual ℤ B.1)
    (fun _ _ h ↦ (Module.Dual.transpose (R := ℤ)
      (AddSubgroup.inclusion h).toIntLinearMap).toAddMonoidHom)
    (fun _ _ ↦ rfl) (fun _ _ _ _ _ _ ↦ rfl)
    (fun _ ↦ Module.Finite.iff_addGroup_fg.mp inferInstance)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance)
    (fun B C h α ↦ by
      have := hfree C
      obtain ⟨β, hβ⟩ := extend_of_pure (show B.1 ≤ C.1 from h) B.2.2.1 C.2.2.2.1 α.toAddMonoidHom
      exact ⟨β.toIntLinearMap, LinearMap.ext hβ⟩)
  have hx' (B C : Idx A) (h : B ≤ C) (a : A) (hB : a ∈ B.1) (hC : a ∈ C.1) :
      x C ⟨a, hC⟩ = x B ⟨a, hB⟩ := LinearMap.congr_fun (hx B C h) ⟨a, hB⟩
  have hind (B C : Idx A) (a : A) (hB : a ∈ B.1) (hC : a ∈ C.1) :
      x B ⟨a, hB⟩ = x C ⟨a, hC⟩ := by
    obtain ⟨D, hBD, hCD⟩ := exists_ge_ge B C
    rw [← hx' B D hBD a hB (hBD hB), ← hx' C D hCD a hC (hCD hC)]
  choose β hβ using fun a : A ↦ Idx.exists_mem hA {a}
  have hβ' (a : A) : a ∈ (β a).1 := hβ a (by simp)
  let ψ : A →+ ℤ := AddMonoidHom.mk' (fun a ↦ x (β a) ⟨a, hβ' a⟩) fun a b ↦ by
    obtain ⟨D, hD⟩ := Idx.exists_mem hA {a, b}
    have haD : a ∈ D.1 := hD (by simp)
    have hbD : b ∈ D.1 := hD (by simp)
    rw [hind (β (a + b)) D (a + b) (hβ' _) (add_mem haD hbD), hind (β a) D a (hβ' a) haD,
      hind (β b) D b (hβ' b) hbD, ← map_add]
    rfl
  refine ⟨ψ, fun h0 ↦ hx0 ?_⟩
  funext B
  refine LinearMap.ext fun b ↦ ?_
  have : ψ b = 0 := DFunLike.congr_fun h0 (b : A)
  change x (β b) ⟨b, hβ' b⟩ = 0 at this
  rw [hind (β b) B b (hβ' b) b.2] at this
  exact this

/-! ### Second form implies first form -/

theorem firstForm_of_secondForm (h2 : SecondForm) : FirstForm := by
  classical
  intro I _ _ _ G _ π hid hcomp hfg hfree hnt hsurj
  have hfin (i : I) : Module.Finite ℤ (G i) := Module.Finite.iff_addGroup_fg.mpr (hfg i)
  let H (i : I) := Module.Dual ℤ (G i)
  let f (i j : I) (h : i ≤ j) : H i →ₗ[ℤ] H j :=
    Module.Dual.transpose (R := ℤ) (π i j h).toIntLinearMap
  have hf (i j : I) (h : i ≤ j) (α : H i) (x : G j) : f i j h α x = α (π i j h x) := rfl
  have hds : DirectedSystem H fun i j h ↦ f i j h :=
    ⟨fun i α ↦ LinearMap.ext fun x ↦ by rw [hf, hid],
     fun k j i hij hjk α ↦ LinearMap.ext fun x ↦ by simp only [hf, hcomp]⟩
  have hfinj (i j : I) (h : i ≤ j) : Function.Injective (f i j h) := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    refine LinearMap.ext fun y ↦ ?_
    obtain ⟨x, rfl⟩ := hsurj i j h y
    exact LinearMap.congr_fun hα x
  let A := Module.DirectLimit H f
  let o (i : I) : H i →ₗ[ℤ] A := Module.DirectLimit.of ℤ I H f i
  have hoinj (i : I) : Function.Injective (o i) := by
    rw [injective_iff_map_eq_zero]
    intro α hα
    obtain ⟨j, hij, hj⟩ := Module.DirectLimit.of.zero_exact hα
    exact hfinj i j hij (by rw [hj, map_zero])
  have hof (i j : I) (h : i ≤ j) (α : H i) : o j (f i j h α) = o i α :=
    Module.DirectLimit.of_f
  have hlift (i j : I) (h : i ≤ j) : LinearMap.range (o i) ≤ LinearMap.range (o j) := by
    rintro _ ⟨α, rfl⟩
    exact ⟨f i j h α, hof i j h α⟩
  have hAnt : Nontrivial A := by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact (hoinj i).nontrivial
  have hloc : LocallyPureFree A := by
    intro S
    have hS : ∃ i, ∀ a ∈ S, a ∈ LinearMap.range (o i) := by
      induction S using Finset.induction_on with
      | empty => exact ⟨Classical.arbitrary I, by simp⟩
      | insert a S _ ih =>
        obtain ⟨i, hi⟩ := ih
        obtain ⟨j, α, hα⟩ := Module.DirectLimit.exists_of a
        obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
        refine ⟨k, fun b hb ↦ ?_⟩
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact hlift j k hjk ⟨α, hα⟩
        · exact hlift i k hik (hi b hb)
    obtain ⟨i, hi⟩ := hS
    refine ⟨(LinearMap.range (o i)).toAddSubgroup, hi, ?_, ?_, ?_⟩
    · intro n a ha
      obtain ⟨α, hα⟩ := ha
      by_cases hn : n = 0
      · subst hn
        exact ⟨0, zero_mem _, by simp⟩
      obtain ⟨j', β', hβ'⟩ := Module.DirectLimit.exists_of a
      obtain ⟨j, hij, hj'j⟩ := exists_ge_ge i j'
      let β := f j' j hj'j β'
      have hβ : o j β = a := (hof j' j hj'j β').trans hβ'
      have hkey : f i j hij α = n • β := by
        apply hoinj j
        rw [hof, map_smul, hβ, hα]
      have hdvd (y : G i) : n ∣ α y := by
        obtain ⟨x, rfl⟩ := hsurj i j hij y
        have := LinearMap.congr_fun hkey x
        rw [hf] at this
        exact ⟨β x, this⟩
      choose q hq using hdvd
      let γ : H i :=
        { toFun := q
          map_add' := fun x y ↦ mul_left_cancel₀ hn (by
            rw [← hq, mul_add, ← hq, ← hq, map_add])
          map_smul' := fun z x ↦ mul_left_cancel₀ hn (by
            rw [← hq, map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_left_comm, ← hq]) }
      have hγ : α = n • γ := LinearMap.ext hq
      refine ⟨o i γ, ⟨γ, rfl⟩, ?_⟩
      rw [← map_smul, ← hγ, hα]
    · exact (Submodule.fg_iff_addSubgroup_fg _).mp (Submodule.fg_range (o i))
    · exact Module.Free.of_equiv (LinearEquiv.ofInjective (o i) (hoinj i))
  obtain ⟨ψ, hψ⟩ := (hasZSummand_iff A).mp (h2 A hAnt hloc)
  let x (i : I) : G i := (Module.evalEquiv ℤ (G i)).symm (ψ.toIntLinearMap ∘ₗ o i)
  have hx (i : I) (α : H i) : α (x i) = ψ (o i α) := by
    have : Module.evalEquiv ℤ (G i) (x i) = ψ.toIntLinearMap ∘ₗ o i :=
      LinearEquiv.apply_symm_apply _ _
    exact LinearMap.congr_fun this α
  refine ⟨x, fun h0 ↦ hψ ?_, fun i j h ↦ ?_⟩
  · ext a
    obtain ⟨i, α, rfl⟩ := Module.DirectLimit.exists_of a
    change ψ (o i α) = 0
    rw [← hx, h0]
    exact map_zero α
  · apply (Module.evalEquiv ℤ (G i)).injective
    refine LinearMap.ext fun α ↦ ?_
    change α (π i j h (x j)) = α (x i)
    rw [hx i, ← hof i j h, ← hx j]
    rfl

/-- The word "equivalently" in Problem 3.22 is correct (for non-zero `A`). -/
theorem forms_equivalent :
    (FirstForm ↔ SecondForm) ∧ (FirstFormPoset ↔ SecondForm) :=
  ⟨⟨fun h ↦ secondForm_of_firstFormPoset (firstFormPoset_of_firstForm h),
    firstForm_of_secondForm⟩,
   ⟨secondForm_of_firstFormPoset,
    fun h ↦ firstFormPoset_of_firstForm (firstForm_of_secondForm h)⟩⟩

end Kourovka322
