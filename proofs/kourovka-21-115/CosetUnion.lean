module

public import Mathlib

@[expose] public section

/-!
# Kourovka Notebook 21.115: the complement of a union of cosets

Question (B. Sambale, 21st issue, 2026).  Let `C₁, …, Cₙ` be (left or right) cosets of a
finite group `G` such that `U := C₁ ∪ ⋯ ∪ Cₙ` is not `G`.  Is it always true that
`|G \ U| ≥ |G| / 2ⁿ`?

Answer: yes (`kourovka_21_115`), and the constant is attained for every `n`
(`kourovka_21_115_sharp`).

The proof goes through the stronger covering statement of B. Sambale (arXiv:2609.09052v1,
Theorem 1), valid for every group, finite or not: `G` is a union of at most `2ⁿ` left
translates of `G \ U` (`exists_translates_cover`).  The argument here is a short rank
argument.  Fix `a ∉ U`, choose for each `i` an injection `λᵢ` of the left cosets of `Hᵢ` into a
field `K`, and look at the functions `rₓ(y) = ∏ᵢ (λᵢ(y Hᵢ) - λᵢ(x gᵢ Hᵢ))`.  They span a space of
dimension at most `2ⁿ`, and `rₓ(y) ≠ 0` exactly when `x⁻¹ y ∉ U`.  If `T` indexes a basis of that
space chosen among the `rₓ`, then every `y` satisfies `r_t(y) ≠ 0` for some `t ∈ T`, because
`rₓ(y) ≠ 0` for `x = y a⁻¹`.
-/

open scoped Pointwise

namespace CosetUnion

/-- `S` is a left coset `g H` or a right coset `H g` of some subgroup `H` of `G`. -/
def IsLeftOrRightCoset {G : Type*} [Group G] (S : Set G) : Prop :=
  ∃ (H : Subgroup G) (g : G), S = g • (H : Set G) ∨ S = MulOpposite.op g • (H : Set G)

/-- The definition spelled out with elements: `S = {g h | h ∈ H}` or `S = {h g | h ∈ H}`. -/
theorem isLeftOrRightCoset_iff {G : Type*} [Group G] (S : Set G) :
    IsLeftOrRightCoset S ↔ ∃ (H : Subgroup G) (g : G),
      S = {x | ∃ h ∈ H, g * h = x} ∨ S = {x | ∃ h ∈ H, h * g = x} :=
  Iff.rfl

/-- Every left or right coset is a left coset (of a possibly different subgroup). -/
theorem IsLeftOrRightCoset.exists_left {G : Type*} [Group G] {S : Set G}
    (hS : IsLeftOrRightCoset S) :
    ∃ (H : Subgroup G) (g : G), ∀ x, x ∈ S ↔ g⁻¹ * x ∈ H := by
  obtain ⟨H, g, rfl | rfl⟩ := hS
  · exact ⟨H, g, fun x => by simp [Set.mem_smul_set_iff_inv_smul_mem]⟩
  · refine ⟨H.comap (MulAut.conj g).toMonoidHom, g, fun x => ?_⟩
    simp [Set.mem_smul_set_iff_inv_smul_mem]

/-- Rank argument.  If the functions `r x`, `x ∈ X`, lie in the span of `N` functions, then at
most `N` of them suffice to be nonzero wherever some `r x` is nonzero. -/
theorem exists_finset_nonvanishing {X Y K ι : Type*} [Field K] [Fintype ι]
    (r : X → Y → K) (φ : ι → Y → K)
    (hr : ∀ x, r x ∈ Submodule.span K (Set.range φ)) :
    ∃ T : Finset X, T.card ≤ Fintype.card ι ∧
      ∀ y, (∃ x, r x y ≠ 0) → ∃ t ∈ T, r t y ≠ 0 := by
  classical
  have hle : Submodule.span K (Set.range r) ≤ Submodule.span K (Set.range φ) :=
    Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact hr x)
  have : FiniteDimensional K (Submodule.span K (Set.range φ)) :=
    FiniteDimensional.span_of_finite K (Set.finite_range φ)
  have : FiniteDimensional K (Submodule.span K (Set.range r)) :=
    Submodule.finiteDimensional_of_le hle
  obtain ⟨f, hf, hspan, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range r)
  choose g hg using hf
  refine ⟨Finset.univ.image g, ?_, ?_⟩
  · calc (Finset.univ.image g).card ≤ Module.finrank K (Submodule.span K (Set.range r)) := by
          simpa using Finset.card_image_le (s := Finset.univ) (f := g)
      _ ≤ Module.finrank K (Submodule.span K (Set.range φ)) := Submodule.finrank_mono hle
      _ ≤ Fintype.card ι := finrank_range_le_card φ
  · rintro y ⟨x, hx⟩
    by_contra hcon
    push Not at hcon
    apply hx
    have hker : Submodule.span K (Set.range f) ≤ LinearMap.ker (LinearMap.proj (R := K)
        (φ := fun _ : Y => K) y) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      have := hcon (g i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      simpa [hg i] using this
    have hmem : r x ∈ Submodule.span K (Set.range f) := by
      rw [hspan]; exact Submodule.subset_span ⟨x, rfl⟩
    simpa using hker hmem

/-- **Sambale's covering theorem** (arXiv:2609.09052v1, Theorem 1), for every group: if `n` left or
right cosets do not cover `G`, then at most `2ⁿ` left translates of the complement cover `G`. -/
theorem exists_translates_cover {G : Type*} [Group G] {n : ℕ} (C : Fin n → Set G)
    (hC : ∀ i, IsLeftOrRightCoset (C i)) (hU : (⋃ i, C i) ≠ Set.univ) :
    ∃ T : Finset G, T.card ≤ 2 ^ n ∧ (⋃ t ∈ T, t • (⋃ i, C i)ᶜ) = Set.univ := by
  classical
  choose H g hH using fun i => (hC i).exists_left
  obtain ⟨a, ha⟩ := (Set.ne_univ_iff_exists_notMem _).1 hU
  -- a field with room for an injective labelling of all cosets
  let K := FractionRing (MvPolynomial G ℚ)
  let l : (i : Fin n) → G → K := fun i x =>
    algebraMap (MvPolynomial G ℚ) K (MvPolynomial.X (x : G ⧸ H i).out)
  have hl : ∀ i x y, l i x = l i y ↔ x⁻¹ * y ∈ H i := by
    intro i x y
    rw [← QuotientGroup.eq]
    constructor
    · intro h
      exact Quotient.out_injective
        (MvPolynomial.X_injective (IsFractionRing.injective (MvPolynomial G ℚ) K h))
    · intro h
      simp only [l, h]
  let r : G → G → K := fun x y => ∏ i, (l i y + -l i (x * g i))
  have hr0 : ∀ x y, r x y ≠ 0 ↔ x⁻¹ * y ∈ (⋃ i, C i)ᶜ := by
    intro x y
    simp only [r, Finset.prod_ne_zero_iff, Finset.mem_univ, true_implies, ← sub_eq_add_neg,
      sub_ne_zero, Set.mem_compl_iff, Set.mem_iUnion, not_exists, hH]
    refine forall_congr' fun i => not_congr ?_
    rw [eq_comm, hl]
    simp [mul_assoc]
  let φ : Finset (Fin n) → G → K := fun s y => ∏ i ∈ s, l i y
  have hr : ∀ x, r x ∈ Submodule.span K (Set.range φ) := by
    intro x
    have : r x = ∑ s : Finset (Fin n), (∏ i ∈ sᶜ, -l i (x * g i)) • φ s := by
      ext y
      simp only [r, φ, Fintype.prod_add, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    rw [this]
    exact Submodule.sum_mem _ fun s _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  obtain ⟨T, hT, hcov⟩ := exists_finset_nonvanishing r φ hr
  refine ⟨T, by simpa using hT, Set.eq_univ_of_forall fun y => ?_⟩
  obtain ⟨t, ht, hty⟩ := hcov y ⟨y * a⁻¹, (hr0 _ _).2 (by simpa using ha)⟩
  simp only [Set.mem_iUnion, exists_prop]
  exact ⟨t, ht, Set.mem_smul_set_iff_inv_smul_mem.2 ((hr0 t y).1 hty)⟩

/-- **Kourovka Notebook 21.115**, answered yes.  If `C₁, …, Cₙ` are left or right cosets in a
finite group `G` whose union is not `G`, then `|G| / 2ⁿ ≤ |G \ (C₁ ∪ ⋯ ∪ Cₙ)|`. -/
theorem kourovka_21_115 {G : Type*} [Group G] [Finite G] {n : ℕ} (C : Fin n → Set G)
    (hC : ∀ i, IsLeftOrRightCoset (C i)) (hU : (⋃ i, C i) ≠ Set.univ) :
    (Nat.card G : ℝ) / 2 ^ n ≤ ((Set.univ \ ⋃ i, C i).ncard : ℝ) := by
  classical
  obtain ⟨T, hT, hcov⟩ := exists_translates_cover C hC hU
  rw [← Set.compl_eq_univ_sdiff]
  have h : Nat.card G ≤ 2 ^ n * ((⋃ i, C i)ᶜ).ncard := by
    calc Nat.card G = (⋃ t ∈ T, t • (⋃ i, C i)ᶜ).ncard := by rw [hcov, Set.ncard_univ]
      _ ≤ ∑ t ∈ T, (t • (⋃ i, C i)ᶜ).ncard := Finset.set_ncard_biUnion_le T _
      _ = T.card * ((⋃ i, C i)ᶜ).ncard := by simp [Set.ncard_smul_set]
      _ ≤ 2 ^ n * ((⋃ i, C i)ᶜ).ncard := Nat.mul_le_mul_right _ hT
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact_mod_cast h

/-- The bound is attained for every `n`: in `(ℤ/2)ⁿ` take `Cᵢ = {x | xᵢ = 1}`. -/
theorem kourovka_21_115_sharp (n : ℕ) :
    ∃ C : Fin n → Set (Multiplicative (Fin n → ZMod 2)),
      (∀ i, IsLeftOrRightCoset (C i)) ∧ (⋃ i, C i) ≠ Set.univ ∧
      ((Set.univ \ ⋃ i, C i).ncard : ℝ) =
        (Nat.card (Multiplicative (Fin n → ZMod 2)) : ℝ) / 2 ^ n := by
  classical
  have h2 : ∀ z : ZMod 2, z ≠ 1 ↔ z = 0 := by decide
  have hcompl : (Set.univ \ ⋃ i : Fin n,
      {x : Multiplicative (Fin n → ZMod 2) | x.toAdd i = 1}) = {1} := by
    ext x
    simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists,
      Set.mem_singleton_iff]
    constructor
    · intro h
      apply Multiplicative.toAdd.injective
      funext i
      simpa using (h2 _).1 (h i)
    · rintro rfl i
      simp
  refine ⟨fun i => {x | x.toAdd i = 1}, fun i => ?_, fun h => ?_, ?_⟩
  · refine ⟨((Pi.evalAddMonoidHom (fun _ : Fin n => ZMod 2) i).toMultiplicative).ker,
      Multiplicative.ofAdd (Pi.single i 1), Or.inl ?_⟩
    ext x
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    simp only [Set.mem_ofPred_eq, smul_eq_mul, SetLike.mem_coe, MonoidHom.mem_ker]
    change x.toAdd i = 1 ↔ (-(Pi.single i 1 : Fin n → ZMod 2) + x.toAdd) i = 0
    simp only [Pi.add_apply, Pi.neg_apply, Pi.single_eq_same]
    generalize x.toAdd i = z
    revert z; decide
  · have h1 : (1 : Multiplicative (Fin n → ZMod 2)) ∈ Set.univ \ ⋃ i : Fin n,
        {x : Multiplicative (Fin n → ZMod 2) | x.toAdd i = 1} := by
      rw [hcompl]; exact Set.mem_singleton _
    exact h1.2 (h ▸ Set.mem_univ _)
  · rw [hcompl]
    simp

end CosetUnion

#print axioms CosetUnion.exists_translates_cover
#print axioms CosetUnion.kourovka_21_115
#print axioms CosetUnion.kourovka_21_115_sharp
