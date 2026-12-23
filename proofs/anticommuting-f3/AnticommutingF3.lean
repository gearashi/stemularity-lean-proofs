module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic

@[expose] public section

/-!
# Pairwise anticommuting invertible symmetric 4 x 4 matrices (TheoremDB P3590)

The largest family of invertible symmetric `4 × 4` matrices over `F_3 = ZMod 3` in which every two
distinct members satisfy `A * B = -(B * A)` has exactly three members. The proof works over every
field in which `2 ≠ 0`.

Upper bound: from four such matrices `A 0, ..., A 3` form the six products `A i * A j` (`i < j`) and
`A 0 * A 1 * A 2`. All seven are skew-symmetric. Conjugation by the `A k` multiplies each of them by
a sign, and no two have the same four signs, so they are linearly independent. But skew-symmetric
`4 × 4` matrices are determined by six entries.
-/

namespace AnticommutingF3

open Matrix

/-- `F` is a family of invertible symmetric `4 × 4` matrices, every two distinct members of which
anticommute. -/
def IsAnticommutingFamily {K : Type*} [Field K] (F : Set (Matrix (Fin 4) (Fin 4) K)) : Prop :=
  (∀ A ∈ F, Aᵀ = A ∧ IsUnit A) ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A * B = -(B * A)

section General

variable {K : Type*} [Field K]

/-- Nonzero vectors that are eigenvectors of every `T k`, with eigenvalues that separate any two of
them, are linearly independent. -/
theorem sum_eq_zero_of_separated {V ι κ : Type*} [AddCommGroup V] [Module K V] [DecidableEq ι]
    (v : ι → V) (T : κ → V →ₗ[K] V) (e : κ → ι → K) (hv : ∀ i, v i ≠ 0)
    (hT : ∀ k i, T k (v i) = e k i • v i) (hsep : ∀ i j, i ≠ j → ∃ k, e k i ≠ e k j)
    (s : Finset ι) : ∀ g : ι → K, ∑ i ∈ s, g i • v i = 0 → ∀ i ∈ s, g i = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro g hg
    have hs : ∀ j ∈ s, g j = 0 := by
      intro j hj
      obtain ⟨k, hk⟩ := hsep j a (fun h => ha (h ▸ hj))
      have h1 : ∑ i ∈ insert a s, (g i * e k i) • v i = 0 := by
        have := congrArg (T k) hg
        simpa [map_sum, hT, smul_smul] using this
      have h2 : ∑ i ∈ insert a s, (g i * e k a) • v i = 0 := by
        have := congrArg (fun x => e k a • x) hg
        simpa [Finset.smul_sum, smul_smul, mul_comm] using this
      have h3 : ∑ i ∈ s, (g i * (e k i - e k a)) • v i = 0 := by
        have := sub_eq_zero.mpr (h1.trans h2.symm)
        rw [← Finset.sum_sub_distrib, Finset.sum_insert ha] at this
        simpa [mul_sub, sub_smul] using this
      have h4 := ih _ h3 j hj
      exact (mul_eq_zero.mp h4).resolve_right (sub_ne_zero.mpr hk)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · rw [Finset.sum_insert ha, Finset.sum_eq_zero (fun j hj => by rw [hs j hj, zero_smul]),
        add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right (hv i)
    · exact hs i hi

/-- Sign picked up when `A k` is moved past `A i`. -/
def sgn (k i : Fin 4) : ℤ := if k = i then 1 else -1

/-- Signs picked up when `A k` is moved past the seven products. -/
def sgnProd (k : Fin 4) : Fin 7 → ℤ :=
  ![sgn k 0 * sgn k 1, sgn k 0 * sgn k 2, sgn k 0 * sgn k 3, sgn k 1 * sgn k 2,
    sgn k 1 * sgn k 3, sgn k 2 * sgn k 3, sgn k 0 * sgn k 1 * sgn k 2]

theorem sgnProd_separates : ∀ i j : Fin 7, i ≠ j →
    ∃ k, sgnProd k i - sgnProd k j = 2 ∨ sgnProd k i - sgnProd k j = -2 := by decide

theorem mul_past {M X Y : Matrix (Fin 4) (Fin 4) K} {a b : ℤ}
    (hX : M * X = (a : K) • (X * M)) (hY : M * Y = (b : K) • (Y * M)) :
    M * (X * Y) = ((a * b : ℤ) : K) • (X * Y * M) := by
  rw [← mul_assoc, hX, smul_mul_assoc, mul_assoc, hY, mul_smul_comm, smul_smul, mul_assoc]
  push_cast; rfl

/-- The seven products used in the upper bound. -/
def prods (A : Fin 4 → Matrix (Fin 4) (Fin 4) K) : Fin 7 → Matrix (Fin 4) (Fin 4) K :=
  ![A 0 * A 1, A 0 * A 2, A 0 * A 3, A 1 * A 2, A 1 * A 3, A 2 * A 3, A 0 * A 1 * A 2]

/-- No four invertible symmetric `4 × 4` matrices over a field with `2 ≠ 0` anticommute pairwise. -/
theorem no_four (h2 : (2 : K) ≠ 0) (A : Fin 4 → Matrix (Fin 4) (Fin 4) K)
    (hs : ∀ i, (A i)ᵀ = A i) (hu : ∀ i, IsUnit (A i))
    (ha : ∀ i j, i ≠ j → A i * A j = -(A j * A i)) : False := by
  have hdet : ∀ i, IsUnit (A i).det := fun i => (Matrix.isUnit_iff_isUnit_det _).mp (hu i)
  have hc : ∀ k i, A k * A i = (sgn k i : K) • (A i * A k) := by
    intro k i
    by_cases h : k = i
    · subst h; simp [sgn]
    · rw [ha k i h]; simp [sgn, h]
  have hP : ∀ k i, A k * prods A i = (sgnProd k i : K) • (prods A i * A k) := by
    intro k i
    fin_cases i
    · exact mul_past (hc k 0) (hc k 1)
    · exact mul_past (hc k 0) (hc k 2)
    · exact mul_past (hc k 0) (hc k 3)
    · exact mul_past (hc k 1) (hc k 2)
    · exact mul_past (hc k 1) (hc k 3)
    · exact mul_past (hc k 2) (hc k 3)
    · exact mul_past (mul_past (hc k 0) (hc k 1)) (hc k 2)
  have hunit : ∀ i, IsUnit (prods A i) := by
    intro i
    fin_cases i
    · exact (hu 0).mul (hu 1)
    · exact (hu 0).mul (hu 2)
    · exact (hu 0).mul (hu 3)
    · exact (hu 1).mul (hu 2)
    · exact (hu 1).mul (hu 3)
    · exact (hu 2).mul (hu 3)
    · exact ((hu 0).mul (hu 1)).mul (hu 2)
  have hpair : ∀ i j, i ≠ j → (A i * A j)ᵀ = -(A i * A j) := by
    intro i j hij
    rw [transpose_mul, hs, hs, ha j i hij.symm]
  have hskew : ∀ i, (prods A i)ᵀ = -prods A i := by
    intro i
    fin_cases i
    · exact hpair 0 1 (by decide)
    · exact hpair 0 2 (by decide)
    · exact hpair 0 3 (by decide)
    · exact hpair 1 2 (by decide)
    · exact hpair 1 3 (by decide)
    · exact hpair 2 3 (by decide)
    · change (A 0 * A 1 * A 2)ᵀ = -(A 0 * A 1 * A 2)
      rw [transpose_mul, hs, hpair 0 1 (by decide), mul_neg, ← mul_assoc, ha 2 0 (by decide),
        neg_mul, mul_assoc (A 0), ha 2 1 (by decide), mul_neg, ← mul_assoc, neg_neg]
  -- the six entries above the diagonal
  let φ : Matrix (Fin 4) (Fin 4) K →ₗ[K] (Fin 6 → K) :=
    { toFun := fun M => ![M 0 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 3]
      map_add' := by intro M N; ext i; fin_cases i <;> rfl
      map_smul' := by intro c M; ext i; fin_cases i <;> rfl }
  have hφ : ∀ M : Matrix (Fin 4) (Fin 4) K, Mᵀ = -M → φ M = 0 → M = 0 := by
    intro M hM h0
    have e : ∀ i j, M j i = -M i j := fun i j => congrFun (congrFun hM i) j
    have hd : ∀ i, M i i = 0 := by
      intro i
      have h := e i i
      have : (2 : K) * M i i = 0 := by linear_combination h
      exact (mul_eq_zero.mp this).resolve_left h2
    have c0 : M 0 1 = 0 := congrFun h0 0
    have c1 : M 0 2 = 0 := congrFun h0 1
    have c2 : M 0 3 = 0 := congrFun h0 2
    have c3 : M 1 2 = 0 := congrFun h0 3
    have c4 : M 1 3 = 0 := congrFun h0 4
    have c5 : M 2 3 = 0 := congrFun h0 5
    have d0 : M 1 0 = 0 := by rw [e 0 1, c0, neg_zero]
    have d1 : M 2 0 = 0 := by rw [e 0 2, c1, neg_zero]
    have d2 : M 3 0 = 0 := by rw [e 0 3, c2, neg_zero]
    have d3 : M 2 1 = 0 := by rw [e 1 2, c3, neg_zero]
    have d4 : M 3 1 = 0 := by rw [e 1 3, c4, neg_zero]
    have d5 : M 3 2 = 0 := by rw [e 2 3, c5, neg_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact hd _ | assumption
  let T : Fin 4 → Matrix (Fin 4) (Fin 4) K →ₗ[K] Matrix (Fin 4) (Fin 4) K :=
    fun k => LinearMap.mulLeft K (A k) ∘ₗ LinearMap.mulRight K (A k)⁻¹
  have hT : ∀ k i, T k (prods A i) = (sgnProd k i : K) • prods A i := by
    intro k i
    change A k * (prods A i * (A k)⁻¹) = _
    rw [← mul_assoc, hP, smul_mul_assoc, mul_assoc, Matrix.mul_nonsing_inv _ (hdet k), mul_one]
  have hsep : ∀ i j : Fin 7, i ≠ j → ∃ k, (sgnProd k i : K) ≠ (sgnProd k j : K) := by
    intro i j hij
    obtain ⟨k, hk⟩ := sgnProd_separates i j hij
    refine ⟨k, fun h => h2 ?_⟩
    rcases hk with hk | hk
    · have := congrArg (Int.cast : ℤ → K) hk
      push_cast at this
      rw [h, sub_self] at this
      exact this.symm
    · have := congrArg (Int.cast : ℤ → K) hk
      push_cast at this
      rw [h, sub_self] at this
      exact neg_eq_zero.mp this.symm
  have hli : LinearIndependent K (fun i => φ (prods A i)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : ∑ i, g i • prods A i = 0 := by
      apply hφ
      · simp [Matrix.transpose_sum, hskew]
      · simpa [map_sum] using hg
    exact sum_eq_zero_of_separated (prods A) T (fun k i => (sgnProd k i : K))
      (fun i => (hunit i).ne_zero) hT hsep Finset.univ g h0 i (Finset.mem_univ i)
  have := hli.fintype_card_le_finrank
  simp at this

/-- Upper bound for families of any kind (also infinite ones). -/
theorem encard_le_three (h2 : (2 : K) ≠ 0) {F : Set (Matrix (Fin 4) (Fin 4) K)}
    (hF : IsAnticommutingFamily F) : F.encard ≤ 3 := by
  by_contra hlt
  have h4 : ((4 : ℕ) : ℕ∞) ≤ F.encard := by
    have := Order.add_one_le_of_lt (not_le.mp hlt)
    exact_mod_cast this
  obtain ⟨G, hGF, hG⟩ := Set.exists_subset_encard_eq h4
  have hfin : G.Finite := Set.finite_of_encard_eq_coe hG
  have hcard : hfin.toFinset.card = 4 := by
    have := hfin.encard_eq_coe_toFinset_card
    rw [hG] at this
    exact_mod_cast this.symm
  let f := (hfin.toFinset.equivFinOfCardEq hcard).symm
  have hm : ∀ i, (f i : Matrix (Fin 4) (Fin 4) K) ∈ F := fun i =>
    hGF (hfin.mem_toFinset.mp (f i).2)
  exact no_four h2 (fun i => (f i : Matrix (Fin 4) (Fin 4) K)) (fun i => (hF.1 _ (hm i)).1)
    (fun i => (hF.1 _ (hm i)).2) (fun i j hij => hF.2 _ (hm i) _ (hm j)
      (fun h => hij (f.injective (Subtype.ext h))))

end General

/-- The family of three from the TheoremDB record: `X ⊗ I`, `Z ⊗ I`, `J ⊗ J`, over `F_3`. -/
def W1 : Matrix (Fin 4) (Fin 4) (ZMod 3) := !![0,0,1,0; 0,0,0,1; 1,0,0,0; 0,1,0,0]
@[inherit_doc W1]
def W2 : Matrix (Fin 4) (Fin 4) (ZMod 3) := !![1,0,0,0; 0,1,0,0; 0,0,-1,0; 0,0,0,-1]
@[inherit_doc W1]
def W3 : Matrix (Fin 4) (Fin 4) (ZMod 3) := !![0,0,0,1; 0,0,-1,0; 0,-1,0,0; 1,0,0,0]

theorem W_family : IsAnticommutingFamily ({W1, W2, W3} : Set (Matrix (Fin 4) (Fin 4) (ZMod 3))) := by
  have s1 : W1 * W1 = 1 := by decide
  have s2 : W2 * W2 = 1 := by decide
  have s3 : W3 * W3 = 1 := by decide
  refine ⟨?_, ?_⟩
  · rintro A (rfl | rfl | rfl)
    · exact ⟨by decide, IsUnit.of_mul_eq_one _ s1⟩
    · exact ⟨by decide, IsUnit.of_mul_eq_one _ s2⟩
    · exact ⟨by decide, IsUnit.of_mul_eq_one _ s3⟩
  · rintro A (rfl | rfl | rfl) B (rfl | rfl | rfl) h
    all_goals first | exact absurd rfl h | decide

/-- **TheoremDB P3590.** The largest size of a family of invertible symmetric `4 × 4` matrices over
`F_3` such that `A * B = -(B * A)` for every two distinct members is `3`. -/
theorem theoremdb_P3590 :
    IsGreatest {n : ℕ | ∃ F : Finset (Matrix (Fin 4) (Fin 4) (ZMod 3)), F.card = n ∧
      (∀ A ∈ F, Aᵀ = A ∧ IsUnit A) ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → A * B = -(B * A)} 3 := by
  constructor
  · refine ⟨{W1, W2, W3}, by decide, ?_⟩
    have h := W_family
    simpa [IsAnticommutingFamily] using h
  · rintro n ⟨F, rfl, h⟩
    have : IsAnticommutingFamily (F : Set (Matrix (Fin 4) (Fin 4) (ZMod 3))) := by
      simpa [IsAnticommutingFamily] using h
    have := encard_le_three (by decide) this
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this

end AnticommutingF3
