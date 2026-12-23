module

public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.Module.LinearMap.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# The largest dimension of a ternary self-orthogonal code of length 14 with minimum distance ≥ 9

TheoremDB statement P3584: "Determine the largest dimension `k` of a ternary linear self-orthogonal
code with length 14 and minimum distance at least 9."  The answer is `3`.

* `isGreatest_dimension`        : `3` is the largest `k` for which such a code of dimension `k` exists.
* `isGreatest_dimension_linear` : the same without the condition "self-orthogonal".
* `finrank_le_three`            : the upper bound, for every ternary linear code.
* `simplexCode`                 : the ternary simplex code `[13, 3, 9]` with a zero coordinate added.

Idea of the upper bound.  Let `z` be the number of zeros of a word.  A nonzero word has
`0 ≤ z ≤ 5`, so `z * (z - 5) ≤ 0`, and the zero word gives `14 * 9 = 126`.  Counting zeros by
coordinates and by pairs of coordinates shows that the sum of `z * (z - 5)` over the code is at least
`14 * 3 ^ k / 9`.  So `3 ^ k ≤ 81`.  If `3 ^ k = 81`, equality holds everywhere, every nonzero word has
`0` or `5` zeros, and the number of all zeros, `14 * 27 = 378`, would be `14` modulo `5`.  It is not.
-/

open Finset Module

namespace Ternary14

/-- A ternary linear code of length `n`: a subspace of `F_3^n`. -/
abbrev Code (n : ℕ) := Submodule (ZMod 3) (Fin n → ZMod 3)

/-- The orthogonal complement of a code for the standard dot product. -/
def dual {n : ℕ} (C : Code n) : Code n where
  carrier := {y | ∀ x ∈ C, x ⬝ᵥ y = 0}
  zero_mem' := by intro x _; simp
  add_mem' := by
    intro a b ha hb x hx
    rw [dotProduct_add, ha x hx, hb x hx, add_zero]
  smul_mem' := by
    intro c a ha x hx
    rw [dotProduct_smul, ha x hx, smul_zero]

/-- A code is self-orthogonal when it is contained in its orthogonal complement. -/
def SelfOrthogonal {n : ℕ} (C : Code n) : Prop := C ≤ dual C

/-- Any two different codewords differ in at least `d` coordinates. -/
def MinDistGE {n : ℕ} (C : Code n) (d : ℕ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y

theorem selfOrthogonal_iff {n : ℕ} (C : Code n) :
    SelfOrthogonal C ↔ ∀ x ∈ C, ∀ y ∈ C, x ⬝ᵥ y = 0 :=
  ⟨fun h x hx _ hy => h hy x hx, fun h _ hy x hx => h x hx _ hy⟩

/-- For a linear code the distance condition is a condition on the weights of nonzero words. -/
theorem minDistGE_iff {n : ℕ} (C : Code n) (d : ℕ) :
    MinDistGE C d ↔ ∀ x ∈ C, x ≠ 0 → d ≤ hammingNorm x := by
  constructor
  · intro h x hx hx0
    simpa using h x hx 0 C.zero_mem hx0
  · intro h x hx y hy hxy
    rw [hammingDist_eq_hammingNorm]
    exact h _ (C.add_mem (C.neg_mem hx) hy) (fun h0 => hxy (neg_add_eq_zero.1 h0))

/-! ### The code of dimension three -/

/-- Generator matrix of the simplex code `[13, 3, 9]` with a zero coordinate added. -/
def G : Matrix (Fin 3) (Fin 14) (ZMod 3) :=
  !![1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0;
     0, 0, 0, 1, 1, 1, 2, 2, 2, 1, 1, 1, 0, 0;
     0, 1, 2, 0, 1, 2, 0, 1, 2, 0, 1, 2, 1, 0]

/-- The code spanned by the rows of `G`. -/
def simplexCode : Code 14 := LinearMap.range G.vecMulLinear

theorem weight_G : ∀ a : Fin 3 → ZMod 3, a ≠ 0 → hammingNorm (Matrix.vecMul a G) = 9 := by
  decide +kernel

theorem G_mul_transpose : G * G.transpose = 0 := by decide +kernel

theorem finrank_simplexCode : finrank (ZMod 3) simplexCode = 3 := by
  have hinj : Function.Injective G.vecMulLinear := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    by_contra h0
    have h := weight_G a h0
    rw [Matrix.vecMulLinear_apply] at ha
    rw [ha, hammingNorm_zero] at h
    omega
  rw [simplexCode, LinearMap.finrank_range_of_inj hinj]
  simp

theorem selfOrthogonal_simplexCode : SelfOrthogonal simplexCode := by
  rw [selfOrthogonal_iff]
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [Matrix.vecMulLinear_apply, Matrix.vecMulLinear_apply, ← Matrix.mulVec_transpose G b,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, G_mul_transpose, Matrix.vecMul_zero,
    zero_dotProduct]

theorem minDistGE_simplexCode : MinDistGE simplexCode 9 := by
  rw [minDistGE_iff]
  rintro _ ⟨a, rfl⟩ h
  have ha : a ≠ 0 := by rintro rfl; exact h (map_zero _)
  exact (weight_G a ha).ge

/-! ### Weights and zeros -/

/-- The number of zero coordinates of a word. -/
def zeros (x : Fin 14 → ZMod 3) : ℤ := ∑ i, if x i = 0 then 1 else 0

theorem zeros_add_hammingNorm (x : Fin 14 → ZMod 3) : zeros x + hammingNorm x = 14 := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 14))) (fun i => x i = 0)
  rw [zeros, Finset.sum_boole, hammingNorm]
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h

/-- A nonzero word of a code with minimum distance at least `9` has at most five zeros. -/
theorem zeros_bounds {C : Code 14} (hd : MinDistGE C 9)
    {x : Fin 14 → ZMod 3} (hx : x ∈ C) (h0 : x ≠ 0) : 0 ≤ zeros x ∧ zeros x ≤ 5 := by
  have h1 := (minDistGE_iff C 9).1 hd x hx h0
  have h3 := zeros_add_hammingNorm x
  have h4 : 0 ≤ zeros x := Finset.sum_nonneg (fun i _ => by split_ifs <;> simp)
  omega

/-! ### Counting codewords that vanish at one or two coordinates -/

section Counting

variable (C : Code 14)

/-- The `i`-th coordinate as a linear form on the code. -/
def coord (i : Fin 14) : C →ₗ[ZMod 3] ZMod 3 := (LinearMap.proj i).comp C.subtype

@[simp] theorem coord_apply (i : Fin 14) (x : C) : coord C i x = (x : Fin 14 → ZMod 3) i := rfl

open Classical in
/-- The number of codewords that vanish at both `i` and `j`. -/
noncomputable def cnt (i j : Fin 14) : ℤ :=
  ∑ x : C, (if (x : Fin 14 → ZMod 3) i = 0 then (1 : ℤ) else 0) *
    (if (x : Fin 14 → ZMod 3) j = 0 then 1 else 0)

theorem cnt_eq (i j : Fin 14) :
    cnt C i j = (3 : ℤ) ^ finrank (ZMod 3) (LinearMap.ker ((coord C i).prod (coord C j))) := by
  classical
  have h : Fintype.card (LinearMap.ker ((coord C i).prod (coord C j))) =
      3 ^ finrank (ZMod 3) (LinearMap.ker ((coord C i).prod (coord C j))) := by
    simpa using Module.card_eq_pow_finrank (K := ZMod 3)
      (V := LinearMap.ker ((coord C i).prod (coord C j)))
  have h2 : cnt C i j = (Fintype.card (LinearMap.ker ((coord C i).prod (coord C j))) : ℤ) := by
    rw [cnt, Fintype.card_subtype, ← Finset.sum_boole]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h1 : (x : Fin 14 → ZMod 3) i = 0 <;> by_cases h2 : (x : Fin 14 → ZMod 3) j = 0 <;>
      simp [h1, h2]
  rw [h2, h]; push_cast; rfl

/-- At least one ninth of the words vanish at two given coordinates. -/
theorem le_cnt (i j : Fin 14) : (3 : ℤ) ^ finrank (ZMod 3) C ≤ 9 * cnt C i j := by
  have h := LinearMap.finrank_range_add_finrank_ker ((coord C i).prod (coord C j))
  have h2 := Submodule.finrank_le (LinearMap.range ((coord C i).prod (coord C j)))
  rw [Module.finrank_prod, Module.finrank_self] at h2
  rw [cnt_eq, show (9 : ℤ) = 3 ^ 2 by norm_num, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem ker_diag (i : Fin 14) :
    LinearMap.ker ((coord C i).prod (coord C i)) = LinearMap.ker (coord C i) := by
  ext x; simp

/-- Exactly one third of the words vanish at a coordinate that is not identically zero. -/
theorem cnt_diag {i : Fin 14} (hi : coord C i ≠ 0) :
    3 * cnt C i i = (3 : ℤ) ^ finrank (ZMod 3) C := by
  have h := LinearMap.finrank_range_add_finrank_ker (coord C i)
  have h2 : finrank (ZMod 3) (LinearMap.range (coord C i)) = 1 := by
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hi), finrank_top, Module.finrank_self]
  rw [cnt_eq, ker_diag, ← h, h2, pow_add, pow_one]

/-- At least one third of the words vanish at any coordinate. -/
theorem le_cnt_diag (i : Fin 14) : (3 : ℤ) ^ finrank (ZMod 3) C ≤ 3 * cnt C i i := by
  by_cases hi : coord C i = 0
  · rw [cnt_eq, ker_diag, hi, LinearMap.ker_zero, finrank_top]
    have : (0 : ℤ) < 3 ^ finrank (ZMod 3) C := by positivity
    omega
  · exact (cnt_diag C hi).ge

theorem cnt_diag_of_zero {i : Fin 14} (hi : coord C i = 0) :
    cnt C i i = (3 : ℤ) ^ finrank (ZMod 3) C := by
  rw [cnt_eq, ker_diag, hi, LinearMap.ker_zero, finrank_top]

open Classical in
theorem card_code : (Fintype.card C : ℤ) = 3 ^ finrank (ZMod 3) C := by
  have h := Module.card_eq_pow_finrank (K := ZMod 3) (V := C)
  rw [ZMod.card] at h
  exact_mod_cast h

open Classical in
theorem sum_zeros : ∑ x : C, zeros x = ∑ i, cnt C i i := by
  simp only [zeros, cnt]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp

open Classical in
theorem sum_zeros_sq : ∑ x : C, zeros x * zeros x = ∑ i, ∑ j, cnt C i j := by
  simp only [zeros, cnt, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

end Counting

/-! ### The upper bound -/

/-- A ternary linear code of length `14` with minimum distance at least `9` has dimension at most
`3`. -/
theorem finrank_le_three {C : Code 14} (hd : MinDistGE C 9) : finrank (ZMod 3) C ≤ 3 := by
  classical
  by_contra hk
  set M : ℤ := 3 ^ finrank (ZMod 3) C with hM
  have hM81 : 81 ≤ M := by
    have : (3 : ℤ) ^ 4 ≤ 3 ^ finrank (ZMod 3) C := pow_le_pow_right₀ (by norm_num) (by omega)
    simpa [hM] using this
  have hz0 : zeros ((0 : C) : Fin 14 → ZMod 3) = 14 := by simp [zeros]
  have hz : ∀ x : C, x ≠ 0 → 0 ≤ zeros (x : Fin 14 → ZMod 3) ∧ zeros (x : Fin 14 → ZMod 3) ≤ 5 :=
    fun x hx => zeros_bounds hd x.2 (fun h => hx (Subtype.ext h))
  have hcard : ∑ _x : C, (1 : ℤ) = M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, card_code]
  -- no coordinate is identically zero
  have hne : ∀ i, coord C i ≠ 0 := by
    intro i hi
    have h1 : ∑ x : C, zeros (x : Fin 14 → ZMod 3) ≤ 5 * M + 9 := by
      calc ∑ x : C, zeros (x : Fin 14 → ZMod 3)
          ≤ ∑ x : C, (5 * 1 + if x = 0 then 9 else 0) := by
            refine Finset.sum_le_sum fun x _ => ?_
            by_cases hx : x = 0
            · subst hx; rw [hz0]; simp
            · simpa [hx] using (hz x hx).2
        _ = 5 * M + 9 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, hcard]; simp
    have h2 : 16 * M ≤ 3 * ∑ j, cnt C j j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), cnt_diag_of_zero C hi, ← hM, mul_add,
        Finset.mul_sum]
      have h3 : ∑ j ∈ univ.erase i, M ≤ ∑ j ∈ univ.erase i, 3 * cnt C j j :=
        Finset.sum_le_sum fun j _ => le_cnt_diag C j
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h3
      push_cast at h3
      linarith
    rw [← sum_zeros] at h2
    linarith
  -- the sum of z * (z - 5), estimated word by word
  have hle : ∀ x ∈ (univ : Finset C),
      zeros (x : Fin 14 → ZMod 3) * (zeros (x : Fin 14 → ZMod 3) - 5) ≤ if x = 0 then 126 else 0 := by
    intro x _
    by_cases hx : x = 0
    · subst hx; rw [hz0]; norm_num
    · rw [ite_eq_right hx]
      exact mul_nonpos_of_nonneg_of_nonpos (hz x hx).1 (by linarith [(hz x hx).2])
  have h126 : ∑ x : C, (if x = 0 then (126 : ℤ) else 0) = 126 := by simp
  -- the same sum counted by coordinates
  have hB : ∑ x : C, zeros (x : Fin 14 → ZMod 3) * (zeros (x : Fin 14 → ZMod 3) - 5) =
      (∑ i, ∑ j, cnt C i j) - 5 * (∑ i, cnt C i i) := by
    rw [← sum_zeros_sq, ← sum_zeros, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hdiag : 3 * ∑ i, cnt C i i = 14 * M := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i _ => cnt_diag C (hne i)]
    simp [hM]
  have hpairs : 224 * M ≤ 9 * ∑ i, ∑ j, cnt C i j := by
    have h1 : ∀ i, 16 * M ≤ 9 * ∑ j, cnt C i j := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mul_add, Finset.mul_sum]
      have h3 : ∑ j ∈ univ.erase i, M ≤ ∑ j ∈ univ.erase i, 9 * cnt C i j :=
        Finset.sum_le_sum fun j _ => le_cnt C i j
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h3
      push_cast at h3
      have h4 := cnt_diag C (hne i)
      linarith
    rw [Finset.mul_sum]
    calc 224 * M = ∑ _i : Fin 14, 16 * M := by simp; ring
      _ ≤ _ := Finset.sum_le_sum fun i _ => h1 i
  have hA := Finset.sum_le_sum hle
  rw [h126] at hA
  -- so the code has exactly 81 words and every estimate is an equality
  have hM81' : M = 81 := by linarith
  have heq : ∑ x : C, zeros (x : Fin 14 → ZMod 3) * (zeros (x : Fin 14 → ZMod 3) - 5) =
      ∑ x : C, (if x = 0 then (126 : ℤ) else 0) := by
    rw [h126]; linarith
  have hall := (Finset.sum_eq_sum_iff_of_le hle).1 heq
  -- every nonzero word has 0 or 5 zeros, which is impossible modulo 5
  have hdvd : (5 : ℤ) ∣ ∑ x : C, (zeros (x : Fin 14 → ZMod 3) - if x = 0 then 14 else 0) := by
    refine Finset.dvd_sum fun x hx => ?_
    by_cases h0 : x = 0
    · subst h0; rw [hz0]; simp
    · have h := hall x hx
      rw [ite_eq_right h0, mul_eq_zero] at h
      rw [ite_eq_right h0]
      omega
  rw [Finset.sum_sub_distrib, sum_zeros, Finset.sum_ite_eq' univ (0 : C),
    ite_eq_left (Finset.mem_univ _)] at hdvd
  omega

/-! ### The answer -/

/-- **Answer to TheoremDB P3584.**  The largest dimension of a ternary linear self-orthogonal code
of length `14` with minimum distance at least `9` is `3`. -/
theorem isGreatest_dimension :
    IsGreatest {k : ℕ | ∃ C : Submodule (ZMod 3) (Fin 14 → ZMod 3),
      finrank (ZMod 3) C = k ∧ SelfOrthogonal C ∧ MinDistGE C 9} 3 :=
  ⟨⟨simplexCode, finrank_simplexCode, selfOrthogonal_simplexCode, minDistGE_simplexCode⟩,
    fun _ ⟨_, hk, _, hd⟩ => hk ▸ finrank_le_three hd⟩

/-- The value is the same when self-orthogonality is not required. -/
theorem isGreatest_dimension_linear :
    IsGreatest {k : ℕ | ∃ C : Submodule (ZMod 3) (Fin 14 → ZMod 3),
      finrank (ZMod 3) C = k ∧ MinDistGE C 9} 3 :=
  ⟨⟨simplexCode, finrank_simplexCode, minDistGE_simplexCode⟩,
    fun _ ⟨_, hk, hd⟩ => hk ▸ finrank_le_three hd⟩

end Ternary14
