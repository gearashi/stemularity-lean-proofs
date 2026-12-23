/-
TheoremDB P3606: longest orbit of an affine unitriangular map on (Z/4Z)^5.

Question: determine the largest orbit length of `0` under the maps `x ↦ A x + b` on
`(ℤ/4ℤ)^5`, where `A` is upper triangular with every diagonal entry equal to `1`.

Answer: `16` (theorem `p3606`).
-/
module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic

@[expose] public section

namespace P3606

open Matrix Function Polynomial

/-- The space `(ℤ/4ℤ)^5`. -/
abbrev V := Fin 5 → ZMod 4

/-- Upper triangular with every diagonal entry equal to `1`. -/
def IsUpperUnitriangular (A : Matrix (Fin 5) (Fin 5) (ZMod 4)) : Prop :=
  (∀ i j, j < i → A i j = 0) ∧ ∀ i, A i i = 1

/-- The affine map `x ↦ A x + b`. -/
def affineMap (A : Matrix (Fin 5) (Fin 5) (ZMod 4)) (b : V) : V → V :=
  fun x => A *ᵥ x + b

/-- The orbit of `0`: all points `f^n(0)`, `n ≥ 0`. -/
def orbitZero (f : V → V) : Set V := {x | ∃ n : ℕ, f^[n] 0 = x}

/-! ### Upper bound: the sixteenth iterate returns to `0` -/

/-- Entries of the powers of a strictly upper triangular matrix. -/
theorem pow_apply_eq_zero {N : Matrix (Fin 5) (Fin 5) (ZMod 4)}
    (hN : ∀ i j, j ≤ i → N i j = 0) (k : ℕ) :
    ∀ i j : Fin 5, (j : ℕ) < i + k → (N ^ k) i j = 0 := by
  induction k with
  | zero =>
    intro i j h
    rw [pow_zero, one_apply_ne]
    rintro rfl
    omega
  | succ k ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : (l : ℕ) < i + k
    · rw [ih i l hl, zero_mul]
    · rw [hN l j (by rw [Fin.le_def]; omega), mul_zero]

theorem pow_five_eq_zero {N : Matrix (Fin 5) (Fin 5) (ZMod 4)}
    (hN : ∀ i j, j ≤ i → N i j = 0) : N ^ 5 = 0 := by
  ext i j
  exact pow_apply_eq_zero hN 5 i j (by omega)

/-- The points of the orbit of `0` as geometric sums. -/
theorem iterate_zero (A : Matrix (Fin 5) (Fin 5) (ZMod 4)) (b : V) (n : ℕ) :
    (affineMap A b)^[n] 0 = (∑ j ∈ Finset.range n, A ^ j) *ᵥ b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih, affineMap, mulVec_mulVec, Finset.mul_sum,
      Finset.sum_range_succ', add_mulVec, pow_zero, one_mulVec]
    simp only [pow_succ']

/-- `1 + (1+X) + ⋯ + (1+X)^15` lies in the ideal `(4, X^5)` of `ℤ[X]`, because the binomial
coefficients `C(16,1), …, C(16,5) = 16, 120, 560, 1820, 4368` are divisible by `4`. -/
theorem geom_poly : ∑ j ∈ Finset.range 16, (1 + X : ℤ[X]) ^ j =
    4 * (4 + 30 * X + 140 * X ^ 2 + 455 * X ^ 3 + 1092 * X ^ 4) +
      X ^ 5 * (8008 + 11440 * X + 12870 * X ^ 2 + 11440 * X ^ 3 + 8008 * X ^ 4 + 4368 * X ^ 5
        + 1820 * X ^ 6 + 560 * X ^ 7 + 120 * X ^ 8 + 16 * X ^ 9 + X ^ 10) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  ring

theorem geom_sum_eq_zero {A : Matrix (Fin 5) (Fin 5) (ZMod 4)} (hA : IsUpperUnitriangular A) :
    ∑ j ∈ Finset.range 16, A ^ j = 0 := by
  have hN : ∀ i j, j ≤ i → (A - 1) i j = 0 := by
    intro i j h
    rcases h.lt_or_eq with h | rfl
    · rw [Matrix.sub_apply, hA.1 i j h, one_apply_ne h.ne', sub_zero]
    · rw [Matrix.sub_apply, hA.2, one_apply_eq, sub_self]
  have h4 : (4 : Matrix (Fin 5) (Fin 5) (ZMod 4)) = 0 := by decide
  have h := congrArg (aeval (A - 1)) geom_poly
  simpa [map_sum, map_ofNat, pow_five_eq_zero hN, h4] using h

theorem iterate_sixteen {A : Matrix (Fin 5) (Fin 5) (ZMod 4)} (hA : IsUpperUnitriangular A)
    (b : V) : (affineMap A b)^[16] 0 = 0 := by
  rw [iterate_zero, geom_sum_eq_zero hA, zero_mulVec]

/-! ### The number of points of the orbit is the least period of `0` -/

theorem ncard_orbitZero {f : V → V} (hf : 0 < minimalPeriod f 0) :
    (orbitZero f).ncard = minimalPeriod f 0 := by
  have h : orbitZero f = (fun n => f^[n] 0) '' Set.Iio (minimalPeriod f 0) := by
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n % minimalPeriod f 0, Nat.mod_lt _ hf, iterate_mod_minimalPeriod_eq⟩
    · rintro ⟨n, -, rfl⟩
      exact ⟨n, rfl⟩
  rw [h, Set.InjOn.ncard_image iterate_injOn_Iio_minimalPeriod, ← Finset.coe_Iio,
    Set.ncard_coe_finset, Nat.card_Iio]

/-! ### Lower bound: two orbits of length sixteen -/

/-- The full Jordan block. -/
def jordan : Matrix (Fin 5) (Fin 5) (ZMod 4) :=
  !![1, 1, 0, 0, 0;
     0, 1, 1, 0, 0;
     0, 0, 1, 1, 0;
     0, 0, 0, 1, 1;
     0, 0, 0, 0, 1]

/-- The matrix printed on the TheoremDB page. -/
def tdbA : Matrix (Fin 5) (Fin 5) (ZMod 4) :=
  !![1, 3, 2, 2, 1;
     0, 1, 1, 0, 2;
     0, 0, 1, 3, 0;
     0, 0, 0, 1, 2;
     0, 0, 0, 0, 1]

theorem minimalPeriod_eq_sixteen {A : Matrix (Fin 5) (Fin 5) (ZMod 4)} {b : V}
    (hA : IsUpperUnitriangular A) (h8 : (affineMap A b)^[8] 0 ≠ 0) :
    minimalPeriod (affineMap A b) 0 = 16 :=
  minimalPeriod_eq_prime_pow (p := 2) (k := 3) h8 (iterate_sixteen hA b)

theorem jordan_unitriangular : IsUpperUnitriangular jordan := by
  refine ⟨fun i j h => ?_, by decide⟩
  fin_cases i <;> fin_cases j <;> first | rfl | simp at h

theorem tdbA_unitriangular : IsUpperUnitriangular tdbA := by
  refine ⟨fun i j h => ?_, by decide⟩
  fin_cases i <;> fin_cases j <;> first | rfl | simp at h

theorem jordan_period : minimalPeriod (affineMap jordan ![0, 0, 0, 0, 1]) 0 = 16 :=
  minimalPeriod_eq_sixteen jordan_unitriangular (by decide)

theorem tdbA_period : minimalPeriod (affineMap tdbA ![0, 3, 1, 3, 3]) 0 = 16 :=
  minimalPeriod_eq_sixteen tdbA_unitriangular (by decide)

/-! ### The answer -/

theorem minimalPeriod_pos {A : Matrix (Fin 5) (Fin 5) (ZMod 4)} (hA : IsUpperUnitriangular A)
    (b : V) : 0 < minimalPeriod (affineMap A b) 0 :=
  IsPeriodicPt.minimalPeriod_pos (by norm_num) (iterate_sixteen hA b)

/-- **P3606.** The largest number of points in the orbit of `0` under a map `x ↦ A x + b` on
`(ℤ/4ℤ)^5`, with `A` upper triangular and every diagonal entry equal to `1`, is `16`. -/
theorem p3606 :
    IsGreatest {n : ℕ | ∃ (A : Matrix (Fin 5) (Fin 5) (ZMod 4)) (b : V),
      IsUpperUnitriangular A ∧ (orbitZero (affineMap A b)).ncard = n} 16 := by
  constructor
  · refine ⟨jordan, ![0, 0, 0, 0, 1], jordan_unitriangular, ?_⟩
    rw [ncard_orbitZero (minimalPeriod_pos jordan_unitriangular _), jordan_period]
  · rintro n ⟨A, b, hA, rfl⟩
    rw [ncard_orbitZero (minimalPeriod_pos hA b)]
    exact IsPeriodicPt.minimalPeriod_le (by norm_num) (iterate_sixteen hA b)

/-- The same answer with "orbit length" read as the least `n ≥ 1` with `f^n(0) = 0`. -/
theorem p3606_period :
    IsGreatest {n : ℕ | ∃ (A : Matrix (Fin 5) (Fin 5) (ZMod 4)) (b : V),
      IsUpperUnitriangular A ∧ 0 < n ∧ (affineMap A b)^[n] 0 = 0 ∧
        ∀ m, 0 < m → m < n → (affineMap A b)^[m] 0 ≠ 0} 16 := by
  constructor
  · refine ⟨jordan, ![0, 0, 0, 0, 1], jordan_unitriangular, by norm_num,
      iterate_sixteen jordan_unitriangular _, fun m hm hm' h => ?_⟩
    have := IsPeriodicPt.minimalPeriod_le hm (show IsPeriodicPt (affineMap jordan ![0, 0, 0, 0, 1]) m 0 from h)
    rw [jordan_period] at this
    omega
  · rintro n ⟨A, b, hA, hn, -, hmin⟩
    by_contra! h
    exact hmin 16 (by norm_num) h (iterate_sixteen hA b)

/-- The example printed on the TheoremDB page also has an orbit of `16` points. -/
theorem tdb_example : (orbitZero (affineMap tdbA ![0, 3, 1, 3, 3])).ncard = 16 := by
  rw [ncard_orbitZero (minimalPeriod_pos tdbA_unitriangular _), tdbA_period]

/-- Every admissible map is a permutation, so the forward orbit above is the whole orbit. -/
theorem affineMap_bijective {A : Matrix (Fin 5) (Fin 5) (ZMod 4)}
    (hA : IsUpperUnitriangular A) (b : V) : Bijective (affineMap A b) := by
  have h : A * ∑ j ∈ Finset.range 16, A ^ j = ∑ j ∈ Finset.range 16, A ^ j + A ^ 16 - 1 := by
    rw [Finset.mul_sum, ← Finset.sum_range_succ, Finset.sum_range_succ' _ 16, pow_zero]
    simp only [pow_succ', add_sub_cancel_right]
  rw [geom_sum_eq_zero hA, mul_zero, zero_add, eq_comm, sub_eq_zero] at h
  refine Finite.injective_iff_bijective.mp fun x y hxy => ?_
  have h1 : A *ᵥ x = A *ᵥ y := add_right_cancel hxy
  have h2 := congrArg (A ^ 15 *ᵥ ·) h1
  simpa [mulVec_mulVec, ← pow_succ, h] using h2

end P3606
