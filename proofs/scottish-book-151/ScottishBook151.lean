/-
Scottish Book, Problem 151 (R. Wavre, 6 November 1936):
"Does there exist a harmonic function defined in a region which contains a cube in its interior,
which vanishes on all the edges of the cube? One does not consider f = 0."
Answer: yes, for every cube (any centre, any orientation, any size), and the function is harmonic
on all of space.  The function is (u^2 - v^2)(v^2 - w^2)(u^2 - w^2) in the cube's own coordinates,
the case d = 3 of I. Vasilyev, On the zero sets of harmonic polynomials, arXiv:2506.24116v4.
-/
module

public import Mathlib

@[expose] public section

open InnerProductSpace Set
open scoped RealInnerProductSpace

noncomputable section

namespace Wavre

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The solid closed cube with centre `c`, axes the orthonormal basis `b`, and side `2 * r`. -/
def cube (c : E3) (b : OrthonormalBasis (Fin 3) ℝ E3) (r : ℝ) : Set E3 :=
  {p | ∀ i, |⟪b i, p - c⟫| ≤ r}

/-- The union of the twelve edges of the cube: the points of the cube lying on two faces with
different directions. -/
def edges (c : E3) (b : OrthonormalBasis (Fin 3) ℝ E3) (r : ℝ) : Set E3 :=
  {p | p ∈ cube c b r ∧ ∃ i j, i ≠ j ∧ |⟪b i, p - c⟫| = r ∧ |⟪b j, p - c⟫| = r}

/-- The harmonic polynomial. -/
def f (c : E3) (b : OrthonormalBasis (Fin 3) ℝ E3) (p : E3) : ℝ :=
  (⟪b 0, p - c⟫ ^ 2 - ⟪b 1, p - c⟫ ^ 2) * (⟪b 1, p - c⟫ ^ 2 - ⟪b 2, p - c⟫ ^ 2) *
    (⟪b 0, p - c⟫ ^ 2 - ⟪b 2, p - c⟫ ^ 2)

variable (c : E3) (b : OrthonormalBasis (Fin 3) ℝ E3)

lemma hasFDerivAt_coord (i : Fin 3) (p : E3) :
    HasFDerivAt (fun q : E3 => ⟪b i, q - c⟫) (innerSL ℝ (b i)) p := by
  have h := (innerSL ℝ (b i)).hasFDerivAt (x := p - c)
  exact h.comp p ((hasFDerivAt_id p).sub_const c)

/-- First derivative of the polynomial. -/
lemma hasFDerivAt_f (p : E3) :
    HasFDerivAt (f c b)
      ((2 * ⟪b 0, p - c⟫ * (⟪b 1, p - c⟫ ^ 2 - ⟪b 2, p - c⟫ ^ 2) *
          (2 * ⟪b 0, p - c⟫ ^ 2 - ⟪b 1, p - c⟫ ^ 2 - ⟪b 2, p - c⟫ ^ 2)) • innerSL ℝ (b 0) +
       (2 * ⟪b 1, p - c⟫ * (⟪b 0, p - c⟫ ^ 2 - ⟪b 2, p - c⟫ ^ 2) *
          (⟪b 0, p - c⟫ ^ 2 + ⟪b 2, p - c⟫ ^ 2 - 2 * ⟪b 1, p - c⟫ ^ 2)) • innerSL ℝ (b 1) +
       (2 * ⟪b 2, p - c⟫ * (⟪b 0, p - c⟫ ^ 2 - ⟪b 1, p - c⟫ ^ 2) *
          (2 * ⟪b 2, p - c⟫ ^ 2 - ⟪b 0, p - c⟫ ^ 2 - ⟪b 1, p - c⟫ ^ 2)) • innerSL ℝ (b 2)) p := by
  have h0 := hasFDerivAt_coord c b 0 p
  have h1 := hasFDerivAt_coord c b 1 p
  have h2 := hasFDerivAt_coord c b 2 p
  have h := (((h0.pow 2).sub (h1.pow 2)).mul ((h1.pow 2).sub (h2.pow 2))).mul
    ((h0.pow 2).sub (h2.pow 2))
  refine h.congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.sub_apply,
    Pi.mul_apply]
  push_cast
  ring

lemma contDiff_f : ContDiff ℝ 2 (f c b) := by
  have h : ∀ i : Fin 3, ContDiff ℝ 2 (fun q : E3 => ⟪b i, q - c⟫) := fun i =>
    contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
  exact ((((h 0).pow 2).sub ((h 1).pow 2)).mul (((h 1).pow 2).sub ((h 2).pow 2))).mul
    (((h 0).pow 2).sub ((h 2).pow 2))

/-- The three pure second derivatives of the polynomial add up to zero. -/
lemma laplacian_f (p : E3) : Laplacian.laplacian (f c b) p = 0 := by
  have hf : fderiv ℝ (f c b) = fun _ => _ := funext fun p => (hasFDerivAt_f c b p).fderiv
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (f c b) b]
  simp only [iteratedFDeriv_two_apply]
  rw [hf]
  have h0 := hasFDerivAt_coord c b 0 p
  have h1 := hasFDerivAt_coord c b 1 p
  have h2 := hasFDerivAt_coord c b 2 p
  have k0 := (((h0.const_mul 2).mul ((h1.pow 2).sub (h2.pow 2))).mul
    ((((h0.pow 2).const_mul 2).sub (h1.pow 2)).sub (h2.pow 2))).smul_const (innerSL ℝ (b 0))
  have k1 := (((h1.const_mul 2).mul ((h0.pow 2).sub (h2.pow 2))).mul
    (((h0.pow 2).add (h2.pow 2)).sub ((h1.pow 2).const_mul 2))).smul_const (innerSL ℝ (b 1))
  have k2 := (((h2.const_mul 2).mul ((h0.pow 2).sub (h1.pow 2))).mul
    ((((h2.pow 2).const_mul 2).sub (h0.pow 2)).sub (h1.pow 2))).smul_const (innerSL ℝ (b 2))
  have k := (k0.add k1).add k2
  have hk := k.fderiv
  simp only [Pi.add_def, Pi.sub_def, Pi.mul_def] at hk
  rw [hk]
  have o : ∀ i j : Fin 3, ⟪b i, b j⟫ = if i = j then (1 : ℝ) else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  simp [Fin.sum_univ_three, o]
  ring

/-- The polynomial is harmonic on the whole space. -/
theorem harmonic_f : HarmonicOnNhd (f c b) univ := fun p _ =>
  ⟨(contDiff_f c b).contDiffAt, Filter.Eventually.of_forall fun q => laplacian_f c b q⟩

/-- The polynomial vanishes on every edge. -/
theorem f_eq_zero_of_mem_edges (r : ℝ) {p : E3} (hp : p ∈ edges c b r) : f c b p = 0 := by
  obtain ⟨-, i, j, hij, hi, hj⟩ := hp
  have h : ⟪b i, p - c⟫ ^ 2 = ⟪b j, p - c⟫ ^ 2 := by rw [← sq_abs, hi, ← hj, sq_abs]
  unfold f
  fin_cases i <;> fin_cases j <;> simp at hij h <;> simp [h]

/-- The polynomial is not zero at a point of the cube's interior. -/
theorem exists_ne_zero {r : ℝ} (hr : 0 < r) : ∃ p ∈ interior (cube c b r), f c b p ≠ 0 := by
  have o : ∀ i j : Fin 3, ⟪b i, b j⟫ = if i = j then (1 : ℝ) else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  refine ⟨c + ((r / 2) • b 0 + (r / 4) • b 1), ?_, ?_⟩
  · have hopen : IsOpen {p : E3 | ∀ i, |⟪b i, p - c⟫| < r} := by
      simp only [ofPred_forall]
      exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
    refine interior_maximal (s := cube c b r) (t := {p : E3 | ∀ i, |⟪b i, p - c⟫| < r})
      (fun _ hp i => (hp i).le) hopen ?_
    intro i
    rw [abs_lt]
    fin_cases i <;> simp [inner_add_right, inner_smul_right, o] <;>
      (try constructor) <;> linarith
  · simp only [f, add_sub_cancel_left, inner_add_right, inner_smul_right, o]
    have e : ((r / 2) ^ 2 - (r / 4) ^ 2) = 3 / 16 * r ^ 2 := by ring
    simp [e, hr.ne']

/-- **Scottish Book, Problem 151.** For every cube in three-dimensional space there are an open
connected set containing the cube and a harmonic function on it that vanishes on all edges of the
cube and is not identically zero, even inside the cube. -/
theorem scottish_book_151 (r : ℝ) (hr : 0 < r) :
    ∃ (Ω : Set E3) (h : E3 → ℝ), IsOpen Ω ∧ IsConnected Ω ∧ cube c b r ⊆ interior Ω ∧
      HarmonicOnNhd h Ω ∧ (∀ p ∈ edges c b r, h p = 0) ∧ ∃ p ∈ interior (cube c b r), h p ≠ 0 :=
  ⟨univ, f c b, isOpen_univ, isConnected_univ, by simp, harmonic_f c b,
    fun _ hp => f_eq_zero_of_mem_edges c b r hp, exists_ne_zero c b hr⟩

end Wavre

end

#print axioms Wavre.scottish_book_151
