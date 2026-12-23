module

public import DirichletPoincare.Bound

@[expose] public section
open Real Set MeasureTheory intervalIntegral

namespace DirichletPoincare

/-- The extremal function `cos (2z(x - 1/2)) - cos z`. -/
noncomputable def ext (z x : ℝ) : ℝ := cos (2 * z * (x - 1 / 2)) - cos z

lemma hasDerivAt_arg (z x : ℝ) : HasDerivAt (fun x : ℝ => 2 * z * (x - 1 / 2)) (2 * z) x := by
  exact (((hasDerivAt_id' x).sub_const (1 / 2)).const_mul (2 * z)).congr_deriv (mul_one _)

lemma hasDerivAt_ext (z x : ℝ) : HasDerivAt (ext z) (-(2 * z) * sin (2 * z * (x - 1 / 2))) x := by
  refine ((hasDerivAt_arg z x).cos.sub_const (cos z)).congr_deriv ?_
  ring

lemma deriv_ext (z : ℝ) : deriv (ext z) = fun x => -(2 * z) * sin (2 * z * (x - 1 / 2)) :=
  funext fun x => (hasDerivAt_ext z x).deriv

lemma ext_zero (z : ℝ) : ext z 0 = 0 := by
  have : 2 * z * (0 - 1 / 2) = -z := by ring
  simp only [ext, this, cos_neg, sub_self]

lemma ext_one (z : ℝ) : ext z 1 = 0 := by
  have : 2 * z * (1 - 1 / 2) = z := by ring
  simp only [ext, this, sub_self]

lemma continuous_ext (z : ℝ) : Continuous (ext z) := by unfold ext; fun_prop

lemma isH01_ext (z : ℝ) : IsH01 (ext z) where
  ac := (ContDiff.contDiffOn (n := 1) (by unfold ext; fun_prop)).absolutelyContinuousOnInterval
  deriv_sq := by rw [deriv_ext]; exact L2_of_continuous (by fun_prop)
  zero_left := ext_zero z
  zero_right := ext_one z

lemma integral_ext {z : ℝ} (hz0 : z ≠ 0) (hz : sin z = z * cos z) :
    ∫ x in (0 : ℝ)..1, ext z x = 0 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => sin (2 * z * (x - 1 / 2)) / (2 * z) - x * cos z) (ext z x) x := by
    intro x _
    refine (((hasDerivAt_arg z x).sin.div_const (2 * z)).fun_sub
      ((hasDerivAt_id' x).mul_const (cos z))).congr_deriv ?_
    simp only [ext]; field_simp
  rw [integral_eq_sub_of_hasDerivAt hd ((continuous_ext z).intervalIntegrable _ _)]
  have e0 : 2 * z * (0 - 1 / 2) = -z := by ring
  have e1 : 2 * z * (1 - 1 / 2) = z := by ring
  rw [e0, e1, sin_neg, hz]; field_simp; ring

lemma integral_id_mul_ext {z : ℝ} (hz0 : z ≠ 0) (hz : sin z = z * cos z) :
    ∫ x in (0 : ℝ)..1, x * ext z x = 0 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => x * sin (2 * z * (x - 1 / 2)) / (2 * z)
        + cos (2 * z * (x - 1 / 2)) / (2 * z) ^ 2 - x ^ 2 * (cos z / 2)) (x * ext z x) x := by
    intro x _
    refine ((((hasDerivAt_id' x).fun_mul (hasDerivAt_arg z x).sin).div_const (2 * z)).fun_add
      ((hasDerivAt_arg z x).cos.div_const ((2 * z) ^ 2)) |>.fun_sub
      ((hasDerivAt_pow 2 x).mul_const (cos z / 2))).congr_deriv ?_
    simp only [ext]; push_cast; field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt hd
    ((continuous_id.mul (continuous_ext z)).intervalIntegrable _ _)]
  have e0 : 2 * z * (0 - 1 / 2) = -z := by ring
  have e1 : 2 * z * (1 - 1 / 2) = z := by ring
  rw [e0, e1, sin_neg, cos_neg, hz]; field_simp; ring

/-- The extremal attains the constant `4 z²`. -/
lemma energy_ext {z : ℝ} (hz0 : z ≠ 0) (hz : sin z = z * cos z) :
    ∫ x in (0 : ℝ)..1, deriv (ext z) x ^ 2 = 4 * z ^ 2 * ∫ x in (0 : ℝ)..1, ext z x ^ 2 := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x => ext z x * (-(2 * z) * sin (2 * z * (x - 1 / 2))))
        (deriv (ext z) x ^ 2 - 4 * z ^ 2 * ext z x ^ 2 - 4 * z ^ 2 * cos z * ext z x) x := by
    intro x _
    refine ((hasDerivAt_ext z x).fun_mul
      ((hasDerivAt_arg z x).sin.const_mul (-(2 * z)))).congr_deriv ?_
    rw [deriv_ext]; simp only [ext]; ring
  have hc := continuous_ext z
  have hc' : Continuous (deriv (ext z)) := by rw [deriv_ext]; fun_prop
  have h := integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)
  rw [ext_zero, ext_one, zero_mul, zero_mul, sub_zero,
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_ext hz0 hz] at h
  linarith

end DirichletPoincare
