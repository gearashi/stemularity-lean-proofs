module

public import DirichletPoincare.Series
public import DirichletPoincare.Fourier

@[expose] public section
open Real Set MeasureTheory intervalIntegral

namespace DirichletPoincare

/-- `H₀¹(0,1)` through its absolutely continuous representatives: `u` is absolutely continuous on
`[0,1]`, its derivative is square integrable and both endpoint values vanish. -/
structure IsH01 (u : ℝ → ℝ) : Prop where
  ac : AbsolutelyContinuousOnInterval u 0 1
  deriv_sq : MemLp (deriv u) 2 (volume.restrict (Ioc (0 : ℝ) 1))
  zero_left : u 0 = 0
  zero_right : u 1 = 0

lemma IsH01.continuousOn {u : ℝ → ℝ} (hu : IsH01 u) : ContinuousOn u (Icc 0 1) := by
  simpa [uIcc_of_le (zero_le_one' ℝ)] using hu.ac.continuousOn

lemma IsH01.L2 {u : ℝ → ℝ} (hu : IsH01 u) : L2 u := by
  have hc := hu.continuousOn
  refine (memLp_two_iff_integrable_sq
    ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).2 ?_
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (zero_le_one' ℝ)]; exact hc.pow 2))

/-- The sharp lower bound. -/
theorem lower_bound {z : ℝ} (hz1 : π < z) (hz2 : z < 2 * π) (hz : sin z = z * cos z)
    {u : ℝ → ℝ} (hu : IsH01 u) (h0 : ∫ x in (0 : ℝ)..1, u x = 0)
    (h1 : ∫ x in (0 : ℝ)..1, x * u x = 0) :
    4 * z ^ 2 * ∫ x in (0 : ℝ)..1, u x ^ 2 ≤ ∫ x in (0 : ℝ)..1, deriv u x ^ 2 := by
  have hπ := pi_pos
  have hid : L2 (fun x : ℝ => x) := L2_of_continuous continuous_id
  have hu2 := hu.L2
  have hd2 : L2 (deriv u) := hu.deriv_sq
  have hC := cosC_deriv hu.ac hu.zero_left hu.zero_right
  have hS := sinC_deriv hu.ac hu.zero_left hu.zero_right
  have hc0 : cosC u 0 = 0 := by rw [cosC_zero, h0]
  have hd0 : cosC (deriv u) 0 = 0 := by simpa using hC 0
  set a : ℕ → ℝ := fun n => cosC u (n + 1) with ha
  set b : ℕ → ℝ := fun n => sinC u (n + 1) with hb
  -- Parseval for `u` and `u'`
  have hP : HasSum (fun n => 2 * (a n ^ 2 + b n ^ 2)) (∫ x in (0 : ℝ)..1, u x ^ 2) := by
    simpa only [← pow_two] using parseval_mul_nat hu2 hu2 hc0
  have hQ : HasSum (fun n : ℕ => 8 * π ^ 2 * (((n : ℝ) + 1) ^ 2 * a n ^ 2 + ((n : ℝ) + 1) ^ 2 * b n ^ 2))
      (∫ x in (0 : ℝ)..1, deriv u x ^ 2) := by
    have := parseval_mul_nat hd2 hd2 hd0
    simp only [← pow_two, hC, hS] at this
    convert this using 2 with n
    simp only [ha, hb]; push_cast; ring
  -- the two constraints
  have hA : HasSum (fun n => (1 : ℝ) * a n) 0 := by
    have h := parseval_mul_nat hd2 hid hd0
    have hI : ∫ x in (0 : ℝ)..1, deriv u x * x = 0 := by
      have hac : AbsolutelyContinuousOnInterval (fun x : ℝ => x) 0 1 :=
        (ContDiff.contDiffOn (n := 1) (by fun_prop)).absolutelyContinuousOnInterval
      have := hac.integral_mul_deriv_eq_deriv_mul hu.ac
      simp only [hu.zero_left, hu.zero_right, deriv_id'', one_mul, mul_zero, sub_zero, h0] at this
      simpa only [mul_comm] using this
    rw [hI] at h
    have h2 := h.mul_left (1 / 2)
    rw [mul_zero] at h2
    convert h2 using 1
    ext n
    rw [cosC_id, sinC_id, hS]
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [ha]; push_cast; field_simp; ring
  have hB : HasSum (fun n : ℕ => (1 / ((n : ℝ) + 1)) * b n) 0 := by
    have h := parseval_mul_nat hu2 hid hc0
    have hI : ∫ x in (0 : ℝ)..1, u x * x = 0 := by simpa only [mul_comm] using h1
    rw [hI] at h
    have h2 := h.mul_left (-π)
    rw [mul_zero] at h2
    convert h2 using 1
    ext n
    rw [cosC_id, sinC_id]
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [hb]; field_simp; ring
  -- separate the two families
  have sa : Summable (fun n => a n ^ 2) :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => by nlinarith [sq_nonneg (a n), sq_nonneg (b n)]) hP.summable
  have sb : Summable (fun n => b n ^ 2) :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => by nlinarith [sq_nonneg (a n), sq_nonneg (b n)]) hP.summable
  have hQ' := hQ.mul_left (1 / (8 * π ^ 2))
  have sQ : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * a n ^ 2 + ((n : ℝ) + 1) ^ 2 * b n ^ 2) := by
    refine hQ'.summable.congr fun n => ?_
    field_simp
  have ta : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * a n ^ 2) :=
    Summable.of_nonneg_of_le (fun n => by positivity) (fun n => le_add_of_nonneg_right (by positivity)) sQ
  have tb : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * b n ^ 2) :=
    Summable.of_nonneg_of_le (fun n => by positivity) (fun n => le_add_of_nonneg_left (by positivity)) sQ
  have eP := hP.unique ((sa.hasSum.add sb.hasSum).mul_left 2)
  have eQ := hQ.unique ((ta.hasSum.add tb.hasSum).mul_left (8 * π ^ 2))
  -- the secular equation
  have hsec := secular hz1 hz2 hz
  have hx1 : 1 < z / π := by rwa [lt_div_iff₀ hπ, one_mul]
  have hx2 : z / π < 2 := by rwa [div_lt_iff₀ hπ]
  have hμ1 : 1 < (z / π) ^ 2 := by nlinarith
  have hμ4 : (z / π) ^ 2 < 4 := by nlinarith
  have ia := seq_ineq hμ1 hμ4 hsec (c := fun _ => 1) rfl (by simp) hA sa.hasSum ta.hasSum
  have ib := seq_ineq hμ1 hμ4 hsec (c := fun n : ℕ => 1 / ((n : ℝ) + 1)) (by simp) (by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    rw [abs_of_pos (by positivity), div_le_one (by positivity)]; linarith) hB sb.hasSum tb.hasSum
  rw [eP, eQ]
  have e : 4 * z ^ 2 = 4 * π ^ 2 * (z / π) ^ 2 := by field_simp
  rw [e]
  have h8 : 0 < 8 * π ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add ia ib) h8.le]

end DirichletPoincare
