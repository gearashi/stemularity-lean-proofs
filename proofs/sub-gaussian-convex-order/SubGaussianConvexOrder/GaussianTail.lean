module

public import SubGaussianConvexOrder.Elementary

@[expose] public section

/-!
# Tail integrals of the standard Gaussian law
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

noncomputable section

namespace SubGaussianConvexOrder

/-- The standard Gaussian law on `ℝ`. -/
abbrev gauss : Measure ℝ := gaussianReal 0 1

lemma gauss_pdf (x : ℝ) : gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * exp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]

lemma sqrt_two_pi : √(2 * π) = 2 * √(π / 2) := by
  rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]

lemma integrable_id_gauss : Integrable (fun x : ℝ => x) gauss :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable (by simp)

/-- `P(G > z) = 1/2 - Ψ(z) / √(2π)`. -/
lemma gauss_real_Ioi (z : ℝ) : gauss.real (Ioi z) = 1 / 2 - (√(2 * π))⁻¹ * Psi z := by
  have hpi : 0 < √(π / 2) := sqrt_pos.2 (by positivity)
  have h1 : ∫ x in Ioi z, exp (-x ^ 2 / 2) = √(π / 2) - Psi z := by
    have := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := z)
      integrable_gauss.integrableOn integrable_gauss.integrableOn
    rw [integral_gauss_Ioi] at this
    rw [Psi]; linarith
  have h2 : ∫ x in Ioi z, gaussianPDFReal 0 1 x = (√(2 * π))⁻¹ * (√(π / 2) - Psi z) := by
    simp only [gauss_pdf]
    rw [integral_const_mul, h1]
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero, ENNReal.toReal_ofReal, h2,
    sqrt_two_pi]
  · field_simp
  · exact setIntegral_nonneg measurableSet_Ioi fun x _ => gaussianPDFReal_nonneg 0 1 x

/-- `E[G ; G > z] = exp (-z²/2) / √(2π)`. -/
lemma gauss_integral_Ioi (z : ℝ) : ∫ x in Ioi z, x ∂gauss = (√(2 * π))⁻¹ * exp (-z ^ 2 / 2) := by
  have h1 : ∫ x in Ioi z, x * exp (-x ^ 2 / 2) = exp (-z ^ 2 / 2) := by
    have hd : ∀ x ∈ Ici z, HasDerivAt (fun x : ℝ => -exp (-x ^ 2 / 2)) (x * exp (-x ^ 2 / 2)) x := by
      intro x _
      have h : HasDerivAt (fun x : ℝ => -x ^ 2 / 2) (-x) x := by
        have := ((hasDerivAt_pow 2 x).neg.div_const 2)
        refine this.congr_deriv ?_
        push_cast; ring
      exact h.exp.neg.congr_deriv (by ring)
    have hi : Integrable (fun x : ℝ => x * exp (-x ^ 2 / 2)) := by
      have := integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only; congr 2; ring
    have ht : Tendsto (fun x : ℝ => -exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun x : ℝ => -x ^ 2 / 2) atTop atBot := by
        have : Tendsto (fun x : ℝ => x ^ 2 / 2) atTop atTop :=
          (tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos
        have h4 := tendsto_neg_atTop_atBot.comp this
        refine h4.congr fun x => ?_
        simp [neg_div]
      simpa using (tendsto_exp_atBot.comp h3).neg
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi.integrableOn ht]; ring
  rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have e : ∀ x : ℝ, gaussianPDFReal 0 1 x • (Ioi z).indicator (fun x => x) x
      = (Ioi z).indicator (fun x => (√(2 * π))⁻¹ * (x * exp (-x ^ 2 / 2))) x := by
    intro x
    by_cases hx : x ∈ Ioi z
    · rw [indicator_of_mem hx, indicator_of_mem hx, gauss_pdf, smul_eq_mul]; ring
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, smul_zero]
  simp only [e]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul, h1]

/-- `E|G| = √(2/π)`, in the form `√(π/2) E|G| = 1`. -/
lemma gauss_integral_abs : √(π / 2) * ∫ x, |x| ∂gauss = 1 := by
  have hpi : 0 < √(π / 2) := sqrt_pos.2 (by positivity)
  have h0 : ∫ x, x ∂gauss = 0 := integral_id_gaussianReal
  have h1 : ∫ x, |x| ∂gauss = 2 * ∫ x in Ioi 0, x ∂gauss := by
    have e : ∀ x : ℝ, |x| = 2 * (Ioi 0).indicator (fun x => x) x - x := by
      intro x
      by_cases hx : x ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hx, abs_of_pos hx]; ring
      · rw [indicator_of_notMem hx, abs_of_nonpos (by simpa using hx)]; ring
    simp only [e]
    rw [integral_sub ((integrable_id_gauss.indicator measurableSet_Ioi).const_mul 2)
      integrable_id_gauss, h0, integral_const_mul, integral_indicator measurableSet_Ioi, sub_zero]
  rw [h1, gauss_integral_Ioi, sqrt_two_pi]
  simp; field_simp

/-- Lower bound for the stop-loss transform of `√(π/2) G`: the tangent line at `√(π/2) z`. -/
lemma gauss_hinge_ge (z u : ℝ) :
    exp (-z ^ 2 / 2) / 2 - u * gauss.real (Ioi z) ≤ ∫ x, max (√(π / 2) * x - u) 0 ∂gauss := by
  have hpi : 0 < √(π / 2) := sqrt_pos.2 (by positivity)
  have hi : Integrable (fun x => √(π / 2) * x - u) gauss :=
    (integrable_id_gauss.const_mul _).sub (integrable_const u)
  have hi' : Integrable (fun x => max (√(π / 2) * x - u) 0) gauss := hi.pos_part
  have h1 : ∫ x in Ioi z, (√(π / 2) * x - u) ∂gauss
      = exp (-z ^ 2 / 2) / 2 - u * gauss.real (Ioi z) := by
    rw [integral_sub (integrable_id_gauss.const_mul _).integrableOn
      (integrable_const u).integrableOn, integral_const_mul, gauss_integral_Ioi, setIntegral_const,
      sqrt_two_pi, smul_eq_mul]
    field_simp
  rw [← h1]
  calc ∫ x in Ioi z, (√(π / 2) * x - u) ∂gauss
      ≤ ∫ x in Ioi z, max (√(π / 2) * x - u) 0 ∂gauss :=
        integral_mono hi.integrableOn hi'.integrableOn fun x => le_max_left _ _
    _ ≤ _ := setIntegral_le_integral hi' (Eventually.of_forall fun x => le_max_right _ _)

end SubGaussianConvexOrder
