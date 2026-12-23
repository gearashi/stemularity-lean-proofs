module

public import Mathlib

@[expose] public section
open Real Set MeasureTheory intervalIntegral

namespace DirichletPoincare

/-- Cosine and sine moments on `(0,1)`. -/
noncomputable def cosC (f : ℝ → ℝ) (n : ℤ) : ℝ := ∫ x in (0 : ℝ)..1, cos (2 * π * n * x) * f x
noncomputable def sinC (f : ℝ → ℝ) (n : ℤ) : ℝ := ∫ x in (0 : ℝ)..1, sin (2 * π * n * x) * f x

abbrev L2 (f : ℝ → ℝ) : Prop := MemLp f 2 (volume.restrict (Ioc (0 : ℝ) 1))

lemma L2.intervalIntegrable {f : ℝ → ℝ} (hf : L2 f) : IntervalIntegrable f volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hf.integrable (by norm_num))

lemma L2.cos_mul {f : ℝ → ℝ} (hf : L2 f) (n : ℤ) :
    IntervalIntegrable (fun x => cos (2 * π * n * x) * f x) volume 0 1 :=
  hf.intervalIntegrable.continuousOn_mul (by fun_prop)

lemma L2.sin_mul {f : ℝ → ℝ} (hf : L2 f) (n : ℤ) :
    IntervalIntegrable (fun x => sin (2 * π * n * x) * f x) volume 0 1 :=
  hf.intervalIntegrable.continuousOn_mul (by fun_prop)

lemma L2.mul {f g : ℝ → ℝ} (hf : L2 f) (hg : L2 g) :
    IntervalIntegrable (fun x => f x * g x) volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hf.integrable_mul hg)

lemma norm_fourier_sq {f : ℝ → ℝ} (hf : L2 f) (n : ℤ) :
    ‖AddCircle.fourierCoeffOn (zero_lt_one' ℝ) (fun x => (f x : ℂ)) n‖ ^ 2 = cosC f n ^ 2 + sinC f n ^ 2 := by
  have h : AddCircle.fourierCoeffOn (zero_lt_one' ℝ) (fun x => (f x : ℂ)) n
      = (cosC f n : ℂ) - (sinC f n : ℂ) * Complex.I := by
    rw [AddCircle.fourierCoeffOn_eq_integral, cosC, sinC, ← intervalIntegral.integral_ofReal,
      ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub]
    · simp only [sub_zero, div_one, one_smul]
      refine intervalIntegral.integral_congr fun x _ => ?_
      simp only [fourier_coe_apply, smul_eq_mul]
      have : 2 * (π : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * x / ((1 - 0 : ℝ) : ℂ)
          = ((-(2 * π * n * x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg]
      push_cast; ring
    · exact ⟨(hf.cos_mul n).1.ofReal, (hf.cos_mul n).2.ofReal⟩
    · exact IntervalIntegrable.mul_const ⟨(hf.sin_mul n).1.ofReal, (hf.sin_mul n).2.ofReal⟩ _
  rw [h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp
  ring

lemma parseval {f : ℝ → ℝ} (hf : L2 f) :
    HasSum (fun n : ℤ => cosC f n ^ 2 + sinC f n ^ 2) (∫ x in (0 : ℝ)..1, f x ^ 2) := by
  have := AddCircle.hasSum_sq_fourierCoeffOn (f := fun x => (f x : ℂ)) (zero_lt_one' ℝ) hf.ofReal
  simp_rw [norm_fourier_sq hf] at this
  simpa using this

lemma cosC_add {f g : ℝ → ℝ} (hf : L2 f) (hg : L2 g) (n : ℤ) :
    cosC (f + g) n = cosC f n + cosC g n := by
  simp only [cosC, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (hf.cos_mul n) (hg.cos_mul n)

lemma sinC_add {f g : ℝ → ℝ} (hf : L2 f) (hg : L2 g) (n : ℤ) :
    sinC (f + g) n = sinC f n + sinC g n := by
  simp only [sinC, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add (hf.sin_mul n) (hg.sin_mul n)

lemma parseval_mul {f g : ℝ → ℝ} (hf : L2 f) (hg : L2 g) :
    HasSum (fun n : ℤ => cosC f n * cosC g n + sinC f n * sinC g n)
      (∫ x in (0 : ℝ)..1, f x * g x) := by
  have h := ((parseval (hf.add hg)).sub ((parseval hf).add (parseval hg))).mul_left (1 / 2)
  convert h using 1
  · ext n; rw [cosC_add hf hg, sinC_add hf hg]; ring
  · have e : ∀ x, (f + g) x ^ 2 = (f x * f x + g x * g x) + 2 * (f x * g x) := by
      intro x; simp only [Pi.add_apply]; ring
    simp_rw [e, pow_two]
    rw [intervalIntegral.integral_add ((hf.mul hf).add (hg.mul hg)) ((hf.mul hg).const_mul 2),
      intervalIntegral.integral_add (hf.mul hf) (hg.mul hg), intervalIntegral.integral_const_mul]
    ring

lemma cosC_neg (f : ℝ → ℝ) (n : ℤ) : cosC f (-n) = cosC f n := by
  simp only [cosC]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have : 2 * π * ((-n : ℤ) : ℝ) * x = -(2 * π * n * x) := by push_cast; ring
  simp only [this, cos_neg]

lemma sinC_neg (f : ℝ → ℝ) (n : ℤ) : sinC f (-n) = -sinC f n := by
  simp only [sinC, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have : 2 * π * ((-n : ℤ) : ℝ) * x = -(2 * π * n * x) := by push_cast; ring
  simp only [this, sin_neg]; ring

lemma cosC_zero (f : ℝ → ℝ) : cosC f 0 = ∫ x in (0 : ℝ)..1, f x := by simp [cosC]
lemma sinC_zero (f : ℝ → ℝ) : sinC f 0 = 0 := by simp [sinC]

/-- Folding a sum over `ℤ` with vanishing zeroth term into a sum over `n + 1`, `n : ℕ`. -/
lemma fold {F : ℤ → ℝ} {s : ℝ} (h : HasSum F s) (h0 : F 0 = 0) :
    HasSum (fun n : ℕ => F (n + 1) + F (-(n + 1))) s := by
  have h1 := (hasSum_nat_add_iff' (f := fun n : ℕ => F n + F (-n)) 1).2 h.nat_add_neg
  simpa [h0] using h1

lemma parseval_mul_nat {f g : ℝ → ℝ} (hf : L2 f) (hg : L2 g) (h0 : cosC f 0 = 0) :
    HasSum (fun n : ℕ => 2 * (cosC f (n + 1) * cosC g (n + 1) + sinC f (n + 1) * sinC g (n + 1)))
      (∫ x in (0 : ℝ)..1, f x * g x) := by
  have h := fold (parseval_mul hf hg) (by simp [h0, sinC_zero])
  convert h using 1
  ext n
  rw [cosC_neg, cosC_neg, sinC_neg, sinC_neg]; ring

lemma L2_of_continuous {f : ℝ → ℝ} (hf : Continuous f) : L2 f :=
  (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      ((hf.pow 2).intervalIntegrable 0 1))

/-- Moments of the function `x`. -/
lemma cosC_id (n : ℕ) : cosC (fun x => x) (n + 1) = 0 := by
  have hk : (2 * π * ((n : ℝ) + 1)) ≠ 0 := by positivity
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x * sin (2 * π * ((n : ℝ) + 1) * x) / (2 * π * ((n : ℝ) + 1))
      + cos (2 * π * ((n : ℝ) + 1) * x) / (2 * π * ((n : ℝ) + 1)) ^ 2)
      (cos (2 * π * (((n : ℤ) + 1 : ℤ) : ℝ) * x) * x) x := by
    intro x _
    have hl : HasDerivAt (fun x : ℝ => 2 * π * ((n : ℝ) + 1) * x) (2 * π * ((n : ℝ) + 1)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * π * ((n : ℝ) + 1))
    have := (((hasDerivAt_id' x).fun_mul hl.sin).div_const (2 * π * ((n : ℝ) + 1))).fun_add
      (hl.cos.div_const ((2 * π * ((n : ℝ) + 1)) ^ 2))
    refine this.congr_deriv ?_
    push_cast; field_simp; ring
  have h1 : cos (2 * π * ((n : ℝ) + 1)) = 1 := by
    have := cos_nat_mul_two_pi (n + 1); push_cast at this; rwa [mul_comm] at this
  have h2 : sin (2 * π * ((n : ℝ) + 1)) = 0 := by
    have := sin_nat_mul_pi (2 * (n + 1)); push_cast at this; rwa [mul_right_comm] at this
  rw [cosC, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [h1, h2]

lemma sinC_id (n : ℕ) : sinC (fun x => x) (n + 1) = -1 / (2 * π * ((n : ℝ) + 1)) := by
  have hk : (2 * π * ((n : ℝ) + 1)) ≠ 0 := by positivity
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => -(x * cos (2 * π * ((n : ℝ) + 1) * x)) / (2 * π * ((n : ℝ) + 1))
      + sin (2 * π * ((n : ℝ) + 1) * x) / (2 * π * ((n : ℝ) + 1)) ^ 2)
      (sin (2 * π * (((n : ℤ) + 1 : ℤ) : ℝ) * x) * x) x := by
    intro x _
    have hl : HasDerivAt (fun x : ℝ => 2 * π * ((n : ℝ) + 1) * x) (2 * π * ((n : ℝ) + 1)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * π * ((n : ℝ) + 1))
    have := ((((hasDerivAt_id' x).fun_mul hl.cos).fun_neg).div_const (2 * π * ((n : ℝ) + 1))).fun_add
      (hl.sin.div_const ((2 * π * ((n : ℝ) + 1)) ^ 2))
    refine this.congr_deriv ?_
    push_cast; field_simp; ring
  have h1 : cos (2 * π * ((n : ℝ) + 1)) = 1 := by
    have := cos_nat_mul_two_pi (n + 1); push_cast at this; rwa [mul_comm] at this
  have h2 : sin (2 * π * ((n : ℝ) + 1)) = 0 := by
    have := sin_nat_mul_pi (2 * (n + 1)); push_cast at this; rwa [mul_right_comm] at this
  rw [sinC, intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  simp [h1, h2]

/-- Integration by parts against a cosine or sine. -/
lemma cosC_deriv {u : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u 0 1) (h0 : u 0 = 0) (h1 : u 1 = 0)
    (n : ℤ) : cosC (deriv u) n = 2 * π * n * sinC u n := by
  have hc : AbsolutelyContinuousOnInterval (fun x => cos (2 * π * n * x)) 0 1 :=
    (ContDiff.contDiffOn (n := 1) (by fun_prop)).absolutelyContinuousOnInterval
  rw [cosC, hc.integral_mul_deriv_eq_deriv_mul hu, h0, h1, sinC, ← intervalIntegral.integral_const_mul,
    mul_zero, mul_zero, sub_zero, zero_sub, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hl : HasDerivAt (fun x : ℝ => 2 * π * n * x) (2 * π * n) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * π * (n : ℝ))
  simp only [hl.cos.deriv]; ring

lemma sinC_deriv {u : ℝ → ℝ} (hu : AbsolutelyContinuousOnInterval u 0 1) (h0 : u 0 = 0) (h1 : u 1 = 0)
    (n : ℤ) : sinC (deriv u) n = -(2 * π * n * cosC u n) := by
  have hc : AbsolutelyContinuousOnInterval (fun x => sin (2 * π * n * x)) 0 1 :=
    (ContDiff.contDiffOn (n := 1) (by fun_prop)).absolutelyContinuousOnInterval
  rw [sinC, hc.integral_mul_deriv_eq_deriv_mul hu, h0, h1, cosC, ← intervalIntegral.integral_const_mul,
    mul_zero, mul_zero, sub_zero, zero_sub, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ => ?_
  have hl : HasDerivAt (fun x : ℝ => 2 * π * n * x) (2 * π * n) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * π * (n : ℝ))
  simp only [hl.sin.deriv]; ring

end DirichletPoincare
