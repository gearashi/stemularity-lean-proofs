module

public import DirichletPoincare.Main

@[expose] public section
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff

namespace DirichletPoincare

/-- Test functions on the open interval `(0,1)`. -/
structure IsTest (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  supp : tsupport φ ⊆ Ioo 0 1

/-- The textbook definition: `u ∈ H₀¹(0,1)` with weak derivative `g` when `(u, g)` is a limit in
`L² × L²` of pairs `(φ, φ')` with `φ ∈ C_c^∞(0,1)`. -/
structure InClosure (u g : ℝ → ℝ) : Prop where
  memLp : MemLp u 2 (volume.restrict (Ioc (0 : ℝ) 1))
  memLp_deriv : MemLp g 2 (volume.restrict (Ioc (0 : ℝ) 1))
  approx : ∀ ε > 0, ∃ φ, IsTest φ ∧ ∫ x in (0 : ℝ)..1, (u x - φ x) ^ 2 < ε ∧
    ∫ x in (0 : ℝ)..1, (g x - deriv φ x) ^ 2 < ε

lemma L2.sq {f : ℝ → ℝ} (hf : L2 f) : IntervalIntegrable (fun x => f x ^ 2) volume 0 1 := by
  simpa only [← pow_two] using hf.mul hf

lemma N_nonneg (f : ℝ → ℝ) : 0 ≤ ∫ x in (0 : ℝ)..1, f x ^ 2 :=
  integral_nonneg zero_le_one fun _ _ => sq_nonneg _

lemma N_add {f g : ℝ → ℝ} (hf : L2 f) (hg : L2 g) :
    ∫ x in (0 : ℝ)..1, (f x + g x) ^ 2 ≤
      2 * (∫ x in (0 : ℝ)..1, f x ^ 2) + 2 * ∫ x in (0 : ℝ)..1, g x ^ 2 := by
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add (hf.sq.const_mul 2) (hg.sq.const_mul 2)]
  exact integral_mono_on zero_le_one (L2.sq (hf.add hg)) ((hf.sq.const_mul 2).add (hg.sq.const_mul 2))
    fun x _ => by nlinarith [sq_nonneg (f x - g x)]

/-- Cauchy–Schwarz on `(0,x)`. -/
lemma sq_integral_le {h : ℝ → ℝ} (hh : L2 h) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..x, h t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, h t ^ 2 := by
  have hsub : uIcc 0 x ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2
  have i1 := hh.intervalIntegrable.mono_set hsub
  have i2 := hh.sq.mono_set hsub
  set m := ∫ t in (0 : ℝ)..x, h t with hm
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..x, (h t - m) ^ 2 := integral_nonneg hx.1 fun _ _ => sq_nonneg _
  have e : ∀ t, (h t - m) ^ 2 = h t ^ 2 - 2 * m * h t + m ^ 2 := fun t => by ring
  simp_rw [e] at h0
  rw [intervalIntegral.integral_add (i2.sub (i1.const_mul _)) (by simp),
    intervalIntegral.integral_sub i2 (i1.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, ← hm, smul_eq_mul, sub_zero] at h0
  have h3 : ∫ t in (0 : ℝ)..x, h t ^ 2 ≤ ∫ t in (0 : ℝ)..1, h t ^ 2 :=
    integral_mono_interval le_rfl hx.1 hx.2 (.of_forall fun _ => sq_nonneg _) hh.sq
  nlinarith [mul_le_mul_of_nonneg_right hx.2 (sq_nonneg m)]

lemma IsTest.eq_zero {φ : ℝ → ℝ} (h : IsTest φ) {x : ℝ} (hx : x ∉ Ioo (0 : ℝ) 1) : φ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun hx' => hx (h.supp hx')

lemma IsTest.L2 {φ : ℝ → ℝ} (h : IsTest φ) : L2 φ := L2_of_continuous h.smooth.continuous
lemma IsTest.L2_deriv {φ : ℝ → ℝ} (h : IsTest φ) : DirichletPoincare.L2 (deriv φ) :=
  L2_of_continuous (h.smooth.continuous_deriv (by simp))

lemma IsTest.integral_deriv {φ : ℝ → ℝ} (h : IsTest φ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, deriv φ t = φ x := by
  rw [integral_deriv_eq_sub (fun t _ => (h.smooth.differentiable (by simp)).differentiableAt)
    ((h.smooth.continuous_deriv (by simp)).intervalIntegrable _ _), h.eq_zero (x := 0) (by simp), sub_zero]

/-- An element of the closure has an absolutely continuous representative in the sense of
`IsH01`. -/
theorem InClosure.exists_rep {u g : ℝ → ℝ} (h : InClosure u g) :
    ∃ v, IsH01 v ∧ u =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] v ∧
      g =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] deriv v := by
  have hg := h.memLp_deriv
  have hgi : IntervalIntegrable g volume 0 1 := L2.intervalIntegrable hg
  set v : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t with hv
  have hac : AbsolutelyContinuousOnInterval v 0 1 :=
    hgi.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hgv : g =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] deriv v := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hgi.ae_hasDerivAt_integral] with x hx hx1
    have hx2 : x ∈ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self hx1
    exact (hx hx2 0 (by simp)).deriv.symm
  have hvc : ContinuousOn v (Icc 0 1) := by
    simpa [uIcc_of_le (zero_le_one' ℝ)] using hac.continuousOn
  have hv2 : L2 v := (memLp_two_iff_integrable_sq
    ((hvc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).2
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (zero_le_one' ℝ)]; exact hvc.pow 2)))
  -- pointwise closeness of `v` to the test functions
  have key : ∀ {φ : ℝ → ℝ}, IsTest φ → ∀ x ∈ Icc (0 : ℝ) 1,
      (v x - φ x) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (g t - deriv φ t) ^ 2 := by
    intro φ hφ x hx
    have hsub : uIcc 0 x ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2
    have e : v x - φ x = ∫ t in (0 : ℝ)..x, (g t - deriv φ t) := by
      rw [intervalIntegral.integral_sub (hgi.mono_set hsub)
        (hφ.L2_deriv.intervalIntegrable.mono_set hsub), hφ.integral_deriv]
    rw [e]
    exact sq_integral_le (hg.sub hφ.L2_deriv) hx
  have hv1 : v 1 = 0 := by
    have : v 1 ^ 2 ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨φ, hφ, -, h2⟩ := h.approx ε hε
      have := key hφ 1 (by simp)
      rw [hφ.eq_zero (by simp), sub_zero] at this
      linarith
    exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm this (sq_nonneg _))
  refine ⟨v, ⟨hac, (memLp_congr_ae hgv).1 hg, by simp [hv], hv1⟩, ?_, hgv⟩
  have hzero : ∫ x in (0 : ℝ)..1, (u x - v x) ^ 2 = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (N_nonneg (fun x => u x - v x))
    obtain ⟨φ, hφ, h1, h2⟩ := h.approx (ε / 4) (by positivity)
    have hd : ∫ x in (0 : ℝ)..1, (φ x - v x) ^ 2 ≤ ε / 4 := by
      calc ∫ x in (0 : ℝ)..1, (φ x - v x) ^ 2 ≤ ∫ _ in (0 : ℝ)..1, ε / 4 :=
            integral_mono_on zero_le_one (L2.sq (hφ.L2.sub hv2)) (by simp) fun x hx => by
              have := key hφ x hx
              have e : (φ x - v x) ^ 2 = (v x - φ x) ^ 2 := by ring
              rw [e]; linarith
        _ = ε / 4 := by simp
    have h3 := N_add (h.memLp.sub hφ.L2) (hφ.L2.sub hv2)
    simp only [Pi.sub_apply, sub_add_sub_cancel] at h3
    linarith
  have hint := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (L2.sq (h.memLp.sub hv2))
  rw [integral_of_le zero_le_one] at hzero
  have := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall fun x => sq_nonneg _) hint).1 hzero
  filter_upwards [this] with x hx
  have : (u x - v x) ^ 2 = 0 := by simpa using hx
  linarith [pow_eq_zero_iff (two_ne_zero) |>.1 this]

end DirichletPoincare
