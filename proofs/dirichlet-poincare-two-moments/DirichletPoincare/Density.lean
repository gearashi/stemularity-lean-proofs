module

public import DirichletPoincare.Closure

@[expose] public section
open Real Set MeasureTheory intervalIntegral
open scoped ContDiff

namespace DirichletPoincare

lemma N_le_of_eLpNorm_le {f : ℝ → ℝ} (hf : L2 f) {e : ℝ} (he : 0 ≤ e)
    (h : eLpNorm f 2 (volume.restrict (Ioc (0 : ℝ) 1)) ≤ ENNReal.ofReal e) :
    ∫ x in (0 : ℝ)..1, f x ^ 2 ≤ e ^ 2 := by
  rw [MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num) hf,
    ENNReal.ofReal_le_ofReal_iff he] at h
  have e1 : ∀ x, ‖f x‖ ^ (2 : ENNReal).toReal = f x ^ 2 := by
    intro x; simp
  simp_rw [e1] at h
  rw [integral_of_le zero_le_one]
  have h0 : 0 ≤ ∫ x in Ioc (0 : ℝ) 1, f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  rwa [← rpow_natCast, ← rpow_mul h0, show ((2 : ENNReal).toReal⁻¹ * ((2 : ℕ) : ℝ)) = 1 by simp,
    rpow_one] at h2

/-- A bump supported in `(0,1)`. -/
lemma isTest_bump_mul {f : ContDiffBump (1 / 2 : ℝ)} (hf : f.rOut < 1 / 2) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) : IsTest (fun x => f x * ψ x) where
  smooth := f.contDiff.mul hψ
  compact := f.hasCompactSupport.mul_right
  supp := by
    refine (tsupport_mul_subset_left (f := f) (g := ψ)).trans ?_
    rw [f.tsupport_eq, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by linarith) (by linarith)

lemma IsTest.sub {φ ψ : ℝ → ℝ} (hφ : IsTest φ) (hψ : IsTest ψ) : IsTest (φ - ψ) where
  smooth := hφ.smooth.sub hψ.smooth
  compact := hφ.compact.sub hψ.compact
  supp := (tsupport_sub φ ψ).trans (union_subset hφ.supp hψ.supp)

/-- `C_c^∞(0,1)` is dense in `L²(0,1)`. -/
lemma exists_test_approx {g : ℝ → ℝ} (hg : L2 g) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ, IsTest ψ ∧ ∫ x in (0 : ℝ)..1, (g x - ψ x) ^ 2 < ε := by
  obtain ⟨ψ₀, hc₀, hs₀, h₀⟩ := MemLp.exist_eLpNorm_sub_le (p := 2) (by norm_num) (by norm_num) hg
    (ε := √(ε / 8)) (by positivity)
  have hL₀ : L2 ψ₀ := L2_of_continuous hs₀.continuous
  have h1 := N_le_of_eLpNorm_le (hg.sub hL₀) (sqrt_nonneg _) h₀
  rw [sq_sqrt (by positivity)] at h1
  obtain ⟨M, hM⟩ := hc₀.exists_bound_of_continuous hs₀.continuous
  set δ := min (1 / 4) (ε / (16 * (M ^ 2 + 1))) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ2 : δ * (16 * (M ^ 2 + 1)) ≤ ε := by
    have := min_le_right (1 / 4) (ε / (16 * (M ^ 2 + 1)))
    rwa [← hδ, le_div_iff₀ (by positivity)] at this
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 2 - δ, 1 / 2 - δ / 2, by linarith, by linarith⟩
  have hχ1 : ∀ x ∈ Icc δ (1 - δ), χ x = 1 := by
    intro x hx
    refine χ.one_of_mem_closedBall ?_
    rw [Real.closedBall_eq_Icc]
    exact ⟨by change 1 / 2 - (1 / 2 - δ) ≤ x; linarith [hx.1],
      by change x ≤ 1 / 2 + (1 / 2 - δ); linarith [hx.2]⟩
  have hT : IsTest (fun x => χ x * ψ₀ x) :=
    isTest_bump_mul (by change 1 / 2 - δ / 2 < 1 / 2; linarith) hs₀
  refine ⟨_, hT, ?_⟩
  -- the cut-off error
  set q : ℝ → ℝ := fun x => (ψ₀ x - χ x * ψ₀ x) ^ 2 with hq
  have hqc : Continuous q := by
    have := χ.continuous; have := hs₀.continuous; fun_prop
  have hqM : ∀ x, ‖q x‖ ≤ M ^ 2 := by
    intro x
    have a1 : |ψ₀ x| ≤ M := by simpa using hM x
    have a2 : 0 ≤ 1 - χ x := by linarith [χ.le_one (x := x)]
    have a3 : 1 - χ x ≤ 1 := by linarith [χ.nonneg (x := x)]
    have e : q x = (1 - χ x) ^ 2 * |ψ₀ x| ^ 2 := by simp only [hq, sq_abs]; ring
    rw [e, Real.norm_of_nonneg (by positivity)]
    calc (1 - χ x) ^ 2 * |ψ₀ x| ^ 2 ≤ 1 * M ^ 2 := by
          gcongr
          nlinarith
      _ = M ^ 2 := one_mul _
  have hq0 : ∀ x ∈ Icc δ (1 - δ), q x = 0 := by
    intro x hx; simp only [hq, hχ1 x hx]; ring
  have hI : ∀ a b, IntervalIntegrable q volume a b := fun a b => hqc.intervalIntegrable a b
  have b1 : ∫ x in (0 : ℝ)..δ, q x ≤ M ^ 2 * δ := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := δ) (fun x _ => hqM x)
    rw [sub_zero, abs_of_pos hδ0] at this
    exact (le_abs_self _).trans this
  have b2 : ∫ x in δ..(1 - δ), q x = 0 := by
    rw [integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => hq0 x (by
      rwa [uIcc_of_le (by linarith)] at hx))]
    simp
  have b3 : ∫ x in (1 - δ)..1, q x ≤ M ^ 2 * δ := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 - δ) (b := 1) (fun x _ => hqM x)
    rw [sub_sub_cancel, abs_of_pos hδ0] at this
    exact (le_abs_self _).trans this
  have h2 : ∫ x in (0 : ℝ)..1, q x ≤ ε / 8 := by
    rw [← integral_add_adjacent_intervals (hI 0 (1 - δ)) (hI (1 - δ) 1),
      ← integral_add_adjacent_intervals (hI 0 δ) (hI δ (1 - δ)), b2]
    nlinarith
  have h3 := N_add (hg.sub hL₀) (hL₀.sub hT.L2)
  simp only [Pi.sub_apply, sub_add_sub_cancel] at h3 h1
  simp only [hq] at h2
  linarith

/-- The same with vanishing means. -/
lemma exists_test_approx_mean_zero {g : ℝ → ℝ} (hg : L2 g) (h0 : ∫ x in (0 : ℝ)..1, g x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ, IsTest ψ ∧ ∫ x in (0 : ℝ)..1, ψ x = 0 ∧ ∫ x in (0 : ℝ)..1, (g x - ψ x) ^ 2 < ε := by
  let χ : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hJ : 0 < ∫ x in (0 : ℝ)..1, χ x :=
    intervalIntegral.integral_pos zero_lt_one χ.continuous.continuousOn (fun x _ => χ.nonneg)
      ⟨1 / 2, by norm_num, by
        rw [χ.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))]; norm_num⟩
  set J := ∫ x in (0 : ℝ)..1, χ x with hJdef
  set ρ : ℝ → ℝ := fun x => χ x * J⁻¹ with hρ
  have hρ1 : ∫ x in (0 : ℝ)..1, ρ x = 1 := by
    simp only [hρ]; rw [intervalIntegral.integral_mul_const, ← hJdef, mul_inv_cancel₀ hJ.ne']
  set K := ∫ x in (0 : ℝ)..1, ρ x ^ 2 with hK
  have hK0 : 0 ≤ K := N_nonneg ρ
  obtain ⟨ψ₁, hT₁, h₁⟩ := exists_test_approx hg (ε := ε / (4 * (1 + K))) (by positivity)
  set m := ∫ x in (0 : ℝ)..1, ψ₁ x with hm
  have hTρ : IsTest (fun x => χ x * (J⁻¹ * m)) :=
    isTest_bump_mul (by change (1 : ℝ) / 4 < 1 / 2; norm_num) contDiff_const
  have eρ : (fun x => χ x * (J⁻¹ * m)) = fun x => m * ρ x := by
    ext x; simp only [hρ]; ring
  rw [eρ] at hTρ
  refine ⟨ψ₁ - fun x => m * ρ x, hT₁.sub hTρ, ?_, ?_⟩
  · simp only [Pi.sub_apply]
    rw [intervalIntegral.integral_sub hT₁.L2.intervalIntegrable hTρ.L2.intervalIntegrable,
      intervalIntegral.integral_const_mul, hρ1, ← hm]; ring
  · have hm2 : m ^ 2 ≤ ∫ x in (0 : ℝ)..1, (g x - ψ₁ x) ^ 2 := by
      have := sq_integral_le (hg.sub hT₁.L2) (x := 1) (by simp)
      simp only [Pi.sub_apply] at this
      rw [intervalIntegral.integral_sub hg.intervalIntegrable hT₁.L2.intervalIntegrable, h0, ← hm,
        zero_sub, neg_sq] at this
      exact this
    have h3 := N_add (hg.sub hT₁.L2) hTρ.L2
    have e : ∫ x in (0 : ℝ)..1, (m * ρ x) ^ 2 = m ^ 2 * K := by
      simp_rw [mul_pow]; rw [intervalIntegral.integral_const_mul]
    rw [e] at h3
    have e2 : ∀ x, g x - (ψ₁ - fun x => m * ρ x) x = (g - ψ₁) x + m * ρ x := by
      intro x; simp only [Pi.sub_apply]; ring
    simp_rw [e2]
    rw [lt_div_iff₀ (by positivity)] at h₁
    simp only [Pi.sub_apply] at h3 ⊢
    nlinarith [mul_le_mul_of_nonneg_right hm2 hK0]

lemma IsTest.exists_Icc {φ : ℝ → ℝ} (h : IsTest φ) :
    ∃ a b : ℝ, 0 < a ∧ b < 1 ∧ ∀ x ∉ Icc a b, φ x = 0 := by
  rcases (tsupport φ).eq_empty_or_nonempty with he | hne
  · exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, fun x _ =>
      image_eq_zero_of_notMem_tsupport (by simp [he])⟩
  · have hc : IsCompact (tsupport φ) := h.compact
    obtain ⟨a, ha, ha'⟩ := hc.exists_isLeast hne
    obtain ⟨b, hb, hb'⟩ := hc.exists_isGreatest hne
    exact ⟨a, b, (h.supp ha).1, (h.supp hb).2, fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hx' => hx ⟨ha' hx', hb' hx'⟩⟩

/-- The primitive of a mean-zero test function is a test function. -/
lemma IsTest.primitive {ψ : ℝ → ℝ} (h : IsTest ψ) (h0 : ∫ x in (0 : ℝ)..1, ψ x = 0) :
    IsTest (fun x => ∫ t in (0 : ℝ)..x, ψ t) ∧ deriv (fun x => ∫ t in (0 : ℝ)..x, ψ t) = ψ := by
  have hψ := h.smooth.continuous
  have hd : ∀ x, HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, ψ t) (ψ x) x :=
    fun x => hψ.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  have hderiv : deriv (fun x => ∫ t in (0 : ℝ)..x, ψ t) = ψ := funext fun x => (hd x).deriv
  obtain ⟨a, b, ha, hb, hab⟩ := h.exists_Icc
  have hsupp : Function.support (fun x => ∫ t in (0 : ℝ)..x, ψ t) ⊆ Icc a b := by
    intro x hx
    by_contra hxab
    apply hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hxab
    rcases hxab with hxa | hxb
    · change ∫ t in (0 : ℝ)..x, ψ t = 0
      rw [integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => hab t fun ht' => ?_)]
      · simp
      · have : t ≤ max 0 x := ht.2
        rcases le_max_iff.1 this with h1 | h1 <;> linarith [ht'.1]
    · change ∫ t in (0 : ℝ)..x, ψ t = 0
      rw [← integral_add_adjacent_intervals (hψ.intervalIntegrable 0 1) (hψ.intervalIntegrable 1 x),
        h0, zero_add, integral_congr (g := fun _ => (0 : ℝ)) (fun t ht => hab t fun ht' => ?_)]
      · simp
      · have : min 1 x ≤ t := ht.1
        rcases min_le_iff.1 this with h1 | h1 <;> linarith [ht'.2]
  refine ⟨⟨?_, ?_, ?_⟩, hderiv⟩
  · rw [contDiff_infty_iff_deriv, hderiv]
    exact ⟨fun x => (hd x).differentiableAt, h.smooth⟩
  · exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsupp
  · exact (closure_minimal hsupp isClosed_Icc).trans (Icc_subset_Ioo ha hb)

/-- Conversely, every `u` with `IsH01 u` is in the closure of the test functions. -/
theorem IsH01.inClosure {v : ℝ → ℝ} (hv : IsH01 v) : InClosure v (deriv v) := by
  have hg : DirichletPoincare.L2 (deriv v) := hv.deriv_sq
  have h0 : ∫ x in (0 : ℝ)..1, deriv v x = 0 := by
    rw [hv.ac.integral_deriv_eq_sub, hv.zero_left, hv.zero_right, sub_zero]
  refine ⟨hv.L2, hg, fun ε hε => ?_⟩
  obtain ⟨ψ, hψ, hψ0, hψε⟩ := exists_test_approx_mean_zero hg h0 hε
  obtain ⟨hφ, hφd⟩ := hψ.primitive hψ0
  refine ⟨_, hφ, ?_, by rwa [hφd]⟩
  refine lt_of_le_of_lt ?_ hψε
  calc ∫ x in (0 : ℝ)..1, (v x - ∫ t in (0 : ℝ)..x, ψ t) ^ 2
      ≤ ∫ _ in (0 : ℝ)..1, (∫ t in (0 : ℝ)..1, (deriv v t - ψ t) ^ 2) :=
        integral_mono_on zero_le_one (L2.sq (hv.L2.sub hφ.L2)) (by simp) fun x hx => by
          have hsub : uIcc 0 x ⊆ uIcc (0 : ℝ) 1 := by
            rw [uIcc_of_le hx.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hx.2
          have e : v x - ∫ t in (0 : ℝ)..x, ψ t = ∫ t in (0 : ℝ)..x, (deriv v t - ψ t) := by
            rw [intervalIntegral.integral_sub (hg.intervalIntegrable.mono_set hsub)
              (hψ.L2.intervalIntegrable.mono_set hsub), (hv.ac.mono hsub).integral_deriv_eq_sub,
              hv.zero_left, sub_zero]
          rw [e]
          exact sq_integral_le (hg.sub hψ.L2) hx
    _ = ∫ t in (0 : ℝ)..1, (deriv v t - ψ t) ^ 2 := by simp

/-- The Rayleigh quotients over the closure definition of `H₀¹(0,1)`. -/
def quotientsClosure : Set ℝ :=
  {r | ∃ u g : ℝ → ℝ, InClosure u g ∧ ¬ u =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 ∧
    ∫ x in (0 : ℝ)..1, u x = 0 ∧ ∫ x in (0 : ℝ)..1, x * u x = 0 ∧
    r = (∫ x in (0 : ℝ)..1, g x ^ 2) / ∫ x in (0 : ℝ)..1, u x ^ 2}

theorem quotientsClosure_eq : quotientsClosure = quotients := by
  have hI : uIoc (0 : ℝ) 1 = Ioc 0 1 := uIoc_of_le zero_le_one
  ext r
  constructor
  · rintro ⟨u, g, h, hne, h0, h1, rfl⟩
    obtain ⟨v, hv, huv, hgv⟩ := h.exists_rep
    rw [← hI] at huv hgv hne
    refine ⟨v, hv, ?_, ?_, ?_, ?_⟩
    · by_contra hall
      push Not at hall
      refine hne (huv.trans ?_)
      rw [hI, Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      exact .of_forall fun x hx => hall x (Ioc_subset_Icc_self hx)
    · exact (integral_congr_ae_restrict (huv.mono fun x hx => hx.symm)).trans h0
    · exact (integral_congr_ae_restrict (g := fun x => x * u x)
        (huv.mono fun x hx => by simp only [hx])).trans h1
    · congr 1
      · exact integral_congr_ae_restrict (hgv.mono fun x hx => by simp only [hx])
      · exact integral_congr_ae_restrict (huv.mono fun x hx => by simp only [hx])
  · rintro ⟨v, hv, hne, h0, h1, rfl⟩
    refine ⟨v, deriv v, hv.inClosure, fun hz => ?_, h0, h1, rfl⟩
    have hpos := integral_sq_pos hv.continuousOn hne
    rw [← hI] at hz
    rw [integral_congr_ae_restrict (g := fun _ => (0 : ℝ))
      (hz.mono fun x hx => by simp [hx])] at hpos
    simp at hpos

/-- **The sharp constant for the textbook space** `H₀¹(0,1)` = closure of `C_c^∞(0,1)`. -/
theorem sharp_constant_closure :
    ∃ z : ℝ, IsLeast {y : ℝ | 0 < y ∧ tan y = y} z ∧
      IsLeast quotientsClosure (4 * z ^ 2) ∧ sInf quotientsClosure = 4 * z ^ 2 ∧
      (2019072855634517187241 / 25000000000000000000 : ℝ) < sInf quotientsClosure ∧
      sInf quotientsClosure < (12323442722488347321 / 152587890625000000 : ℝ) := by
  rw [quotientsClosure_eq]; exact sharp_constant

end DirichletPoincare
