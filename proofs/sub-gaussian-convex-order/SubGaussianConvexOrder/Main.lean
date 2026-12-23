module

public import SubGaussianConvexOrder.TwoPoint
public import SubGaussianConvexOrder.ConvexHinge
public import SubGaussianConvexOrder.GaussianTail

@[expose] public section

/-!
# The sharp one-dimensional convex sub-Gaussian comparison constant (moment generating function form)

Question: find the least `C` such that every real random variable `X` with
`E exp (l X) ≤ exp (l² / 2)` for all real `l` satisfies `E φ(X) ≤ E φ(√C G)` for all convex `φ`,
where `G` is standard Gaussian.

Answer: `C = π / 2` (`sharp_constant`).
-/

open Real Set Filter Topology MeasureTheory ProbabilityTheory

noncomputable section

namespace SubGaussianConvexOrder

/-- `E exp (l X) ≤ exp (l² / 2)` for every real `l`. The expectation is the Lebesgue integral with
values in `[0, ∞]`, so that no integrability has to be assumed. -/
def IsSubGaussian {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : Prop :=
  ∀ l : ℝ, ∫⁻ ω, ENNReal.ofReal (exp (l * X ω)) ∂P ≤ ENNReal.ofReal (exp (l ^ 2 / 2))

/-- The expectation of a real function with values in `[-∞, ∞]`: the integral of the positive part
minus the integral of the negative part. For convex functions of the variables considered here the
negative part always has a finite integral (`lintegral_neg_part_lt_top`). -/
def extExp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) : EReal :=
  ((∫⁻ ω, ENNReal.ofReal (Y ω) ∂P : ENNReal) : EReal)
    - ((∫⁻ ω, ENNReal.ofReal (-Y ω) ∂P : ENNReal) : EReal)

/-- `C` is admissible if `E φ(X) ≤ E φ(√C G)` for every real random variable `X`, on any probability
space, with `E exp (l X) ≤ exp (l² / 2)` for all `l`, and for every convex `φ : ℝ → ℝ`. -/
def Admissible (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → ℝ),
    AEMeasurable X P → IsSubGaussian P X → ∀ φ : ℝ → ℝ, ConvexOn ℝ univ φ →
      extExp P (fun ω => φ (X ω)) ≤ extExp (gaussianReal 0 1) (fun x => φ (√C * x))

/-! ### Sub-Gaussian laws -/

section Law

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma IsSubGaussian.integrable_exp (h : IsSubGaussian μ fun x : ℝ => x) (l : ℝ) :
    Integrable (fun x : ℝ => exp (l * x)) μ := by
  refine ⟨by fun_prop, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => (exp_pos _).le)]
  exact (h l).trans_lt ENNReal.ofReal_lt_top

omit [IsProbabilityMeasure μ] in
lemma IsSubGaussian.integral_exp_le (h : IsSubGaussian μ fun x : ℝ => x) (l : ℝ) :
    ∫ x, exp (l * x) ∂μ ≤ exp (l ^ 2 / 2) := by
  have h1 := h l
  rw [← ofReal_integral_eq_lintegral_ofReal (h.integrable_exp l)
    (Eventually.of_forall fun x => (exp_pos _).le)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).1 h1

omit [IsProbabilityMeasure μ] in
lemma IsSubGaussian.integrable_id (h : IsSubGaussian μ fun x : ℝ => x) :
    Integrable (fun x : ℝ => x) μ := by
  refine ((h.integrable_exp 1).add (h.integrable_exp (-1))).mono' (by fun_prop)
    (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, one_mul, neg_mul, norm_eq_abs]
  rw [abs_le]
  constructor
  · linarith [add_one_le_exp (-x), exp_pos x]
  · linarith [add_one_le_exp x, exp_pos (-x)]

lemma IsSubGaussian.mean_zero (h : IsSubGaussian μ fun x : ℝ => x) : ∫ x, x ∂μ = 0 := by
  have h1 : ∀ l : ℝ, l * ∫ x, x ∂μ ≤ exp (l ^ 2 / 2) - 1 := by
    intro l
    have h2 : ∫ x, (l * x + 1) ∂μ ≤ ∫ x, exp (l * x) ∂μ :=
      integral_mono ((h.integrable_id.const_mul l).add (integrable_const 1)) (h.integrable_exp l)
        fun x => add_one_le_exp _
    rw [integral_add (h.integrable_id.const_mul l) (integrable_const 1), integral_const_mul] at h2
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h2
    linarith [h.integral_exp_le l]
  have h3 : ∀ l ∈ Ioc (0 : ℝ) 1, |∫ x, x ∂μ| ≤ l := by
    intro l hl
    have hl2 : l ^ 2 ≤ 1 := by nlinarith [hl.1, hl.2]
    have h4 : exp (l ^ 2 / 2) - 1 ≤ l ^ 2 := by
      have := abs_exp_sub_one_le (x := l ^ 2 / 2) (by rw [abs_le]; constructor <;> nlinarith)
      rw [abs_of_nonneg (by positivity : 0 ≤ l ^ 2 / 2)] at this
      linarith [(abs_le.1 this).2]
    have h5 := h1 l
    have h6 := h1 (-l)
    rw [neg_sq] at h6
    rw [abs_le]
    constructor
    · have : l * (-∫ x, x ∂μ) ≤ l * l := by linarith
      linarith [le_of_mul_le_mul_left this hl.1]
    · have : l * ∫ x, x ∂μ ≤ l * l := by linarith
      exact le_of_mul_le_mul_left this hl.1
  have h7 : |∫ x, x ∂μ| ≤ 0 := by
    have h8 : Tendsto (fun l : ℝ => l) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h8 ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with l hl using h3 l hl
  exact abs_eq_zero.1 (le_antisymm h7 (abs_nonneg _))

/-- Jensen's inequality on a set: `μ(A) exp (∫_A f / μ(A)) ≤ ∫_A exp f`. -/
lemma jensen_set {A : Set ℝ} (hA : 0 < μ.real A) {l : ℝ}
    (hi : Integrable (fun x : ℝ => x) μ) (he : Integrable (fun x : ℝ => exp (l * x)) μ) :
    μ.real A * exp (l * (∫ x in A, x ∂μ) / μ.real A) ≤ ∫ x in A, exp (l * x) ∂μ := by
  set p := μ.real A
  set m := ∫ x in A, x ∂μ
  set a := l * m / p with ha
  have h1 : ∀ x : ℝ, exp a * (l * x + (1 - a)) ≤ exp (l * x) := by
    intro x
    have := add_one_le_exp (l * x - a)
    calc exp a * (l * x + (1 - a)) = exp a * (l * x - a + 1) := by ring
      _ ≤ exp a * exp (l * x - a) := mul_le_mul_of_nonneg_left this (exp_pos _).le
      _ = exp (l * x) := by rw [← exp_add]; congr 1; ring
  have hi1 : Integrable (fun x : ℝ => l * x + (1 - a)) (μ.restrict A) :=
    (hi.const_mul l).integrableOn.add (integrable_const _)
  have h2 : ∫ x in A, exp a * (l * x + (1 - a)) ∂μ ≤ ∫ x in A, exp (l * x) ∂μ :=
    integral_mono (hi1.const_mul _) he.integrableOn h1
  refine le_trans (le_of_eq ?_) h2
  rw [integral_const_mul, integral_add (hi.const_mul l).integrableOn (integrable_const _),
    integral_const_mul, setIntegral_const, smul_eq_mul]
  change p * exp a = exp a * (l * m + p * (1 - a))
  rw [ha]; field_simp; ring

/-- The stop-loss transform of a sub-Gaussian law is at most that of `√(π/2) G`. -/
theorem IsSubGaussian.hinge_le (h : IsSubGaussian μ fun x : ℝ => x) (u : ℝ) :
    ∫ x, max (x - u) 0 ∂μ ≤ ∫ x, max (√(π / 2) * x - u) 0 ∂gauss := by
  have hi := h.integrable_id
  have h0 := h.mean_zero
  have hsum : ∫ x in Ioi u, x ∂μ + ∫ x in (Ioi u)ᶜ, x ∂μ = 0 := by
    rw [integral_add_compl measurableSet_Ioi hi, h0]
  have hp1 : μ.real (Ioi u)ᶜ = 1 - μ.real (Ioi u) := probReal_compl_eq_one_sub measurableSet_Ioi
  have hL : ∫ x, max (x - u) 0 ∂μ = ∫ x in Ioi u, x ∂μ - u * μ.real (Ioi u) := by
    have e : ∀ x : ℝ, max (x - u) 0 = (Ioi u).indicator (fun x => x - u) x := by
      intro x
      by_cases hx : x ∈ Ioi u
      · rw [indicator_of_mem hx, max_eq_left (by linarith [mem_Ioi.1 hx])]
      · rw [indicator_of_notMem hx, max_eq_right (by linarith [not_lt.1 (fun h => hx (mem_Ioi.2 h))])]
    simp only [e]
    rw [integral_indicator measurableSet_Ioi, integral_sub hi.integrableOn
      (integrable_const u).integrableOn, setIntegral_const, smul_eq_mul, mul_comm]
  have hRi : Integrable (fun x => √(π / 2) * x - u) gauss :=
    (integrable_id_gauss.const_mul _).sub (integrable_const u)
  rcases (measureReal_nonneg (μ := μ) (s := Ioi u)).eq_or_lt with hp | hp
  · -- `X ≤ u` almost surely
    have : ∫ x in Ioi u, x ∂μ = 0 :=
      setIntegral_measure_zero _ ((measureReal_eq_zero_iff).1 hp.symm)
    rw [hL, this, ← hp]
    simpa using integral_nonneg (μ := gauss) fun x => le_max_right (√(π / 2) * x - u) 0
  rcases (measureReal_le_one (μ := μ) (s := Ioi u)).eq_or_lt with hp' | hp'
  · -- `X > u` almost surely
    have h2 : ∫ x in (Ioi u)ᶜ, x ∂μ = 0 :=
      setIntegral_measure_zero _ ((measureReal_eq_zero_iff).1 (by rw [hp1, hp']; ring))
    rw [hL, hp', show ∫ x in Ioi u, x ∂μ = 0 by linarith]
    calc 0 - u * 1 = ∫ x, (√(π / 2) * x - u) ∂gauss := by
          rw [integral_sub (integrable_id_gauss.const_mul _) (integrable_const u),
            integral_const_mul, integral_id_gaussianReal]
          simp
      _ ≤ _ := integral_mono hRi hRi.pos_part fun x => le_max_left _ _
  · -- the main case
    obtain ⟨z, hz⟩ := exists_quantile hp hp'
    have hpc : 0 < μ.real (Ioi u)ᶜ := by rw [hp1]; linarith
    have hmgf : ∀ l : ℝ, μ.real (Ioi u) * exp (l * (∫ x in Ioi u, x ∂μ) / μ.real (Ioi u))
        + (1 - μ.real (Ioi u)) * exp (-(l * (∫ x in Ioi u, x ∂μ) / (1 - μ.real (Ioi u))))
        ≤ exp (l ^ 2 / 2) := by
      intro l
      have j1 := jensen_set hp hi (h.integrable_exp l)
      have j2 := jensen_set hpc hi (h.integrable_exp l)
      rw [hp1, show ∫ x in (Ioi u)ᶜ, x ∂μ = -∫ x in Ioi u, x ∂μ by linarith, mul_neg, neg_div] at j2
      have j3 := integral_add_compl (measurableSet_Ioi (a := u)) (h.integrable_exp l)
      linarith [h.integral_exp_le l]
    have hm := two_point_bound hp hp' hz hmgf
    have hq : gauss.real (Ioi z) = μ.real (Ioi u) := by
      have hpi : √(π / 2) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
      rw [gauss_real_Ioi, hz, sqrt_two_pi]; field_simp; ring
    have := gauss_hinge_ge z u
    rw [hq] at this
    rw [hL]; linarith

end Law

/-! ### The upper bound -/

lemma IsSubGaussian.map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hX : AEMeasurable X P) (h : IsSubGaussian P X) : IsSubGaussian (P.map X) fun x : ℝ => x := by
  intro l
  rw [lintegral_map' (by fun_prop) hX]
  exact h l

/-- **Upper bound.** If `E exp (l X) ≤ exp (l²/2)` for all `l`, `φ` is convex and `φ(√(π/2) G)` is
integrable, then `φ(X)` is integrable and `E φ(X) ≤ E φ(√(π/2) G)`. -/
theorem convex_domination {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) (h : IsSubGaussian P X) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ univ φ) (hi : Integrable (fun x => φ (√(π / 2) * x)) (gaussianReal 0 1)) :
    Integrable (fun ω => φ (X ω)) P ∧
      ∫ ω, φ (X ω) ∂P ≤ ∫ x, φ (√(π / 2) * x) ∂(gaussianReal 0 1) := by
  have hφc := continuous_of_convex hφ
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
  have hm : Measurable fun x : ℝ => √(π / 2) * x := by fun_prop
  have : IsProbabilityMeasure (gauss.map fun x => √(π / 2) * x) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance
  have h' := h.map hX
  have key := convex_domination_of_hinge (μ := P.map X) (ν := gauss.map fun x => √(π / 2) * x)
    h'.integrable_id
    ((integrable_map_measure (by fun_prop) hm.aemeasurable).2 (integrable_id_gauss.const_mul _))
    (by
      rw [h'.mean_zero, integral_map hm.aemeasurable (by fun_prop), integral_const_mul,
        integral_id_gaussianReal, mul_zero])
    (by
      intro u
      rw [integral_map hm.aemeasurable (by fun_prop)]
      exact h'.hinge_le u)
    hφ ((integrable_map_measure (by fun_prop) hm.aemeasurable).2 hi)
  rw [integrable_map_measure (by fun_prop) hX, integral_map hX (by fun_prop),
    integral_map hm.aemeasurable (by fun_prop)] at key
  exact key

/-- A convex function has an affine minorant, so its negative part is integrable. -/
lemma lintegral_neg_part_lt_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Integrable Y P) {φ : ℝ → ℝ}
    (hφ : ConvexOn ℝ univ φ) : ∫⁻ ω, ENNReal.ofReal (-φ (Y ω)) ∂P < ⊤ := by
  have h1 : ∀ x, -φ x ≤ |φ 0| + |slopeFn hφ 0| * |x| := by
    intro x
    have h2 := psiFn_nonneg hφ x
    rw [psiFn] at h2
    have h3 := neg_abs_le (φ 0)
    have h4 := neg_abs_le (slopeFn hφ 0 * x)
    rw [abs_mul] at h4
    linarith
  have hi : Integrable (fun ω => |φ 0| + |slopeFn hφ 0| * |Y ω|) P :=
    (integrable_const _).add (hY.abs.const_mul _)
  calc ∫⁻ ω, ENNReal.ofReal (-φ (Y ω)) ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (|φ 0| + |slopeFn hφ 0| * |Y ω|) ∂P :=
        lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (h1 _)
    _ < ⊤ := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => by positivity)).1 hi.2

/-- For integrable functions `extExp` is the usual expectation. -/
lemma extExp_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (hY : Integrable Y P) : extExp P Y = ((∫ ω, Y ω ∂P : ℝ) : EReal) := by
  have h1 : ∫⁻ ω, ENNReal.ofReal (Y ω) ∂P ≠ ⊤ := (hY.lintegral_lt_top).ne
  have h2 : ∫⁻ ω, ENNReal.ofReal (-Y ω) ∂P ≠ ⊤ := (hY.neg.lintegral_lt_top).ne
  have e : ∀ a : ENNReal, a ≠ ⊤ → ((a.toReal : ℝ) : EReal) = (a : EReal) := fun a ha => by
    rw [← EReal.toReal_coe_ennreal, EReal.coe_toReal (by simpa using ha) (by simp)]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hY, EReal.coe_sub, e _ h1, e _ h2]
  rfl

theorem admissible_pi_div_two : Admissible (π / 2) := by
  refine ⟨by positivity, fun Ω _ P _ X hX h φ hφ => ?_⟩
  have hφc := continuous_of_convex hφ
  have hG : Integrable (fun x => √(π / 2) * x) gauss := integrable_id_gauss.const_mul _
  by_cases hi : Integrable (fun x => φ (√(π / 2) * x)) gauss
  · obtain ⟨h1, h2⟩ := convex_domination hX h hφ hi
    rw [extExp_eq h1, extExp_eq hi]
    exact EReal.coe_le_coe_iff.2 h2
  · have hneg := lintegral_neg_part_lt_top hG hφ
    have hpos : ∫⁻ x, ENNReal.ofReal (φ (√(π / 2) * x)) ∂gauss = ⊤ := by
      by_contra hne
      refine hi ⟨by fun_prop, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      have e : ∀ x, ENNReal.ofReal ‖φ (√(π / 2) * x)‖
          = ENNReal.ofReal (φ (√(π / 2) * x)) + ENNReal.ofReal (-φ (√(π / 2) * x)) := by
        intro x
        rcases le_total 0 (φ (√(π / 2) * x)) with h0 | h0
        · rw [norm_of_nonneg h0, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h0), add_zero]
        · rw [norm_of_nonpos h0, ENNReal.ofReal_of_nonpos h0, zero_add]
      simp only [e]
      rw [lintegral_add_left (by fun_prop)]
      exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hne, hneg⟩
    have : extExp gauss (fun x => φ (√(π / 2) * x)) = ⊤ := by
      rw [extExp, hpos, EReal.coe_ennreal_top]
      exact EReal.top_sub (by simpa using hneg.ne)
    rw [this]; exact le_top

/-! ### Sharpness -/

/-- The law of a random sign. -/
def signLaw : Measure ℝ := (2⁻¹ : ENNReal) • Measure.dirac 1 + (2⁻¹ : ENNReal) • Measure.dirac (-1)

instance : IsProbabilityMeasure signLaw := ⟨by
  simp [signLaw, ENNReal.inv_two_add_inv_two]⟩

lemma signLaw_isSubGaussian : IsSubGaussian signLaw fun x : ℝ => x := by
  intro l
  rw [signLaw, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac]
  have h2 : (2⁻¹ : ENNReal) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  rw [h2, smul_eq_mul, smul_eq_mul, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc 1 / 2 * exp (l * 1) + 1 / 2 * exp (l * -1) = cosh l := by
        rw [cosh_eq, mul_one, mul_neg_one]; ring
    _ ≤ exp (l ^ 2 / 2) := cosh_le_exp_half_sq l

/-- **Lower bound**, tested on a random sign and `φ = |·|`. -/
theorem pi_div_two_le_of_admissible {C : ℝ} (hC : Admissible C) : π / 2 ≤ C := by
  obtain ⟨hC0, h⟩ := hC
  have h1 := h ℝ signLaw (fun x => x) aemeasurable_id signLaw_isSubGaussian (fun x => |x|)
    ((convexOn_id convex_univ).sup (concaveOn_id convex_univ).neg)
  have hi : Integrable (fun x : ℝ => |x|) signLaw := signLaw_isSubGaussian.integrable_id.abs
  have hi2 : Integrable (fun x : ℝ => |√C * x|) gauss := (integrable_id_gauss.const_mul _).abs
  rw [extExp_eq hi, extExp_eq hi2, EReal.coe_le_coe_iff] at h1
  have e1 : ∫ x, |x| ∂signLaw = 1 := by
    have : (fun x : ℝ => |x|) =ᵐ[signLaw] fun _ => 1 := by
      rw [signLaw, EventuallyEq, ae_add_measure_iff]
      constructor <;> refine Measure.ae_smul_measure ?_ _ <;> rw [ae_dirac_eq] <;> simp
    rw [integral_congr_ae this]; simp
  have e2 : ∫ x, |√C * x| ∂gauss = √C * ∫ x, |x| ∂gauss := by
    simp only [abs_mul, abs_of_nonneg (sqrt_nonneg C)]
    rw [integral_const_mul]
  rw [e1, e2, ← gauss_integral_abs] at h1
  have hpos : 0 < ∫ x, |x| ∂gauss := by
    have h2 := gauss_integral_abs
    have h3 : 0 ≤ ∫ x, |x| ∂gauss := integral_nonneg fun x => abs_nonneg x
    rcases h3.eq_or_lt with h4 | h4
    · rw [← h4] at h2; simp at h2
    · exact h4
  have h5 : √(π / 2) ≤ √C := le_of_mul_le_mul_right h1 hpos
  exact (sqrt_le_sqrt_iff hC0).1 h5

/-- **Main theorem.** The least `C` such that every real `X` with `E exp (l X) ≤ exp (l² / 2)` for
all `l` satisfies `E φ(X) ≤ E φ(√C G)` for all convex `φ` is `C = π / 2`. -/
theorem sharp_constant : IsLeast {C : ℝ | Admissible C} (π / 2) :=
  ⟨admissible_pi_div_two, fun _ hC => pi_div_two_le_of_admissible hC⟩

end SubGaussianConvexOrder
