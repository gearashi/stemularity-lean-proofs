module

public import Mathlib

@[expose] public section

/-!
# From hinge functions to convex functions

If two laws on `ℝ` have the same mean and `∫ (x - u)₊ dμ ≤ ∫ (x - u)₊ dν` for every `u`, then
`∫ φ dμ ≤ ∫ φ dν` for every convex `φ : ℝ → ℝ` that is integrable for `ν`, and `φ` is then
integrable for `μ` as well.
-/

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace SubGaussianConvexOrder

section Representation

variable {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ)
include hφ

lemma monotone_rightDeriv' : Monotone fun x => derivWithin φ (Ioi x) x := by
  have := hφ.monotoneOn_rightDeriv
  rw [interior_univ] at this
  exact monotoneOn_univ.1 this

lemma continuous_of_convex : Continuous φ := by
  have := hφ.continuousOn isOpen_univ
  exact continuousOn_univ.1 this

/-- The right-continuous version of the slope of `φ`. -/
def slopeFn : StieltjesFunction ℝ := (monotone_rightDeriv' hφ).stieltjesFunction

lemma integral_slopeFn (a b : ℝ) : ∫ t in a..b, slopeFn hφ t = φ b - φ a := by
  have hmono := monotone_rightDeriv' hφ
  have h1 : ∫ t in a..b, derivWithin φ (Ioi t) t = φ b - φ a :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right (continuous_of_convex hφ).continuousOn
      (fun x _ => hφ.hasDerivWithinAt_rightDeriv_of_mem_interior (by rw [interior_univ]; trivial))
      hmono.intervalIntegrable
  rw [← h1]
  refine intervalIntegral.integral_congr_ae ?_
  have hc : {x | ¬ContinuousAt (fun x => derivWithin φ (Ioi x) x) x}.Countable :=
    hmono.countable_not_continuousAt
  filter_upwards [hc.ae_notMem volume] with x hx _
  have hx' : ContinuousAt (fun x => derivWithin φ (Ioi x) x) x := by
    by_contra h; exact hx h
  rw [slopeFn, hmono.stieltjesFunction_eq]
  exact rightLim_eq_of_tendsto (hx'.tendsto.mono_left nhdsWithin_le_nhds)

/-- `φ` minus a supporting line at `0`. -/
def psiFn (x : ℝ) : ℝ := φ x - φ 0 - slopeFn hφ 0 * x

lemma psiFn_eq (x : ℝ) : psiFn hφ x = ∫ t in (0 : ℝ)..x, (slopeFn hφ t - slopeFn hφ 0) := by
  rw [intervalIntegral.integral_sub (slopeFn hφ).mono.intervalIntegrable
    intervalIntegrable_const, integral_slopeFn, intervalIntegral.integral_const, psiFn]
  simp; ring

lemma ofReal_psiFn_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (psiFn hφ x) =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (x - s) ∂(slopeFn hφ).measure := by
  set G := slopeFn hφ
  have hi : IntervalIntegrable (fun t => G t - G 0) volume 0 x :=
    G.mono.intervalIntegrable.sub intervalIntegrable_const
  rw [psiFn_eq, intervalIntegral.integral_of_le hx, ofReal_integral_eq_lintegral_ofReal hi.1 ?_]
  swap
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    exact sub_nonneg.2 (G.mono ht.1.le)
  have h1 : ∀ t, ENNReal.ofReal (G t - G 0) = ∫⁻ s, (Ioc 0 t).indicator 1 s ∂G.measure := by
    intro t
    rw [lintegral_indicator_one measurableSet_Ioc, G.measure_Ioc]
  simp only [h1]
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioi]
  have h2 : ∀ t, (Ioc 0 x).indicator (fun t => ∫⁻ s, (Ioc 0 t).indicator 1 s ∂G.measure) t
      = ∫⁻ s, {q : ℝ × ℝ | 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ x}.indicator (1 : ℝ × ℝ → ENNReal) (t, s)
        ∂G.measure := by
    intro t
    by_cases ht : t ∈ Ioc 0 x
    · rw [indicator_of_mem ht]
      refine lintegral_congr fun s => ?_
      simp only [indicator_apply, mem_Ioc, mem_ofPred_eq, ht.2, and_true, Pi.one_apply]
    · rw [indicator_of_notMem ht]
      symm
      rw [lintegral_eq_zero_iff' (by
        refine Measurable.aemeasurable ?_
        refine (measurable_one.indicator ?_).comp (measurable_const.prodMk measurable_id)
        measurability)]
      refine Eventually.of_forall fun s => ?_
      simp only [indicator_apply, mem_ofPred_eq, Pi.zero_apply, ite_eq_right_iff]
      intro h
      exact absurd ⟨h.1.trans_le h.2.1, h.2.2⟩ ht
  have hms : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ x} := by measurability
  simp only [h2]
  rw [lintegral_lintegral_swap (f := fun t s => {q : ℝ × ℝ | 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 ≤ x}.indicator
    (1 : ℝ × ℝ → ENNReal) (t, s)) (measurable_one.indicator hms).aemeasurable]
  refine lintegral_congr fun s => ?_
  by_cases hs : 0 < s
  · rw [indicator_of_mem (mem_Ioi.2 hs), ← Real.volume_Icc, ← lintegral_indicator_one
      measurableSet_Icc]
    refine lintegral_congr fun t => ?_
    simp only [indicator_apply, mem_ofPred_eq, hs, true_and, mem_Icc, Pi.one_apply]
  · rw [indicator_of_notMem (by simpa using hs)]
    simp [hs]

lemma ofReal_psiFn_of_nonpos {x : ℝ} (hx : x ≤ 0) :
    ENNReal.ofReal (psiFn hφ x) =
      ∫⁻ s in Iic 0, ENNReal.ofReal (s - x) ∂(slopeFn hφ).measure := by
  set G := slopeFn hφ
  have hi : IntervalIntegrable (fun t => G 0 - G t) volume x 0 :=
    intervalIntegrable_const.sub G.mono.intervalIntegrable
  have e : psiFn hφ x = ∫ t in x..0, (G 0 - G t) := by
    rw [psiFn_eq, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    simp only [neg_sub]; rfl
  rw [e, intervalIntegral.integral_of_le hx, ofReal_integral_eq_lintegral_ofReal hi.1 ?_]
  swap
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun t ht => ?_
    exact sub_nonneg.2 (G.mono ht.2)
  have h1 : ∀ t, ENNReal.ofReal (G 0 - G t) = ∫⁻ s, (Ioc t 0).indicator 1 s ∂G.measure := by
    intro t
    rw [lintegral_indicator_one measurableSet_Ioc, G.measure_Ioc]
  simp only [h1]
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Iic]
  have h2 : ∀ t, (Ioc x 0).indicator (fun t => ∫⁻ s, (Ioc t 0).indicator 1 s ∂G.measure) t
      = ∫⁻ s, {q : ℝ × ℝ | q.2 ≤ 0 ∧ q.1 < q.2 ∧ x < q.1}.indicator (1 : ℝ × ℝ → ENNReal) (t, s)
        ∂G.measure := by
    intro t
    by_cases ht : t ∈ Ioc x 0
    · rw [indicator_of_mem ht]
      refine lintegral_congr fun s => ?_
      have : (t < s ∧ s ≤ 0) ↔ (s ≤ 0 ∧ t < s ∧ x < t) := by
        constructor
        · exact fun h => ⟨h.2, h.1, ht.1⟩
        · exact fun h => ⟨h.2.1, h.1⟩
      simp only [indicator_apply, mem_Ioc, mem_ofPred_eq, this, Pi.one_apply]
    · rw [indicator_of_notMem ht]
      symm
      rw [lintegral_eq_zero_iff' (by
        refine Measurable.aemeasurable ?_
        refine (measurable_one.indicator ?_).comp (measurable_const.prodMk measurable_id)
        measurability)]
      refine Eventually.of_forall fun s => ?_
      simp only [indicator_apply, mem_ofPred_eq, Pi.zero_apply, ite_eq_right_iff]
      intro h
      exact absurd ⟨h.2.2, h.2.1.le.trans h.1⟩ ht
  have hms : MeasurableSet {q : ℝ × ℝ | q.2 ≤ 0 ∧ q.1 < q.2 ∧ x < q.1} := by measurability
  simp only [h2]
  rw [lintegral_lintegral_swap (f := fun t s => {q : ℝ × ℝ | q.2 ≤ 0 ∧ q.1 < q.2 ∧ x < q.1}.indicator
    (1 : ℝ × ℝ → ENNReal) (t, s)) (measurable_one.indicator hms).aemeasurable]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ≤ 0
  · rw [indicator_of_mem (mem_Iic.2 hs), ← Real.volume_Ioo, ← lintegral_indicator_one
      measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    simp only [indicator_apply, mem_ofPred_eq, hs, true_and, mem_Ioo, and_comm, Pi.one_apply]
  · rw [indicator_of_notMem (by simpa using hs)]
    simp [hs]

/-- The hinge representation of a convex function. -/
lemma ofReal_psiFn (x : ℝ) :
    ENNReal.ofReal (psiFn hφ x) =
      (∫⁻ s in Ioi 0, ENNReal.ofReal (x - s) ∂(slopeFn hφ).measure)
        + ∫⁻ s in Iic 0, ENNReal.ofReal (s - x) ∂(slopeFn hφ).measure := by
  rcases le_total 0 x with hx | hx
  · rw [ofReal_psiFn_of_nonneg hφ hx]
    have : ∫⁻ s in Iic 0, ENNReal.ofReal (s - x) ∂(slopeFn hφ).measure = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Iic (g := 0)]
      · simp
      · intro s hs
        exact ENNReal.ofReal_of_nonpos (by linarith [mem_Iic.1 hs])
    rw [this, add_zero]
  · rw [ofReal_psiFn_of_nonpos hφ hx]
    have : ∫⁻ s in Ioi 0, ENNReal.ofReal (x - s) ∂(slopeFn hφ).measure = 0 := by
      rw [setLIntegral_congr_fun measurableSet_Ioi (g := 0)]
      · simp
      · intro s hs
        exact ENNReal.ofReal_of_nonpos (by linarith [mem_Ioi.1 hs])
    rw [this, zero_add]

lemma psiFn_nonneg (x : ℝ) : 0 ≤ psiFn hφ x := by
  rw [psiFn_eq]
  set G := slopeFn hφ
  rcases le_total 0 x with hx | hx
  · exact intervalIntegral.integral_nonneg hx fun t ht => sub_nonneg.2 (G.mono ht.1)
  · rw [intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_nonneg hx fun t ht => by linarith [G.mono ht.2]

end Representation

/-- Stop-loss comparison plus equal means gives convex domination. -/
theorem convex_domination_of_hinge {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable (fun x => x) μ) (hν : Integrable (fun x => x) ν)
    (hmean : ∫ x, x ∂μ = ∫ x, x ∂ν)
    (hinge : ∀ u : ℝ, ∫ x, max (x - u) 0 ∂μ ≤ ∫ x, max (x - u) 0 ∂ν)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ univ φ) (hi : Integrable φ ν) :
    Integrable φ μ ∧ ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν := by
  have hG : ∀ u : ℝ, ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → Integrable (fun x => x) ρ →
      ∫⁻ x, ENNReal.ofReal (x - u) ∂ρ = ENNReal.ofReal (∫ x, max (x - u) 0 ∂ρ) := by
    intro u ρ _ hρ
    have h0 : Integrable (fun x => max (x - u) 0) ρ := (hρ.sub (integrable_const u)).pos_part
    rw [ofReal_integral_eq_lintegral_ofReal h0
      (Eventually.of_forall fun x => le_max_right _ _)]
    refine lintegral_congr fun x => ?_
    rcases le_total (x - u) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  have hG' : ∀ u : ℝ, ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → Integrable (fun x => x) ρ →
      ∫⁻ x, ENNReal.ofReal (u - x) ∂ρ
        = ENNReal.ofReal (∫ x, max (x - u) 0 ∂ρ - (∫ x, x ∂ρ - u)) := by
    intro u ρ _ hρ
    have h0 : Integrable (fun x => max (x - u) 0) ρ := (hρ.sub (integrable_const u)).pos_part
    have h1 : ∫ x, max (x - u) 0 ∂ρ - (∫ x, x ∂ρ - u) = ∫ x, max (u - x) 0 ∂ρ := by
      have h2 : ∫ x, x ∂ρ - u = ∫ x, (x - u) ∂ρ := by
        rw [integral_sub hρ (integrable_const u)]; simp
      have h3 : Integrable (fun x => x - u) ρ := hρ.sub (integrable_const u)
      rw [h2, ← integral_sub h0 h3]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rcases le_total x u with h | h
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    have h4 : Integrable (fun x => max (u - x) 0) ρ := ((integrable_const u).sub hρ).pos_part
    rw [h1, ofReal_integral_eq_lintegral_ofReal h4
      (Eventually.of_forall fun x => le_max_right _ _)]
    refine lintegral_congr fun x => ?_
    rcases le_total (u - x) 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  -- the main comparison, for `ψ = φ - (supporting line)`
  have hswap : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ →
      ∫⁻ x, ENNReal.ofReal (psiFn hφ x) ∂ρ =
        (∫⁻ s in Ioi 0, ∫⁻ x, ENNReal.ofReal (x - s) ∂ρ ∂(slopeFn hφ).measure)
          + ∫⁻ s in Iic 0, ∫⁻ x, ENNReal.ofReal (s - x) ∂ρ ∂(slopeFn hφ).measure := by
    intro ρ _
    have m1 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (q.1 - q.2) := by fun_prop
    have m2 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (q.2 - q.1) := by fun_prop
    simp only [ofReal_psiFn hφ]
    rw [lintegral_add_left m1.lintegral_prod_right']
    congr 1
    · exact lintegral_lintegral_swap (f := fun x s => ENNReal.ofReal (x - s)) m1.aemeasurable
    · exact lintegral_lintegral_swap (f := fun x s => ENNReal.ofReal (s - x)) m2.aemeasurable
  have hle : ∫⁻ x, ENNReal.ofReal (psiFn hφ x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (psiFn hφ x) ∂ν := by
    rw [hswap μ inferInstance, hswap ν inferInstance]
    refine add_le_add (lintegral_mono fun s => ?_) (lintegral_mono fun s => ?_)
    · rw [hG s μ inferInstance hμ, hG s ν inferInstance hν]
      exact ENNReal.ofReal_le_ofReal (hinge s)
    · rw [hG' s μ inferInstance hμ, hG' s ν inferInstance hν, hmean]
      exact ENNReal.ofReal_le_ofReal (by linarith [hinge s])
  have hψc : Continuous (psiFn hφ) := by
    have := continuous_of_convex hφ
    unfold psiFn; fun_prop
  have hψν : Integrable (psiFn hφ) ν :=
    (hi.sub (integrable_const _)).sub (hν.const_mul _)
  have hψμ : Integrable (psiFn hφ) μ := by
    refine ⟨hψc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (psiFn_nonneg hφ))]
    refine hle.trans_lt ?_
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall (psiFn_nonneg hφ))).1 hψν.2
  have hψ : ∫ x, psiFn hφ x ∂μ ≤ ∫ x, psiFn hφ x ∂ν := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (psiFn_nonneg hφ))
      hψc.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall (psiFn_nonneg hφ)) hψc.aestronglyMeasurable]
    refine ENNReal.toReal_mono ?_ hle
    exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall (psiFn_nonneg hφ))).1 hψν.2).ne
  have e : φ = fun x => psiFn hφ x + (φ 0 + slopeFn hφ 0 * x) := by
    funext x; rw [psiFn]; ring
  have hl : ∀ ρ : Measure ℝ, IsProbabilityMeasure ρ → Integrable (fun x => x) ρ →
      Integrable (psiFn hφ) ρ → Integrable φ ρ ∧
        ∫ x, φ x ∂ρ = ∫ x, psiFn hφ x ∂ρ + (φ 0 + slopeFn hφ 0 * ∫ x, x ∂ρ) := by
    intro ρ _ h1 h2
    have h3 : Integrable (fun x => φ 0 + slopeFn hφ 0 * x) ρ :=
      (integrable_const _).add (h1.const_mul _)
    refine ⟨by rw [e]; exact h2.add h3, ?_⟩
    calc ∫ x, φ x ∂ρ = ∫ x, (psiFn hφ x + (φ 0 + slopeFn hφ 0 * x)) ∂ρ :=
          integral_congr_ae (Eventually.of_forall fun x => congrFun e x)
      _ = _ := by
        rw [integral_add h2 h3, integral_add (integrable_const _) (h1.const_mul _),
          integral_const_mul]
        simp
  obtain ⟨i1, e1⟩ := hl μ inferInstance hμ hψμ
  obtain ⟨-, e2⟩ := hl ν inferInstance hν hψν
  exact ⟨i1, by rw [e1, e2, hmean]; linarith⟩

end SubGaussianConvexOrder
