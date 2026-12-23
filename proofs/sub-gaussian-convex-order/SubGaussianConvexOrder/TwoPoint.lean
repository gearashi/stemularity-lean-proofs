module

public import SubGaussianConvexOrder.Elementary

@[expose] public section

/-!
# Two-point laws with a sub-Gaussian moment generating function

A centred law with mass `p` at `m / p` and mass `1 - p` at `-m / (1 - p)` whose moment generating
function is at most `exp (l² / 2)` has `m ≤ exp (-z² / 2) / 2`, where `z` is the point at which the
standard Gaussian tail equals `p`.
-/

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace SubGaussianConvexOrder

/-- Every value in `[0, √(π/2))` is taken by `Ψ` on `[0, ∞)`. -/
lemma exists_Psi_eq {y : ℝ} (h0 : 0 ≤ y) (h1 : y < √(π / 2)) : ∃ z, 0 ≤ z ∧ Psi z = y := by
  obtain ⟨b, hb⟩ := ((tendsto_Psi.eventually (lt_mem_nhds h1)).and (eventually_ge_atTop 0)).exists
  have hc : ContinuousOn Psi (Icc 0 b) := fun x _ =>
    (hasDerivAt_Psi x).continuousAt.continuousWithinAt
  obtain ⟨z, hz, hz'⟩ := intermediate_value_Icc hb.2 hc
    (show y ∈ Icc (Psi 0) (Psi b) from ⟨by rwa [Psi_zero], hb.1.le⟩)
  exact ⟨z, hz.1, hz'⟩

private lemma two_point_lt_half {p z m : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (hz : 0 ≤ z)
    (hzp : Psi z = √(π / 2) * (1 - 2 * p))
    (h : ∀ l : ℝ, p * exp (l * m / p) + (1 - p) * exp (-(l * m / (1 - p))) ≤ exp (l ^ 2 / 2)) :
    m ≤ exp (-z ^ 2 / 2) / 2 := by
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (by positivity)
  have hq : 0 < 1 - p := by linarith
  have hx : (1 - 2 * p) ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨t, ht⟩ : ∃ t, t = artanh (1 - 2 * p) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; exact artanh_pos ⟨by linarith, by linarith⟩
  have hu : tanh t = 1 - 2 * p := by rw [ht]; exact tanh_artanh hx
  have he : exp (2 * t) = (1 - p) / p := by
    rw [two_mul, exp_add, ht, exp_artanh hx, mul_self_sqrt]
    · field_simp; ring
    · apply div_nonneg <;> linarith
  have hkey := key_inequality ht0 hz (by rw [hzp, hu])
  rw [hu] at hkey
  -- choose the frequency `l = 4 t p (1 - p) / m`
  have h1 := h (4 * t * p * (1 - p) / m)
  have e1 : 4 * t * p * (1 - p) / m * m / p = -(4 * t * p) + 2 * (2 * t) := by field_simp; ring
  have e2 : -(4 * t * p * (1 - p) / m * m / (1 - p)) = -(4 * t * p) := by field_simp
  have e3 : exp (2 * (2 * t)) = ((1 - p) / p) ^ 2 := by
    rw [← he, ← exp_nat_mul]; norm_num
  have e4 : p * exp (4 * t * p * (1 - p) / m * m / p)
      + (1 - p) * exp (-(4 * t * p * (1 - p) / m * m / (1 - p)))
      = exp (2 * t * (1 - 2 * p)) := by
    have : exp (2 * t * (1 - 2 * p)) = exp (-(4 * t * p)) * ((1 - p) / p) := by
      rw [← he, ← exp_add]; congr 1; ring
    rw [e1, e2, exp_add, e3, this]; field_simp; ring
  rw [e4, exp_le_exp] at h1
  have h2 : m ^ 2 * (1 - 2 * p) ≤ 4 * t * p ^ 2 * (1 - p) ^ 2 := by
    have e5 : (4 * t * p * (1 - p) / m) ^ 2 / 2 = 8 * t ^ 2 * p ^ 2 * (1 - p) ^ 2 / m ^ 2 := by
      field_simp; ring
    rw [e5, le_div_iff₀ (by positivity)] at h1
    have : 2 * t * (m ^ 2 * (1 - 2 * p)) ≤ 2 * t * (4 * t * p ^ 2 * (1 - p) ^ 2) := by linarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hu0 : 0 < 1 - 2 * p := by linarith
  have h3 : 16 * p ^ 2 * (1 - p) ^ 2 * t ≤ exp (-z ^ 2) * (1 - 2 * p) := by
    have e6 : (1 - (1 - 2 * p) ^ 2) ^ 2 * (t / (1 - 2 * p))
        = 16 * p ^ 2 * (1 - p) ^ 2 * t / (1 - 2 * p) := by ring
    rwa [e6, div_le_iff₀ hu0] at hkey
  have h4 : (2 * m) ^ 2 ≤ exp (-z ^ 2) := by
    have : (2 * m) ^ 2 * (1 - 2 * p) ≤ exp (-z ^ 2) * (1 - 2 * p) := by nlinarith
    exact le_of_mul_le_mul_right this hu0
  have e7 : exp (-z ^ 2) = exp (-z ^ 2 / 2) ^ 2 := by
    rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [e7] at h4
  have := (abs_le.1 (abs_le_of_sq_le_sq h4 (exp_pos _).le)).2
  linarith

private lemma two_point_half {m : ℝ}
    (h : ∀ l : ℝ, 1 / 2 * exp (l * m / (1 / 2)) + (1 - 1 / 2) * exp (-(l * m / (1 - 1 / 2)))
      ≤ exp (l ^ 2 / 2)) : m ≤ 1 / 2 := by
  have h1 : ∀ l ∈ Ioc (0 : ℝ) 1, 4 * m ^ 2 ≤ 1 + l ^ 2 / 2 := by
    intro l hl
    have h2 := h l
    have e : 1 / 2 * exp (l * m / (1 / 2)) + (1 - 1 / 2) * exp (-(l * m / (1 - 1 / 2)))
        = cosh (2 * l * m) := by
      rw [cosh_eq, show l * m / (1 / 2) = 2 * l * m by ring,
        show l * m / (1 - 1 / 2) = 2 * l * m by ring]; ring
    rw [e] at h2
    have h3 := one_add_sq_le_cosh (2 * l * m)
    have hl2 : l ^ 2 ≤ 1 := by nlinarith [hl.1, hl.2]
    have h4 := abs_exp_sub_one_sub_id_le (x := l ^ 2 / 2) (by rw [abs_le]; constructor <;> nlinarith)
    have h5 := (abs_le.1 h4).2
    have hl0 : 0 < l ^ 2 := pow_pos hl.1 2
    have : l ^ 2 * (4 * m ^ 2) ≤ l ^ 2 * (1 + l ^ 2 / 2) := by nlinarith
    exact le_of_mul_le_mul_left this hl0
  have h2 : 4 * m ^ 2 ≤ 1 := by
    have h3 : Tendsto (fun l : ℝ => 1 + l ^ 2 / 2) (𝓝[>] 0) (𝓝 1) := by
      have : Continuous fun l : ℝ => 1 + l ^ 2 / 2 := by fun_prop
      have h' := this.tendsto 0
      norm_num at h'
      exact h'.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h3 ?_
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with l hl using h1 l hl
  nlinarith

/-- The bound for two-point laws. -/
theorem two_point_bound {p z m : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hzp : Psi z = √(π / 2) * (1 - 2 * p))
    (h : ∀ l : ℝ, p * exp (l * m / p) + (1 - p) * exp (-(l * m / (1 - p))) ≤ exp (l ^ 2 / 2)) :
    m ≤ exp (-z ^ 2 / 2) / 2 := by
  have hpi : 0 < √(π / 2) := sqrt_pos.2 (by positivity)
  rcases lt_trichotomy p (1 / 2) with hp | hp | hp
  · refine two_point_lt_half hp0 hp ?_ hzp h
    have : Psi 0 ≤ Psi z := by rw [Psi_zero, hzp]; exact mul_nonneg hpi.le (by linarith)
    exact Psi_strictMono.le_iff_le.1 this
  · subst hp
    have : z = 0 := Psi_strictMono.injective (by rw [hzp, Psi_zero]; norm_num)
    subst this
    simpa using two_point_half h
  · have h' := two_point_lt_half (p := 1 - p) (z := -z) (m := m) (by linarith) (by linarith) ?_ ?_ ?_
    · simpa using h'
    · have : Psi z ≤ Psi 0 := by
        rw [Psi_zero, hzp]; exact mul_nonpos_of_nonneg_of_nonpos hpi.le (by linarith)
      linarith [Psi_strictMono.le_iff_le.1 this]
    · rw [Psi_neg, hzp]; ring
    · intro l
      have := h (-l)
      rw [neg_sq] at this
      refine le_trans (le_of_eq ?_) this
      rw [show 1 - (1 - p) = p by ring, show -l * m / p = -(l * m / p) by ring,
        show -(-l * m / (1 - p)) = l * m / (1 - p) by ring]; ring

/-- For every `p ∈ (0, 1)` there is `z` with `Ψ z = √(π/2) (1 - 2p)`. -/
lemma exists_quantile {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ z, Psi z = √(π / 2) * (1 - 2 * p) := by
  have hpi : 0 < √(π / 2) := sqrt_pos.2 (by positivity)
  rcases le_total p (1 / 2) with hp | hp
  · obtain ⟨z, -, hz⟩ := exists_Psi_eq (y := √(π / 2) * (1 - 2 * p))
      (mul_nonneg hpi.le (by linarith)) (by nlinarith)
    exact ⟨z, hz⟩
  · obtain ⟨z, -, hz⟩ := exists_Psi_eq (y := √(π / 2) * (2 * p - 1))
      (mul_nonneg hpi.le (by linarith)) (by nlinarith)
    exact ⟨-z, by rw [Psi_neg, hz]; ring⟩

end SubGaussianConvexOrder
