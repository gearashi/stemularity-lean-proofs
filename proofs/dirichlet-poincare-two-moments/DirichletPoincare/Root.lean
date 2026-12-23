module

public import Mathlib

@[expose] public section
open Real Set Finset

namespace DirichletPoincare

/-- Taylor sums of sine and cosine. -/
lemma exp_taylor_split (z : ℝ) (k : ℕ) :
    ∑ m ∈ range (2 * k), ((z : ℂ) * Complex.I) ^ m / (m.factorial : ℂ)
      = ((∑ j ∈ range k, (-1) ^ j * z ^ (2 * j) / ((2 * j).factorial : ℝ) : ℝ) : ℂ)
        + ((∑ j ∈ range k, (-1) ^ j * z ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) : ℝ) : ℂ) * Complex.I := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (n := k), sum_range_succ (n := k)]
    have h2 : ((z : ℂ) * Complex.I) ^ (2 * k) = (-1) ^ k * (z : ℂ) ^ (2 * k) := by
      rw [mul_pow, pow_mul Complex.I, Complex.I_sq]; ring
    rw [pow_succ _ (2 * k), h2]
    push_cast; ring

lemma abs_le_norm_left (p q : ℝ) : |p| ≤ ‖(p : ℂ) + (q : ℂ) * Complex.I‖ := by
  simpa using Complex.abs_re_le_norm ((p : ℂ) + (q : ℂ) * Complex.I)

lemma abs_le_norm_right (p q : ℝ) : |q| ≤ ‖(p : ℂ) + (q : ℂ) * Complex.I‖ := by
  simpa using Complex.abs_im_le_norm ((p : ℂ) + (q : ℂ) * Complex.I)

lemma taylor_bounds {z : ℝ} (hz0 : 0 ≤ z) {k : ℕ} (hk : z / (2 * k + 1) ≤ 1 / 2) :
    |cos z - ∑ j ∈ range k, (-1) ^ j * z ^ (2 * j) / ((2 * j).factorial : ℝ)|
        ≤ z ^ (2 * k) / ((2 * k).factorial : ℝ) * 2 ∧
    |sin z - ∑ j ∈ range k, (-1) ^ j * z ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)|
        ≤ z ^ (2 * k) / ((2 * k).factorial : ℝ) * 2 := by
  have hn : ‖(z : ℂ) * Complex.I‖ = z := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hz0]
  have h := Complex.exp_bound' (x := (z : ℂ) * Complex.I) (n := 2 * k)
    (by rw [hn]; push_cast; simpa using hk)
  rw [hn, exp_taylor_split, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  set C := ∑ j ∈ range k, (-1) ^ j * z ^ (2 * j) / ((2 * j).factorial : ℝ)
  set S := ∑ j ∈ range k, (-1) ^ j * z ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)
  have e : ((cos z : ℝ) : ℂ) + ((sin z : ℝ) : ℂ) * Complex.I - ((C : ℂ) + (S : ℂ) * Complex.I)
      = ((cos z - C : ℝ) : ℂ) + ((sin z - S : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [e] at h
  constructor
  · refine le_trans ?_ h
    exact abs_le_norm_left _ _
  · refine le_trans ?_ h
    exact abs_le_norm_right _ _

/-- The endpoints of the TheoremDB certificate. -/
noncomputable def zLo : ℝ := 44934094579 / 10 ^ 10
noncomputable def zHi : ℝ := 3510476139 / 781250000

lemma sign_lo : 0 < sin zLo - zLo * cos zLo := by
  obtain ⟨hc, hs⟩ := taylor_bounds (z := zLo) (by unfold zLo; positivity) (k := 18) (by unfold zLo; norm_num)
  rw [abs_le] at hc hs
  have h0 : 0 < zLo := by unfold zLo; positivity
  have key : 0 < (∑ j ∈ range 18, (-1) ^ j * zLo ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)
        - zLo ^ (2 * 18) / ((2 * 18).factorial : ℝ) * 2)
      - zLo * (∑ j ∈ range 18, (-1) ^ j * zLo ^ (2 * j) / ((2 * j).factorial : ℝ)
        + zLo ^ (2 * 18) / ((2 * 18).factorial : ℝ) * 2) := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial, zLo]; norm_num
  have hc' := mul_le_mul_of_nonneg_left hc.2 h0.le
  linarith [hs.1, hc', key]

lemma sign_hi : sin zHi - zHi * cos zHi < 0 := by
  obtain ⟨hc, hs⟩ := taylor_bounds (z := zHi) (by unfold zHi; positivity) (k := 18) (by unfold zHi; norm_num)
  rw [abs_le] at hc hs
  have h0 : 0 < zHi := by unfold zHi; positivity
  have key : (∑ j ∈ range 18, (-1) ^ j * zHi ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)
        + zHi ^ (2 * 18) / ((2 * 18).factorial : ℝ) * 2)
      - zHi * (∑ j ∈ range 18, (-1) ^ j * zHi ^ (2 * j) / ((2 * j).factorial : ℝ)
        - zHi ^ (2 * 18) / ((2 * 18).factorial : ℝ) * 2) < 0 := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial, zHi]; norm_num
  have hc' := mul_le_mul_of_nonneg_left hc.1 h0.le
  linarith [hs.2, hc', key]

lemma hasDerivAt_E (y : ℝ) : HasDerivAt (fun y => sin y - y * cos y) (y * sin y) y := by
  refine ((hasDerivAt_sin y).fun_sub ((hasDerivAt_id' y).fun_mul (hasDerivAt_cos y))).congr_deriv ?_
  ring

lemma E_pos {y : ℝ} (h0 : 0 < y) (h1 : y ≤ π) : 0 < sin y - y * cos y := by
  have hm : StrictMonoOn (fun y => sin y - y * cos y) (Icc 0 π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_E x).deriv]
    exact mul_pos hx.1 (sin_pos_of_mem_Ioo hx)
  simpa using hm (left_mem_Icc.2 pi_pos.le) ⟨h0.le, h1⟩ h0

lemma E_anti : StrictAntiOn (fun y => sin y - y * cos y) (Icc π (2 * π)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by fun_prop) fun x hx => ?_
  rw [interior_Icc] at hx
  rw [(hasDerivAt_E x).deriv]
  have h : sin x < 0 := by
    have := sin_pos_of_pos_of_lt_pi (x := x - π) (by linarith [hx.1]) (by linarith [hx.2])
    rw [sin_sub_pi] at this; linarith
  exact mul_neg_of_pos_of_neg (by linarith [hx.1, pi_pos]) h

/-- For positive `y`, `tan y = y` is `sin y = y cos y`. -/
lemma tan_eq_self_iff {y : ℝ} (hy : 0 < y) : tan y = y ↔ sin y = y * cos y := by
  rw [tan_eq_sin_div_cos]
  constructor
  · intro h
    have hc : cos y ≠ 0 := by
      intro hc; rw [hc, div_zero] at h; linarith
    rwa [div_eq_iff hc] at h
  · intro h
    have hc : cos y ≠ 0 := by
      intro hc
      have h1 := sin_sq_add_cos_sq y
      rw [h, hc] at h1; norm_num at h1
    rw [h]; field_simp

/-- The least positive solution of `tan z = z`, with the certified enclosure. -/
theorem exists_least_root :
    ∃ z : ℝ, IsLeast {y : ℝ | 0 < y ∧ tan y = y} z ∧ zLo < z ∧ z < zHi ∧ π < z ∧ z < 3 * π / 2 ∧
      sin z = z * cos z := by
  have hlo : π < zLo := by have := pi_lt_d2; unfold zLo; norm_num at this ⊢; linarith
  have hhi : zHi < 3 * π / 2 := by have := pi_gt_d2; unfold zHi; norm_num at this ⊢; linarith
  have hle : zLo ≤ zHi := by unfold zLo zHi; norm_num
  have hcont : ContinuousOn (fun y => sin y - y * cos y) (Icc zLo zHi) := by fun_prop
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' hle hcont ⟨sign_hi.le, sign_lo.le⟩
  simp only at hz0
  have h1 : zLo ≠ z := by rintro rfl; linarith [sign_lo]
  have h2 : z ≠ zHi := by rintro rfl; linarith [sign_hi]
  have h1' : zLo < z := lt_of_le_of_ne hz.1 h1
  have h2' : z < zHi := lt_of_le_of_ne hz.2 h2
  have hpos : 0 < z := by linarith [pi_pos]
  have hs : sin z = z * cos z := by linarith
  refine ⟨z, ⟨⟨hpos, (tan_eq_self_iff hpos).2 hs⟩, ?_⟩, h1', h2', by linarith, by linarith, hs⟩
  rintro y ⟨hy, hty⟩
  by_contra hlt
  push Not at hlt
  have hEy := (tan_eq_self_iff hy).1 hty
  rcases le_or_gt y π with h | h
  · linarith [E_pos hy h]
  · have hp := pi_pos
    have := E_anti ⟨h.le, by linarith⟩ ⟨by linarith, by linarith⟩ hlt
    simp only at this; linarith

end DirichletPoincare
