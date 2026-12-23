module

public import Mathlib

@[expose] public section

/-!
# The one-variable inequality

For `t > 0` put `R t = 3 log (cosh t) + log (sinh t) - log t`, so that
`exp (-R t) = (1 - tanh t ^ 2) ^ 2 * (t / tanh t)`.
The main result of this file is

`√(π / 2) * tanh t ≤ ∫ s in 0..√(R t), exp (-s ^ 2 / 2)`.

The proof follows Appendix A of Y. Zhang, *Sharp One-Dimensional Sub-Gaussian Comparison in Convex
Order*, arXiv:2604.26819v2, with the limits at `0` and `∞` replaced by one-sided bounds.
-/

open Real Set Filter Topology MeasureTheory

noncomputable section

namespace SubGaussianConvexOrder

/-! ### Elementary facts on hyperbolic functions -/

lemma tanh_pos' {t : ℝ} (ht : 0 < t) : 0 < tanh t := by
  rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.2 ht) (cosh_pos t)

lemma tanh_lt_one' (t : ℝ) : tanh t < 1 := by
  rw [tanh_eq_sinh_div_cosh, div_lt_one (cosh_pos t)]; exact sinh_lt_cosh t

lemma one_sub_tanh_sq (t : ℝ) : 1 - tanh t ^ 2 = 1 / cosh t ^ 2 := by
  have h := cosh_sq t
  have hc := (cosh_pos t).ne'
  rw [tanh_eq_sinh_div_cosh]; field_simp; linarith

lemma hasDerivAt_tanh' (t : ℝ) : HasDerivAt tanh (1 - tanh t ^ 2) t := by
  have hc := (cosh_pos t).ne'
  have h := (hasDerivAt_sinh t).div (hasDerivAt_cosh t) hc
  have e : (sinh / cosh : ℝ → ℝ) = tanh := by
    funext x; simp [tanh_eq_sinh_div_cosh]
  rw [e] at h
  convert h using 1
  rw [tanh_eq_sinh_div_cosh]; field_simp

lemma tanh_lt_self {t : ℝ} (ht : 0 < t) : tanh t < t := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => x - tanh x) (tanh x ^ 2) x := fun x => by
    exact ((hasDerivAt_id x).sub (hasDerivAt_tanh' x)).congr_deriv (by ring)
  have hm : StrictMonoOn (fun x => x - tanh x) (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]; exact pow_pos (tanh_pos' hx) 2
  have := hm (self_mem_Ici) (mem_Ici.2 ht.le) ht
  simp at this; linarith

lemma tanh_ge {t : ℝ} (ht : 0 ≤ t) : t - t ^ 3 / 3 ≤ tanh t := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => tanh x - (x - x ^ 3 / 3)) (x ^ 2 - tanh x ^ 2) x :=
    fun x => by
      exact ((hasDerivAt_tanh' x).sub ((hasDerivAt_id x).sub
        ((hasDerivAt_pow 3 x).div_const 3))).congr_deriv (by push_cast; ring)
  have hm : MonotoneOn (fun x => tanh x - (x - x ^ 3 / 3)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    have h1 := tanh_pos' hx
    have h2 := tanh_lt_self hx
    nlinarith
  have := hm (self_mem_Ici) (mem_Ici.2 ht) ht
  simp at this; linarith

lemma one_add_sq_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 ≤ cosh x := by
  have h1 : cosh x = 1 + 2 * sinh (x / 2) ^ 2 := by
    have := cosh_two_mul (x / 2)
    have h2 := cosh_sq (x / 2)
    rw [show 2 * (x / 2) = x by ring] at this
    linarith
  have h2 : (x / 2) ^ 2 ≤ sinh (x / 2) ^ 2 := by
    rw [sq_le_sq, abs_sinh]
    exact self_le_sinh_iff.2 (abs_nonneg _)
  nlinarith

lemma sinh_ge {t : ℝ} (ht : 0 ≤ t) : t + t ^ 3 / 6 ≤ sinh t := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => sinh x - (x + x ^ 3 / 6)) (cosh x - (1 + x ^ 2 / 2)) x :=
    fun x => by
      exact ((hasDerivAt_sinh x).sub ((hasDerivAt_id x).add
        ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by norm_num; ring)
  have hm : MonotoneOn (fun x => sinh x - (x + x ^ 3 / 6)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) fun x _ => ?_
    rw [(hd x).deriv]
    linarith [one_add_sq_le_cosh x]
  have := hm (self_mem_Ici) (mem_Ici.2 ht) ht
  simp at this; linarith

/-- `z < 1` in the notation of the paper. -/
lemma z_lt_one {t : ℝ} (ht : 0 < t) : t * (1 - tanh t ^ 2) < tanh t := by
  have hs : t < sinh t := self_lt_sinh_iff.2 ht
  have hc := one_le_cosh t
  have hc0 := cosh_pos t
  rw [one_sub_tanh_sq, tanh_eq_sinh_div_cosh, mul_one_div, div_lt_div_iff₀ (by positivity) hc0]
  have h1 : sinh t * 1 ≤ sinh t * cosh t := mul_le_mul_of_nonneg_left hc (ht.trans hs).le
  have h2 : t * cosh t < sinh t * cosh t := mul_lt_mul_of_pos_right hs hc0
  have h3 : sinh t * cosh t ≤ sinh t * cosh t ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (ht.trans hs).le
  linarith

/-- Inequality (47) of the paper, `2 r z ≤ 1 + z`. -/
lemma ineq47 {t : ℝ} (ht : 0 < t) :
    2 * t ^ 2 * (1 - tanh t ^ 2) ≤ tanh t ^ 2 + t * tanh t * (1 - tanh t ^ 2) := by
  have hc0 := cosh_pos t
  have h1 := tanh_ge ht.le
  have h2 := sinh_ge ht.le
  have h3 : t ^ 2 + t ^ 4 / 3 ≤ sinh t ^ 2 := by
    have : (t + t ^ 3 / 6) ^ 2 ≤ sinh t ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    nlinarith [pow_pos ht 6]
  have h4 : t ^ 2 - t ^ 4 / 3 ≤ t * tanh t := by nlinarith
  have h5 : tanh t ^ 2 = sinh t ^ 2 * (1 - tanh t ^ 2) := by
    rw [one_sub_tanh_sq, tanh_eq_sinh_div_cosh]; field_simp
  have h6 : 0 < 1 - tanh t ^ 2 := by rw [one_sub_tanh_sq]; positivity
  calc 2 * t ^ 2 * (1 - tanh t ^ 2) ≤ (sinh t ^ 2 + t * tanh t) * (1 - tanh t ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ h6.le; linarith
    _ = _ := by rw [add_mul, ← h5]

/-! ### The function `R` and its derivatives -/

/-- `R t = 4 log cosh t - log (t / tanh t)`. -/
def R (t : ℝ) : ℝ := 3 * log (cosh t) + log (sinh t) - log t
/-- First derivative of `R`. -/
def R₁ (t : ℝ) : ℝ := 3 * tanh t + 1 / tanh t - 1 / t
/-- Second derivative of `R`. -/
def R₂ (t : ℝ) : ℝ := 4 - 3 * tanh t ^ 2 - 1 / tanh t ^ 2 + 1 / t ^ 2
/-- The function `B` of the paper, formula (32). -/
def B (t : ℝ) : ℝ :=
  6 - 3 * tanh t ^ 2 - 3 / tanh t ^ 2 + 2 * tanh t / t + 2 / (t * tanh t) + 1 / t ^ 2
/-- The derivative of `B`, formula (33). -/
def B₁ (t : ℝ) : ℝ :=
  -6 * tanh t * (1 - tanh t ^ 2) + 6 * (1 - tanh t ^ 2) / tanh t ^ 3 + 2 * (1 - tanh t ^ 2) / t
    - 2 * tanh t / t ^ 2 - 2 * (1 - tanh t ^ 2) / (t * tanh t ^ 2) - 2 / (t ^ 2 * tanh t)
    - 2 / t ^ 3

lemma hasDerivAt_R {t : ℝ} (ht : 0 < t) : HasDerivAt R (R₁ t) t := by
  have hs := sinh_pos_iff.2 ht
  have hc := cosh_pos t
  have h := (((hasDerivAt_cosh t).log hc.ne').const_mul 3).add ((hasDerivAt_sinh t).log hs.ne')
    |>.sub (hasDerivAt_log ht.ne')
  refine HasDerivAt.congr_deriv (f := R) h ?_
  simp only [R₁, tanh_eq_sinh_div_cosh]; field_simp

lemma hasDerivAt_R₁ {t : ℝ} (ht : 0 < t) : HasDerivAt R₁ (R₂ t) t := by
  have hu := tanh_pos' ht
  have h := (((hasDerivAt_tanh' t).const_mul 3).add ((hasDerivAt_tanh' t).inv hu.ne')).sub
    (hasDerivAt_inv ht.ne')
  have e : R₁ = (fun y => 3 * tanh y) + (tanh)⁻¹ - Inv.inv := by
    funext x; simp [R₁]
  rw [e]
  refine h.congr_deriv ?_
  simp only [R₂]; field_simp; ring

lemma hasDerivAt_B {t : ℝ} (ht : 0 < t) : HasDerivAt B (B₁ t) t := by
  have hu := tanh_pos' ht
  have d := hasDerivAt_tanh' t
  have h1 : HasDerivAt (fun x => 3 * tanh x ^ 2) (3 * (2 * tanh t * (1 - tanh t ^ 2))) t := by
    simpa using (d.pow 2).const_mul 3
  have h2 : HasDerivAt (fun x => 3 / tanh x ^ 2)
      ((0 * tanh t ^ 2 - 3 * (2 * tanh t * (1 - tanh t ^ 2))) / (tanh t ^ 2) ^ 2) t :=
    ((hasDerivAt_const t (3 : ℝ)).div (d.pow 2) (pow_pos hu 2).ne').congr_deriv
      (by simp only [Pi.pow_apply]; norm_num)
  have h3 : HasDerivAt (fun x => 2 * tanh x / x)
      ((2 * (1 - tanh t ^ 2) * t - 2 * tanh t * 1) / t ^ 2) t :=
    (d.const_mul 2).div (hasDerivAt_id t) ht.ne'
  have h4 : HasDerivAt (fun x => 2 / (x * tanh x))
      ((0 * (t * tanh t) - 2 * (1 * tanh t + t * (1 - tanh t ^ 2))) / (t * tanh t) ^ 2) t :=
    (hasDerivAt_const t (2 : ℝ)).div ((hasDerivAt_id t).mul d) (mul_pos ht hu).ne'
  have h5 : HasDerivAt (fun x : ℝ => 1 / x ^ 2) ((0 * t ^ 2 - 1 * (2 * t)) / (t ^ 2) ^ 2) t :=
    ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_pow 2 t) (pow_pos ht 2).ne').congr_deriv
      (by norm_num)
  have h := (((((hasDerivAt_const t (6 : ℝ)).sub h1).sub h2).add h3).add h4).add h5
  refine HasDerivAt.congr_deriv (f := B) h ?_
  simp only [B₁]; field_simp; ring

lemma R₁_pos {t : ℝ} (ht : 0 < t) : 0 < R₁ t := by
  have hu := tanh_pos' ht
  have h : 1 / t < 1 / tanh t := one_div_lt_one_div_of_lt hu (tanh_lt_self ht)
  rw [R₁]; linarith

lemma R_pos {t : ℝ} (ht : 0 < t) : 0 < R t := by
  have h1 : 0 ≤ log (cosh t) := log_nonneg (one_le_cosh t)
  have h2 : log t < log (sinh t) := log_lt_log ht (self_lt_sinh_iff.2 ht)
  rw [R]; linarith

lemma R_le {t : ℝ} (ht : 0 < t) : R t ≤ 4 * log (cosh t) := by
  have hc := cosh_pos t
  have h : sinh t ≤ t * cosh t := by
    have := tanh_lt_self ht
    rw [tanh_eq_sinh_div_cosh, div_lt_iff₀ hc] at this
    exact this.le
  have h2 := log_le_log (sinh_pos_iff.2 ht) h
  rw [log_mul ht.ne' hc.ne'] at h2
  rw [R]; linarith

lemma R_ge {t : ℝ} (ht : 0 < t) : 3 * log (cosh t) ≤ R t := by
  have h2 : log t < log (sinh t) := log_lt_log ht (self_lt_sinh_iff.2 ht)
  rw [R]; linarith

/-- `exp (-R) = (1 - u²)² t / u`. -/
lemma exp_neg_R {t : ℝ} (ht : 0 < t) :
    exp (-R t) = (1 - tanh t ^ 2) ^ 2 * (t / tanh t) := by
  have hs := sinh_pos_iff.2 ht
  have hc := cosh_pos t
  have e : -R t = log (t / (cosh t ^ 3 * sinh t)) := by
    rw [R, log_div ht.ne' (by positivity), log_mul (by positivity) hs.ne', log_pow]
    push_cast; ring
  rw [e, exp_log (by positivity), one_sub_tanh_sq, tanh_eq_sinh_div_cosh]
  field_simp

/-! ### Signs of `B` and of the polynomial `P` -/

lemma B_pos {t : ℝ} (ht : 0 < t) : 0 < B t := by
  have hu := tanh_pos' ht
  have hlt := tanh_lt_self ht
  have hz := z_lt_one ht
  have hz0 : 0 < 1 - tanh t ^ 2 := by rw [one_sub_tanh_sq]; positivity
  set u := tanh t with hu'
  have e : B t = (1 + 4 * (t / u) - 2 * (t * (1 - u ^ 2) / u) - 3 * (t * (1 - u ^ 2) / u) ^ 2)
      / t ^ 2 := by
    rw [B, ← hu']; field_simp; ring
  rw [e]
  apply div_pos _ (by positivity)
  have h1 : 1 < t / u := (one_lt_div hu).2 hlt
  have h2 : t * (1 - u ^ 2) / u < 1 := (div_lt_one hu).2 hz
  have h3 : 0 < t * (1 - u ^ 2) / u := by positivity
  nlinarith

lemma key_sign {t : ℝ} (ht : 0 < t) : 0 ≤ 2 * R₂ t * B t - R₁ t * B₁ t - B t ^ 2 := by
  have hu := tanh_pos' ht
  have hlt := tanh_lt_self ht
  have hz := z_lt_one ht
  have h47 := ineq47 ht
  have hz0 : 0 < 1 - tanh t ^ 2 := by rw [one_sub_tanh_sq]; positivity
  simp only [R₁, R₂, B, B₁]
  set u := tanh t with hu'
  -- `r = t / u`, `z = t (1 - u²) / u`
  obtain ⟨r, hr⟩ : ∃ r, r = t / u := ⟨_, rfl⟩
  obtain ⟨z, hzd⟩ : ∃ z, z = t * (1 - u ^ 2) / u := ⟨_, rfl⟩
  have hr1 : 1 < r := by rw [hr]; exact (one_lt_div hu).2 hlt
  have hz1 : z < 1 := by rw [hzd]; exact (div_lt_one hu).2 hz
  have hzp : 0 < z := by rw [hzd]; positivity
  have hrz : 2 * (r * z) ≤ 1 + z := by
    rw [hr, hzd]
    have : 1 + t * (1 - u ^ 2) / u - 2 * (t / u * (t * (1 - u ^ 2) / u))
        = (u ^ 2 + t * u * (1 - u ^ 2) - 2 * t ^ 2 * (1 - u ^ 2)) / u ^ 2 := by
      field_simp
    have h' : 0 ≤ (u ^ 2 + t * u * (1 - u ^ 2) - 2 * t ^ 2 * (1 - u ^ 2)) / u ^ 2 :=
      div_nonneg (by linarith) (by positivity)
    linarith
  have hP : r * z * (12 * z - 4) - 3 * z ^ 3 - 3 * z ^ 2 - z - 1 ≤ 0 := by
    rcases le_or_gt z (1 / 3) with h | h
    · have : r * z * (12 * z - 4) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      nlinarith [pow_pos hzp 3, pow_pos hzp 2]
    · have h1 : r * z * (12 * z - 4) ≤ (1 + z) / 2 * (12 * z - 4) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h2 : 0 ≤ 3 * ((z - 1) ^ 2 * (z + 1)) := by positivity
      nlinarith
  have e : 2 * (4 - 3 * u ^ 2 - 1 / u ^ 2 + 1 / t ^ 2)
        * (6 - 3 * u ^ 2 - 3 / u ^ 2 + 2 * u / t + 2 / (t * u) + 1 / t ^ 2)
      - (3 * u + 1 / u - 1 / t)
        * (-6 * u * (1 - u ^ 2) + 6 * (1 - u ^ 2) / u ^ 3 + 2 * (1 - u ^ 2) / t
          - 2 * u / t ^ 2 - 2 * (1 - u ^ 2) / (t * u ^ 2) - 2 / (t ^ 2 * u) - 2 / t ^ 3)
      - (6 - 3 * u ^ 2 - 3 / u ^ 2 + 2 * u / t + 2 / (t * u) + 1 / t ^ 2) ^ 2
      = (t * (3 * u ^ 2 + 1) - u) / (t ^ 4 * u)
        * -(r * z * (12 * z - 4) - 3 * z ^ 3 - 3 * z ^ 2 - z - 1) := by
    rw [hr, hzd]; field_simp; ring
  rw [e]
  refine mul_nonneg (div_nonneg ?_ (by positivity)) (by linarith)
  nlinarith [mul_pos ht (pow_pos hu 2)]

/-! ### Monotonicity -/

/-- `D = R'² / B - R`, formula (39). -/
def D (t : ℝ) : ℝ := R₁ t ^ 2 / B t - R t

lemma hasDerivAt_D {t : ℝ} (ht : 0 < t) :
    HasDerivAt D (R₁ t * (2 * R₂ t * B t - R₁ t * B₁ t - B t ^ 2) / B t ^ 2) t := by
  have hB := B_pos ht
  have h := (((hasDerivAt_R₁ ht).pow 2).div (hasDerivAt_B ht) hB.ne').sub (hasDerivAt_R ht)
  refine HasDerivAt.congr_deriv (f := D) h ?_
  simp only [Pi.pow_apply]; field_simp; push_cast; ring

lemma D_mono : MonotoneOn D (Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx => (hasDerivAt_D hx).continuousAt.continuousWithinAt)
    (fun x hx => ?_) fun x hx => ?_
  · rw [interior_Ioi] at hx; exact (hasDerivAt_D hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hx
    rw [(hasDerivAt_D hx).deriv]
    exact div_nonneg (mul_nonneg (R₁_pos hx).le (key_sign hx)) (by positivity)

lemma tendsto_log_cosh_zero : Tendsto (fun s => 4 * log (cosh s)) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousAt (fun s => 4 * log (cosh s)) 0 :=
    (continuous_cosh.continuousAt.log (cosh_pos 0).ne').const_mul 4
  have h2 := h.tendsto
  simp only [cosh_zero, log_one, mul_zero] at h2
  exact h2.mono_left nhdsWithin_le_nhds

lemma D_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ D t := by
  have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), -(4 * log (cosh s)) ≤ D t := by
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    have h2 := D_mono (mem_Ioi.2 hs.1) (mem_Ioi.2 ht) hs.2.le
    have h3 : 0 ≤ R₁ s ^ 2 / B s := div_nonneg (by positivity) (B_pos hs.1).le
    have h4 := R_le hs.1
    have h5 : D s = R₁ s ^ 2 / B s - R s := rfl
    linarith
  have h2 := tendsto_log_cosh_zero.neg
  rw [neg_zero] at h2
  exact le_of_tendsto h2 h1

/-- `V = t R'² / (u R)`, formula (27). -/
def V (t : ℝ) : ℝ := t * R₁ t ^ 2 / (tanh t * R t)

lemma hasDerivAt_V {t : ℝ} (ht : 0 < t) :
    HasDerivAt V (t * R₁ t / (tanh t * R t ^ 2) * (B t * R t - R₁ t ^ 2)) t := by
  have hu := tanh_pos' ht
  have hR := R_pos ht
  have h := ((hasDerivAt_id t).mul ((hasDerivAt_R₁ ht).pow 2)).div
    ((hasDerivAt_tanh' t).mul (hasDerivAt_R ht)) (mul_pos hu hR).ne'
  have hB : B t = 2 * R₂ t + R₁ t * (1 / t - (1 - tanh t ^ 2) / tanh t) := by
    simp only [B, R₂, R₁]; field_simp; ring
  refine HasDerivAt.congr_deriv (f := V) h ?_
  simp only [Pi.pow_apply, Pi.mul_apply, id]
  rw [hB]
  generalize R₁ t = a at *
  generalize R₂ t = b at *
  generalize R t = c at *
  field_simp; push_cast; ring

lemma V_anti : AntitoneOn V (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun x hx => (hasDerivAt_V hx).continuousAt.continuousWithinAt)
    (fun x hx => ?_) fun x hx => ?_
  · rw [interior_Ioi] at hx; exact (hasDerivAt_V hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hx
    have hx : 0 < x := hx
    rw [(hasDerivAt_V hx).deriv]
    have hB := B_pos hx
    have hD : R x ≤ R₁ x ^ 2 / B x := by have := D_nonneg hx; rw [D] at this; linarith
    rw [le_div_iff₀ hB] at hD
    have h1 := R₁_pos hx
    have h2 := R_pos hx
    have h3 := tanh_pos' hx
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)

/-! ### The comparison with the Gaussian integral -/

/-- `Ψ x = ∫₀ˣ exp (-s²/2) ds`. -/
def Psi (x : ℝ) : ℝ := ∫ s in (0 : ℝ)..x, exp (-s ^ 2 / 2)

lemma continuous_gauss : Continuous fun s : ℝ => exp (-s ^ 2 / 2) := by fun_prop

lemma hasDerivAt_Psi (x : ℝ) : HasDerivAt Psi (exp (-x ^ 2 / 2)) x :=
  intervalIntegral.integral_hasDerivAt_right (continuous_gauss.intervalIntegrable _ _)
    (continuous_gauss.stronglyMeasurableAtFilter _ _) continuous_gauss.continuousAt

lemma Psi_strictMono : StrictMono Psi :=
  strictMono_of_deriv_pos fun x => by rw [(hasDerivAt_Psi x).deriv]; positivity

lemma Psi_zero : Psi 0 = 0 := by simp [Psi]

lemma Psi_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Psi x := by
  rw [← Psi_zero]; exact Psi_strictMono.monotone hx

lemma integrable_gauss : Integrable fun s : ℝ => exp (-s ^ 2 / 2) := by
  have e : ∀ s : ℝ, exp (-s ^ 2 / 2) = exp (-(1 / 2) * s ^ 2) := fun s => by congr 1; ring
  simp only [e]; exact integrable_exp_neg_mul_sq (by norm_num)

lemma integral_gauss_Ioi : ∫ s in Ioi (0 : ℝ), exp (-s ^ 2 / 2) = √(π / 2) := by
  have e : ∀ s : ℝ, exp (-s ^ 2 / 2) = exp (-(1 / 2) * s ^ 2) := fun s => by congr 1; ring
  simp only [e]
  rw [integral_gaussian_Ioi]
  rw [show π / (1 / 2) = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  ring

lemma tendsto_Psi : Tendsto Psi atTop (𝓝 √(π / 2)) := by
  have h := intervalIntegral_tendsto_integral_Ioi 0 integrable_gauss.integrableOn tendsto_id
  rw [integral_gauss_Ioi] at h
  exact h

lemma Psi_neg (x : ℝ) : Psi (-x) = -Psi x := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := x) fun s : ℝ => exp (-s ^ 2 / 2)
  simp only [neg_sq, neg_zero] at h
  rw [Psi, Psi, h, intervalIntegral.integral_symm]

/-- `H t = Ψ (√R t) - √(π/2) tanh t`, formula (23) up to a constant factor. -/
def H (t : ℝ) : ℝ := Psi √(R t) - √(π / 2) * tanh t

lemma hasDerivAt_H {t : ℝ} (ht : 0 < t) :
    HasDerivAt H ((1 - tanh t ^ 2) / 2 * (√(V t) - √(2 * π))) t := by
  have hu := tanh_pos' ht
  have hR := R_pos ht
  have h1 := R₁_pos ht
  have hz0 : 0 < 1 - tanh t ^ 2 := by rw [one_sub_tanh_sq]; positivity
  have h := ((hasDerivAt_Psi _).comp t ((hasDerivAt_R ht).sqrt hR.ne')).sub
    ((hasDerivAt_tanh' t).const_mul √(π / 2))
  refine HasDerivAt.congr_deriv (f := H) h ?_
  have e1 : exp (-√(R t) ^ 2 / 2) = (1 - tanh t ^ 2) * √(t / tanh t) := by
    rw [sq_sqrt hR.le]
    have : exp (-R t / 2) = √(exp (-R t)) := by
      rw [← exp_half]
    rw [this, exp_neg_R ht, sqrt_mul (by positivity), sqrt_sq hz0.le]
  have e2 : √(V t) = √(t / tanh t) * R₁ t / √(R t) := by
    rw [V, show t * R₁ t ^ 2 / (tanh t * R t) = (t / tanh t) * R₁ t ^ 2 / R t by field_simp,
      sqrt_div (by positivity), sqrt_mul (by positivity), sqrt_sq h1.le]
  have e3 : √(2 * π) = 2 * √(π / 2) := by
    rw [show 2 * π = 2 ^ 2 * (π / 2) by ring, sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
  rw [e1, e2, e3]
  have : √(R t) ≠ 0 := (sqrt_pos.2 hR).ne'
  field_simp

theorem H_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ H t := by
  have hz0 : ∀ x : ℝ, 0 < 1 - tanh x ^ 2 := fun x => by
    rw [one_sub_tanh_sq]; have := cosh_pos x; positivity
  rcases le_total (2 * π) (V t) with hV | hV
  · -- increasing on `(0, t]`
    have hm : MonotoneOn H (Ioc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 t)
        (fun x hx => (hasDerivAt_H hx.1).continuousAt.continuousWithinAt)
        (fun x hx => ?_) fun x hx => ?_
      · rw [interior_Ioc] at hx; exact (hasDerivAt_H hx.1).differentiableAt.differentiableWithinAt
      · rw [interior_Ioc] at hx
        rw [(hasDerivAt_H hx.1).deriv]
        have h1 : V t ≤ V x := V_anti (mem_Ioi.2 hx.1) (mem_Ioi.2 ht) hx.2.le
        have h2 : √(2 * π) ≤ √(V x) := sqrt_le_sqrt (hV.trans h1)
        exact mul_nonneg (by linarith [hz0 x]) (by linarith)
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), -(√(π / 2) * tanh s) ≤ H t := by
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      have h2 := hm ⟨hs.1, hs.2.le⟩ ⟨ht, le_rfl⟩ hs.2.le
      have h3 := Psi_nonneg (sqrt_nonneg (R s))
      rw [H] at h2; linarith
    have h2 : Tendsto (fun s => -(√(π / 2) * tanh s)) (𝓝[>] 0) (𝓝 0) := by
      have h : ContinuousAt (fun s => -(√(π / 2) * tanh s)) 0 :=
        ((hasDerivAt_tanh' 0).continuousAt.const_mul _).neg
      have h' := h.tendsto
      simp only [tanh_zero, mul_zero, neg_zero] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto h2 h1
  · -- decreasing on `[t, ∞)`
    have hm : AntitoneOn H (Ici t) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici t)
        (fun x hx => (hasDerivAt_H (ht.trans_le hx)).continuousAt.continuousWithinAt)
        (fun x hx => ?_) fun x hx => ?_
      · rw [interior_Ici] at hx
        exact (hasDerivAt_H (ht.trans hx)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at hx
        have hx0 : 0 < x := ht.trans hx
        rw [(hasDerivAt_H hx0).deriv]
        have h1 : V x ≤ V t := V_anti (mem_Ioi.2 ht) (mem_Ioi.2 hx0) (le_of_lt hx)
        have h2 : √(V x) ≤ √(2 * π) := sqrt_le_sqrt (h1.trans hV)
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hz0 x]) (by linarith)
    have h1 : ∀ᶠ s in atTop, Psi √(R s) - √(π / 2) ≤ H t := by
      filter_upwards [eventually_ge_atTop t] with s hs
      have h2 := hm (self_mem_Ici) (mem_Ici.2 hs) hs
      have h3 : √(π / 2) * tanh s ≤ √(π / 2) * 1 :=
        mul_le_mul_of_nonneg_left (tanh_lt_one' s).le (sqrt_nonneg _)
      rw [H] at h2; linarith
    have hR : Tendsto R atTop atTop := by
      have hc : Tendsto cosh atTop atTop := by
        refine tendsto_atTop_mono (fun s => ?_) (tendsto_exp_atTop.atTop_div_const two_pos)
        rw [cosh_eq]; linarith [exp_pos (-s)]
      have h3 : Tendsto (fun s => 3 * log (cosh s)) atTop atTop :=
        (tendsto_log_atTop.comp hc).const_mul_atTop (by norm_num)
      refine tendsto_atTop_mono' _ ?_ h3
      filter_upwards [eventually_gt_atTop 0] with s hs using R_ge hs
    have h2 : Tendsto (fun s => Psi √(R s) - √(π / 2)) atTop (𝓝 0) := by
      have := (tendsto_Psi.comp (tendsto_sqrt_atTop.comp hR)).sub_const √(π / 2)
      simpa using this
    exact le_of_tendsto h2 h1

/-- **The one-variable inequality.** If `Ψ x = √(π/2) tanh t` with `t > 0` and `x ≥ 0`, then
`(1 - tanh² t)² · t / tanh t ≤ exp (-x²)`. -/
theorem key_inequality {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) (h : Psi x = √(π / 2) * tanh t) :
    (1 - tanh t ^ 2) ^ 2 * (t / tanh t) ≤ exp (-x ^ 2) := by
  have h1 := H_nonneg ht
  rw [H, ← h, sub_nonneg] at h1
  have h2 : x ≤ √(R t) := Psi_strictMono.le_iff_le.1 h1
  rw [← exp_neg_R ht, exp_le_exp]
  have := (le_sqrt hx (R_pos ht).le).1 h2
  linarith

end SubGaussianConvexOrder
