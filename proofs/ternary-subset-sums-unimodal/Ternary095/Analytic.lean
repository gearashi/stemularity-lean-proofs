module

public import Ternary095.Defs

@[expose] public section

/-!
# The central differences for `n ≥ 150`

`π (A n j - A n (j+1)) = ∫_0^π F_n(θ) (cos jθ - cos (j+1)θ) dθ`, with
`F_n(θ) = ∏_{k=1}^n (1 + 2 cos kθ)`. The part near `0` is large and positive, the part up to
`2/n` is nonnegative, and beyond `2/n` one has `F_n(θ)² ≤ 6^n`.
-/

namespace Ternary095

open Real Finset MeasureTheory intervalIntegral

/-- `F n θ = ∏_{k=1}^n (1 + 2 cos kθ)`. -/
noncomputable def F (n : ℕ) (θ : ℝ) : ℝ := ∏ k ∈ range n, (1 + 2 * cos (((k : ℝ) + 1) * θ))

lemma F_succ (n : ℕ) (θ : ℝ) : F (n + 1) θ = F n θ * (1 + 2 * cos (((n : ℝ) + 1) * θ)) := by
  simp [F, prod_range_succ]

lemma continuous_F (n : ℕ) : Continuous (F n) := by
  unfold F; fun_prop

lemma integral_cos_int (j : ℤ) :
    ∫ θ in (0 : ℝ)..π, cos ((j : ℝ) * θ) = if j = 0 then π else 0 := by
  split_ifs with h
  · subst h; simp
  · have hj : (j : ℝ) ≠ 0 := by exact_mod_cast h
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hj, integral_cos]
    simp [Real.sin_int_mul_pi]

/-- Fourier inversion for the centred coefficients. -/
lemma integral_F_cos (n : ℕ) (j : ℤ) :
    ∫ θ in (0 : ℝ)..π, F n θ * cos ((j : ℝ) * θ) = π * A n j := by
  induction n generalizing j with
  | zero =>
    have : ∀ θ : ℝ, F 0 θ * cos ((j : ℝ) * θ) = cos ((j : ℝ) * θ) := by intro θ; simp [F]
    simp_rw [this]
    rw [integral_cos_int, A_zero]
    split_ifs <;> simp
  | succ n ih =>
    have key : ∀ θ : ℝ, F (n + 1) θ * cos ((j : ℝ) * θ)
        = F n θ * cos (((j - (n + 1) : ℤ) : ℝ) * θ) + F n θ * cos ((j : ℝ) * θ)
          + F n θ * cos (((j + (n + 1) : ℤ) : ℝ) * θ) := by
      intro θ
      rw [F_succ]
      have e1 : ((j - (n + 1) : ℤ) : ℝ) * θ = (j : ℝ) * θ - ((n : ℝ) + 1) * θ := by
        push_cast; ring
      have e2 : ((j + (n + 1) : ℤ) : ℝ) * θ = (j : ℝ) * θ + ((n : ℝ) + 1) * θ := by
        push_cast; ring
      rw [e1, e2, cos_sub, cos_add]
      ring
    simp_rw [key]
    have hc : ∀ a : ℝ, IntervalIntegrable (fun θ => F n θ * cos (a * θ)) volume 0 π := by
      intro a
      apply Continuous.intervalIntegrable
      have := continuous_F n
      fun_prop
    rw [intervalIntegral.integral_add ((hc _).add (hc _)) (hc _),
      intervalIntegral.integral_add (hc _) (hc _), ih, ih, ih, A_succ]
    push_cast
    ring

/-! ### Bounds near `0` -/

lemma factor_nonneg {u : ℝ} (h0 : 0 ≤ u) (h2 : u ≤ 2) : 0 ≤ 1 + 2 * cos u := by
  have hpi := pi_gt_three
  have h : cos (π - π / 3) ≤ cos u :=
    cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)
  rw [cos_pi_sub, cos_pi_div_three] at h
  linarith

lemma F_nonneg {n : ℕ} {θ : ℝ} (h0 : 0 ≤ θ) (h2 : (n : ℝ) * θ ≤ 2) : 0 ≤ F n θ := by
  unfold F
  refine prod_nonneg fun k hk => factor_nonneg (by positivity) ?_
  have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.mp hk
  nlinarith

lemma F_lower (n : ℕ) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : (n : ℝ) * θ ≤ 1) :
    3 ^ n * (1 - θ ^ 2 * ((n : ℝ) * (n + 1) * (2 * n + 1) / 18)) ≤ F n θ := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    push_cast at h1 ⊢
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnθ : (n : ℝ) * θ ≤ 1 := by nlinarith
    have ih' := ih hnθ
    have hF := F_nonneg (n := n) h0 (by linarith)
    rw [F_succ]
    set u := ((n : ℝ) + 1) * θ with hu
    have hu0 : 0 ≤ u := by positivity
    have hcos := one_sub_sq_div_two_le_cos (x := u)
    have hf : 3 * (1 - u ^ 2 / 3) ≤ 1 + 2 * cos u := by linarith
    have hb : 0 ≤ 1 - u ^ 2 / 3 := by nlinarith
    set a := θ ^ 2 * ((n : ℝ) * (n + 1) * (2 * n + 1) / 18) with ha
    have ha0 : 0 ≤ a := by positivity
    have h3 : (0 : ℝ) ≤ 3 ^ n := by positivity
    have e : θ ^ 2 * (((n : ℝ) + 1) * (n + 1 + 1) * (2 * (n + 1) + 1) / 18) = a + u ^ 2 / 3 := by
      rw [ha, hu]; ring
    rw [e]
    calc (3 : ℝ) ^ (n + 1) * (1 - (a + u ^ 2 / 3))
        ≤ 3 ^ (n + 1) * ((1 - a) * (1 - u ^ 2 / 3)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [mul_nonneg ha0 (by positivity : 0 ≤ u ^ 2 / 3)]
      _ = (3 ^ n * (1 - a)) * (3 * (1 - u ^ 2 / 3)) := by ring
      _ ≤ F n θ * (3 * (1 - u ^ 2 / 3)) :=
          mul_le_mul_of_nonneg_right ih' (by linarith)
      _ ≤ F n θ * (1 + 2 * cos u) := mul_le_mul_of_nonneg_left hf hF

lemma sin_lower {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : 15 / 16 * x ≤ sin x := by
  rcases h0.eq_or_lt with rfl | h
  · simp
  · have := sin_gt_sub_cube h
    nlinarith [mul_nonneg h0 (mul_nonneg h0 h0), mul_nonneg h0 (sub_nonneg.mpr h1),
      mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]

lemma sin_lower' {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 3 / 4 * x ≤ sin x := by
  rcases h0.eq_or_lt with rfl | h
  · simp
  · have := sin_gt_sub_cube h
    nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1),
      mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]

/-! ### Bound away from `0` -/

/-- Dirichlet kernel. -/
lemma dirichlet (n : ℕ) (φ : ℝ) :
    sin φ * ∑ k ∈ range n, 2 * cos (((k : ℝ) + 1) * (2 * φ)) = sin ((2 * n + 1) * φ) - sin φ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have e1 : (2 * ((n + 1 : ℕ) : ℝ) + 1) * φ = ((n : ℝ) + 1) * (2 * φ) + φ := by push_cast; ring
    have e2 : (2 * (n : ℝ) + 1) * φ = ((n : ℝ) + 1) * (2 * φ) - φ := by ring
    rw [e1, e2, sin_add, sin_sub]
    ring

lemma dirichlet_le (n : ℕ) {φ s : ℝ} (hs : 0 < s) (h : s ≤ sin φ) :
    ∑ k ∈ range n, 2 * cos (((k : ℝ) + 1) * (2 * φ)) ≤ 1 / s := by
  have h1 := dirichlet n φ
  have h2 := sin_le_one ((2 * n + 1) * φ)
  set S := ∑ k ∈ range n, 2 * cos (((k : ℝ) + 1) * (2 * φ))
  rw [le_div_iff₀ hs]
  by_cases hS : S ≤ 0
  · nlinarith
  · push Not at hS
    nlinarith

lemma sum_sq (n : ℕ) (θ : ℝ) :
    ∑ k ∈ range n, (1 + 2 * cos (((k : ℝ) + 1) * θ)) ^ 2
      = 3 * n + 2 * ∑ k ∈ range n, 2 * cos (((k : ℝ) + 1) * (2 * (θ / 2)))
        + ∑ k ∈ range n, 2 * cos (((k : ℝ) + 1) * (2 * θ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ, ih]
    have e1 : ((n : ℝ) + 1) * (2 * (θ / 2)) = ((n : ℝ) + 1) * θ := by ring
    have e2 : ((n : ℝ) + 1) * (2 * θ) = 2 * (((n : ℝ) + 1) * θ) := by ring
    rw [e1, e2, cos_two_mul]
    push_cast
    ring

lemma sum_sq_le {n : ℕ} (hn : 5 ≤ n) {θ : ℝ} (h1 : 2 / (n : ℝ) ≤ θ) (h2 : θ ≤ π) :
    ∑ k ∈ range n, (1 + 2 * cos (((k : ℝ) + 1) * θ)) ^ 2 ≤ 6 * (n : ℝ) := by
  have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hθ0 : 0 < θ := lt_of_lt_of_le (by positivity) h1
  rw [sum_sq]
  rcases le_total θ 1 with h | h
  · have hs1 : 15 / (16 * (n : ℝ)) ≤ sin (θ / 2) := by
      refine le_trans ?_ (sin_lower (by linarith) (by linarith))
      calc 15 / (16 * (n : ℝ)) = 15 / 16 * ((2 / n) / 2) := by field_simp
        _ ≤ 15 / 16 * (θ / 2) := by linarith
    have hs2 : 3 / (2 * (n : ℝ)) ≤ sin θ := by
      refine le_trans ?_ (sin_lower' hθ0.le h)
      calc 3 / (2 * (n : ℝ)) = 3 / 4 * (2 / n) := by field_simp; norm_num
        _ ≤ 3 / 4 * θ := by linarith
    have d1 := dirichlet_le n (by positivity) hs1
    have d2 := dirichlet_le n (by positivity) hs2
    have e1 : 1 / (15 / (16 * (n : ℝ))) = 16 / 15 * n := by field_simp
    have e2 : 1 / (3 / (2 * (n : ℝ))) = 2 / 3 * n := by field_simp
    rw [e1] at d1
    rw [e2] at d2
    linarith
  · have hs1 : 15 / 32 ≤ sin (θ / 2) := by
      have a := sin_lower (x := 1 / 2) (by norm_num) le_rfl
      have b : sin (1 / 2) ≤ sin (θ / 2) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith) (by linarith)
      linarith
    have d1 := dirichlet_le n (by norm_num) hs1
    have d2 : ∑ k ∈ range n, 2 * cos (((k : ℝ) + 1) * (2 * θ)) ≤ 2 * n := by
      calc ∑ k ∈ range n, 2 * cos (((k : ℝ) + 1) * (2 * θ)) ≤ ∑ _k ∈ range n, (2 : ℝ) :=
            sum_le_sum fun k _ => by linarith [cos_le_one (((k : ℝ) + 1) * (2 * θ))]
        _ = 2 * n := by simp [mul_comm]
    norm_num at d1
    linarith

/-- Away from `0`, `F_n(θ)² ≤ 6^n` (arithmetic-geometric mean inequality). -/
lemma F_sq_le {n : ℕ} (hn : 5 ≤ n) {θ : ℝ} (h1 : 2 / (n : ℝ) ≤ θ) (h2 : θ ≤ π) :
    F n θ ^ 2 ≤ 6 ^ n := by
  have hs := sum_sq_le hn h1 h2
  have h : ∏ k ∈ range n, ((1 + 2 * cos (((k : ℝ) + 1) * θ)) ^ 2 / 6) ≤ 1 := by
    calc ∏ k ∈ range n, ((1 + 2 * cos (((k : ℝ) + 1) * θ)) ^ 2 / 6)
        ≤ ∏ k ∈ range n, exp ((1 + 2 * cos (((k : ℝ) + 1) * θ)) ^ 2 / 6 - 1) := by
          gcongr with k _
          have := add_one_le_exp ((1 + 2 * cos (((k : ℝ) + 1) * θ)) ^ 2 / 6 - 1)
          linarith
      _ = exp (∑ k ∈ range n, ((1 + 2 * cos (((k : ℝ) + 1) * θ)) ^ 2 / 6 - 1)) := by
          rw [exp_sum]
      _ ≤ exp 0 := by
          apply exp_le_exp.mpr
          rw [sum_sub_distrib, ← sum_div]
          simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
          linarith
      _ = 1 := exp_zero
  rw [prod_div_distrib, prod_const, card_range, div_le_one (by positivity), prod_pow] at h
  exact h

lemma pow_bound {n : ℕ} (hn : 150 ≤ n) : (n : ℝ) ^ 12 * 6 ^ n ≤ 9 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (150 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : ((n : ℝ) + 1) ≤ 151 / 150 * n := by linarith
    have h2 : ((n : ℝ) + 1) ^ 12 ≤ (151 / 150 * n) ^ 12 := by gcongr
    have h3 : (151 / 150 * (n : ℝ)) ^ 12 ≤ 3 / 2 * (n : ℝ) ^ 12 := by
      rw [mul_pow]; gcongr; norm_num
    push_cast
    calc ((n : ℝ) + 1) ^ 12 * 6 ^ (n + 1) ≤ (3 / 2 * (n : ℝ) ^ 12) * 6 ^ (n + 1) := by
          gcongr; exact h2.trans h3
      _ = 9 * ((n : ℝ) ^ 12 * 6 ^ n) := by ring
      _ ≤ 9 * 9 ^ n := by linarith
      _ = 9 ^ (n + 1) := by ring

lemma abs_F_le {n : ℕ} (hn : 150 ≤ n) {θ : ℝ} (h1 : 2 / (n : ℝ) ≤ θ) (h2 : θ ≤ π) :
    |F n θ| ≤ 3 ^ n / (n : ℝ) ^ 6 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have a := F_sq_le (by omega : 5 ≤ n) h1 h2
  have b := pow_bound hn
  apply abs_le_of_sq_le_sq _ (by positivity)
  rw [div_pow, le_div_iff₀ (by positivity)]
  calc F n θ ^ 2 * ((n : ℝ) ^ 6) ^ 2 ≤ 6 ^ n * ((n : ℝ) ^ 6) ^ 2 := by gcongr
    _ = (n : ℝ) ^ 12 * 6 ^ n := by ring
    _ ≤ 9 ^ n := b
    _ = (3 ^ n) ^ 2 := by rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num

/-! ### The central differences -/

lemma cos_sub_cos_eq (j θ : ℝ) :
    cos (j * θ) - cos ((j + 1) * θ) = 2 * sin ((2 * j + 1) * (θ / 2)) * sin (θ / 2) := by
  have e1 : j * θ = (2 * j + 1) * (θ / 2) - θ / 2 := by ring
  have e2 : (j + 1) * θ = (2 * j + 1) * (θ / 2) + θ / 2 := by ring
  rw [e1, e2, cos_sub, cos_add]
  ring

theorem central_diff {n : ℕ} (hn : 150 ≤ n) {j : ℕ} (hj : j < n) : A n (j + 1) ≤ A n j := by
  have hn' : (150 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hpi := pi_gt_three
  have hpi4 := pi_le_four
  set G : ℝ → ℝ := fun θ => F n θ * (2 * sin ((2 * (j : ℝ) + 1) * (θ / 2)) * sin (θ / 2)) with hG
  have hGc : Continuous G := by
    have := continuous_F n
    simp only [hG]; fun_prop
  have hGi : ∀ a b : ℝ, IntervalIntegrable G volume a b := fun a b => hGc.intervalIntegrable a b
  -- the integral formula
  have hI : ∫ θ in (0 : ℝ)..π, G θ = π * ((A n j : ℝ) - A n (j + 1)) := by
    have h1 := integral_F_cos n (j : ℤ)
    have h2 := integral_F_cos n ((j : ℤ) + 1)
    rw [mul_sub, ← h1, ← h2, ← intervalIntegral.integral_sub]
    · congr 1
      ext θ
      simp only [hG]
      rw [← cos_sub_cos_eq]
      push_cast
      ring
    · apply Continuous.intervalIntegrable
      have := continuous_F n
      fun_prop
    · apply Continuous.intervalIntegrable
      have := continuous_F n
      fun_prop
  set t0 : ℝ := 24 / (n : ℝ) ^ 2 with ht0
  set t1 : ℝ := 2 / (n : ℝ) with ht1
  have ht0pos : 0 < t0 := by positivity
  have ht01 : t0 ≤ t1 := by
    rw [ht0, ht1, div_le_div_iff₀ (by positivity) hn0]
    nlinarith
  have hnt0 : (n : ℝ) * t0 ≤ 4 / 25 := by
    have : (n : ℝ) * t0 = 24 / n := by rw [ht0]; field_simp
    rw [this, div_le_div_iff₀ hn0 (by norm_num)]
    linarith
  have hnt1 : (n : ℝ) * t1 = 2 := by rw [ht1]; field_simp
  have ht1pi : t1 ≤ π := by
    have : t1 ≤ 1 := by rw [ht1, div_le_one hn0]; linarith
    linarith
  -- part 1
  have hS : t0 ^ 2 * ((n : ℝ) * (n + 1) * (2 * n + 1) / 18) ≤ 1 / 2 := by
    have : t0 ^ 2 * ((n : ℝ) * (n + 1) * (2 * n + 1) / 18)
        = 32 * ((n + 1) * (2 * n + 1)) / (n : ℝ) ^ 3 := by
      rw [ht0]; field_simp; norm_num
    rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') hn0.le,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hn') hn0.le) hn0.le]
  have hP1 : 3 ^ n * 1000 / (n : ℝ) ^ 6 ≤ ∫ θ in (0 : ℝ)..t0, G θ := by
    have hle : ∀ θ ∈ Set.Icc (0 : ℝ) t0, (3 ^ n * (225 / 1024)) * θ ^ 2 ≤ G θ := by
      intro θ hθ
      obtain ⟨hθ0, hθ1⟩ := hθ
      have hnθ : (n : ℝ) * θ ≤ 4 / 25 := le_trans (by gcongr) hnt0
      have hF := F_lower n hθ0 (by linarith)
      have hF' : 3 ^ n * (1 / 2) ≤ F n θ := by
        refine le_trans ?_ hF
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : θ ^ 2 * ((n : ℝ) * (n + 1) * (2 * n + 1) / 18)
            ≤ t0 ^ 2 * ((n : ℝ) * (n + 1) * (2 * n + 1) / 18) := by gcongr
        linarith
      have hx : (2 * (j : ℝ) + 1) * (θ / 2) ≤ 1 / 2 := by nlinarith
      have hx0 : θ / 2 ≤ (2 * (j : ℝ) + 1) * (θ / 2) := by nlinarith
      have hθ2 : θ / 2 ≤ 1 / 2 := hx0.trans hx
      have s1 := sin_lower (by positivity) hx
      have s1' : 15 / 16 * (θ / 2) ≤ sin ((2 * (j : ℝ) + 1) * (θ / 2)) := by linarith
      have s2 := sin_lower (by positivity) hθ2
      have h15 : 0 ≤ 15 / 16 * (θ / 2) := by positivity
      calc (3 ^ n * (225 / 1024)) * θ ^ 2
          = (3 ^ n * (1 / 2)) * (2 * (15 / 16 * (θ / 2)) * (15 / 16 * (θ / 2))) := by ring
        _ ≤ F n θ * (2 * sin ((2 * (j : ℝ) + 1) * (θ / 2)) * sin (θ / 2)) := by
          apply mul_le_mul hF' _ (by positivity) (le_trans (by positivity) hF')
          apply mul_le_mul _ s2 h15 (by linarith)
          linarith
    have hmono := intervalIntegral.integral_mono_on ht0pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hGi 0 t0) hle
    refine le_trans ?_ hmono
    rw [intervalIntegral.integral_const_mul, integral_pow]
    have : 3 ^ n * (225 / 1024) * ((t0 ^ (2 + 1) - 0 ^ (2 + 1)) / ((2 : ℕ) + 1))
        = 3 ^ n * (2025 / 2) / (n : ℝ) ^ 6 := by
      rw [ht0]; norm_num; field_simp; ring
    rw [this]
    gcongr
    norm_num
  -- part 2
  have hP2 : 0 ≤ ∫ θ in t0..t1, G θ := by
    apply intervalIntegral.integral_nonneg ht01
    intro θ hθ
    obtain ⟨hθ0, hθ1⟩ := hθ
    have hθ0' : 0 ≤ θ := by linarith
    have hnθ : (n : ℝ) * θ ≤ 2 := by rw [← hnt1]; gcongr
    have hF := F_nonneg hθ0' hnθ
    have hx : (2 * (j : ℝ) + 1) * (θ / 2) ≤ π := by nlinarith
    have hy : θ / 2 ≤ π := by linarith
    have s1 := sin_nonneg_of_nonneg_of_le_pi (by positivity) hx
    have s2 := sin_nonneg_of_nonneg_of_le_pi (by positivity) hy
    simp only [hG]
    positivity
  -- part 3
  have hP3 : -(8 * (3 ^ n / (n : ℝ) ^ 6)) ≤ ∫ θ in t1..π, G θ := by
    have hb : ‖∫ θ in t1..π, G θ‖ ≤ (2 * (3 ^ n / (n : ℝ) ^ 6)) * |π - t1| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro θ hθ
      rw [Set.uIoc_of_le ht1pi] at hθ
      have hF := abs_F_le hn hθ.1.le hθ.2
      have s1 := abs_sin_le_one ((2 * (j : ℝ) + 1) * (θ / 2))
      have s2 := abs_sin_le_one (θ / 2)
      simp only [hG]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_two]
      calc |F n θ| * (2 * |sin ((2 * (j : ℝ) + 1) * (θ / 2))| * |sin (θ / 2)|)
          ≤ (3 ^ n / (n : ℝ) ^ 6) * (2 * 1 * 1) := by gcongr
        _ = 2 * (3 ^ n / (n : ℝ) ^ 6) := by ring
    have ht1pos : 0 < t1 := by positivity
    have hlen : |π - t1| ≤ 4 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hq : 0 ≤ 3 ^ n / (n : ℝ) ^ 6 := by positivity
    have := (abs_le.mp (Real.norm_eq_abs _ ▸ hb)).1
    nlinarith
  have hsum : ∫ θ in (0 : ℝ)..π, G θ
      = (∫ θ in (0 : ℝ)..t0, G θ) + (∫ θ in t0..t1, G θ) + ∫ θ in t1..π, G θ := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hGi _ _) (hGi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hGi _ _) (hGi _ _)]
  have hq : 0 ≤ 3 ^ n / (n : ℝ) ^ 6 := by positivity
  have hP1' : 1000 * (3 ^ n / (n : ℝ) ^ 6) ≤ ∫ θ in (0 : ℝ)..t0, G θ := by
    refine le_trans (le_of_eq ?_) hP1; ring
  have hpos : 0 ≤ π * ((A n j : ℝ) - A n (j + 1)) := by
    rw [← hI, hsum]; linarith
  have : 0 ≤ (A n j : ℝ) - A n (j + 1) := nonneg_of_mul_nonneg_right hpos pi_pos
  have h' : ((A n (j + 1) : ℤ) : ℝ) ≤ (A n j : ℤ) := by linarith
  exact_mod_cast h'

end Ternary095
