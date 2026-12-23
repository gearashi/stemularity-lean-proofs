module

public import Mathlib

@[expose] public section
open Real Set

namespace DirichletPoincare

/-- The one inequality behind the lower bound: a square completed term by term. -/
theorem seq_ineq {μ : ℝ} (h1 : 1 < μ) (h4 : μ < 4)
    (hS : HasSum (fun n : ℕ => 1 / (((n : ℝ) + 2) ^ 2 - μ)) (1 / (μ - 1)))
    {c a : ℕ → ℝ} (hc0 : c 0 = 1) (hc : ∀ n, |c n| ≤ 1)
    (ha : HasSum (fun n => c n * a n) 0) {P Q : ℝ}
    (hP : HasSum (fun n : ℕ => a n ^ 2) P)
    (hQ : HasSum (fun n : ℕ => ((n : ℝ) + 1) ^ 2 * a n ^ 2) Q) : μ * P ≤ Q := by
  have hW := hQ.sub (hP.mul_left μ)
  have hW' := (hasSum_nat_add_iff' (f := fun n : ℕ => ((n : ℝ) + 1) ^ 2 * a n ^ 2 - μ * a n ^ 2) 1).2 hW
  have ha' := (hasSum_nat_add_iff' (f := fun n : ℕ => c n * a n) 1).2 ha
  have hμ : 0 < μ - 1 := by linarith
  have key := hasSum_le (f := fun n : ℕ => 2 * (-(μ - 1) * a 0) * (c (n + 1) * a (n + 1))
      - ((μ - 1) * a 0) ^ 2 * (1 / (((n : ℝ) + 2) ^ 2 - μ))) ?_
      ((ha'.mul_left (2 * (-(μ - 1) * a 0))).sub (hS.mul_left (((μ - 1) * a 0) ^ 2))) hW'
  · simp only [Finset.sum_range_one, hc0, Nat.cast_zero] at key
    have e : ((μ - 1) * a 0) ^ 2 * (1 / (μ - 1)) = (μ - 1) * a 0 ^ 2 := by field_simp
    rw [e] at key
    nlinarith [key]
  · intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hw : 0 < ((n : ℝ) + 2) ^ 2 - μ := by nlinarith
    set w := ((n : ℝ) + 2) ^ 2 - μ
    have e1 : (((n + 1 : ℕ) : ℝ) + 1) ^ 2 * a (n + 1) ^ 2 - μ * a (n + 1) ^ 2 = w * a (n + 1) ^ 2 := by
      simp only [w]; push_cast; ring
    rw [e1]
    set θ := (μ - 1) * a 0
    set t := a (n + 1)
    have hc2 : c (n + 1) ^ 2 ≤ 1 := by
      have := hc (n + 1); rw [← sq_abs]; nlinarith [abs_nonneg (c (n + 1))]
    have h : 0 ≤ (w * t + θ * c (n + 1)) ^ 2 / w + θ ^ 2 * (1 - c (n + 1) ^ 2) / w := by
      have : 0 ≤ 1 - c (n + 1) ^ 2 := by linarith
      positivity
    have e2 : (w * t + θ * c (n + 1)) ^ 2 / w + θ ^ 2 * (1 - c (n + 1) ^ 2) / w
        = w * t ^ 2 - (2 * (-(μ - 1) * a 0) * (c (n + 1) * t) - θ ^ 2 * (1 / w)) := by
      simp only [θ]; field_simp; ring
    linarith [h, e2]

/-- The secular equation: `tan z = z` in the form of the cotangent partial fractions. -/
theorem secular {z : ℝ} (hz1 : π < z) (hz2 : z < 2 * π) (h : sin z = z * cos z) :
    HasSum (fun n : ℕ => 1 / (((n : ℝ) + 2) ^ 2 - (z / π) ^ 2)) (1 / ((z / π) ^ 2 - 1)) := by
  have hπ := pi_pos
  have hx1 : 1 < z / π := by rwa [lt_div_iff₀ hπ, one_mul]
  have hx2 : z / π < 2 := by rwa [div_lt_iff₀ hπ]
  set x := z / π with hx
  have hzx : z = π * x := by rw [hx]; field_simp
  have hmem : (x : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have hn' : (n : ℝ) = x := by exact_mod_cast hn
    have h1 : (1 : ℤ) < n := by exact_mod_cast hn'.symm ▸ hx1
    have h2 : n < (2 : ℤ) := by exact_mod_cast hn'.symm ▸ hx2
    omega
  have hcos : cos z ≠ 0 := by
    intro hc
    have hs : sin z = 0 := by rw [h, hc, mul_zero]
    have := sin_sq_add_cos_sq z
    rw [hs, hc] at this; norm_num at this
  have hsum := (summable_cotTerm hmem).hasSum
  rw [← cot_series_rep' hmem] at hsum
  have hcot : (π : ℂ) * Complex.cot (π * x) - 1 / x = 0 := by
    have : (π : ℂ) * x = ((z : ℝ) : ℂ) := by rw [hzx]; push_cast; ring
    rw [this, Complex.cot, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h]
    have hzne : (z : ℂ) ≠ 0 := by exact_mod_cast (by linarith : z ≠ 0)
    have hcne : ((cos z : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hcos
    have hxne : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x ≠ 0)
    have hπne : (π : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
    have hz' : (z : ℂ) = π * x := by exact_mod_cast hzx
    push_cast
    have hcne' : Complex.cos z ≠ 0 := by simpa using hcne
    rw [hz'] at hcne' ⊢
    field_simp
    ring
  rw [hcot] at hsum
  have hreal : HasSum (fun n : ℕ => 1 / (x - (n + 1)) + 1 / (x + (n + 1))) (0 : ℝ) := by
    have := Complex.hasSum_re hsum
    simp only [Complex.zero_re] at this
    refine this.congr_fun ?_ |> id
    intro n
    have : cotTerm (x : ℂ) n = ((1 / (x - (n + 1)) + 1 / (x + (n + 1)) : ℝ) : ℂ) := by
      simp only [cotTerm]; push_cast; ring
    rw [this, Complex.ofReal_re]
  have h2 := hreal.mul_left (-1 / (2 * x))
  rw [mul_zero] at h2
  have h3 : HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2 - x ^ 2)) 0 := by
    refine h2.congr_fun ?_ |> id
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hne : ∀ m : ℤ, x - m ≠ 0 := by
      intro m hm
      rw [Complex.mem_integerComplement_iff] at hmem
      exact hmem ⟨m, by exact_mod_cast (by linarith : (m : ℝ) = x)⟩
    have a1 : x - ((n : ℝ) + 1) ≠ 0 := by simpa using hne (n + 1)
    have a2 : x + ((n : ℝ) + 1) ≠ 0 := by positivity
    have a3 : ((n : ℝ) + 1) ^ 2 - x ^ 2 ≠ 0 := by
      have : ((n : ℝ) + 1) ^ 2 - x ^ 2 = -((x - (n + 1)) * (x + (n + 1))) := by ring
      rw [this]; exact neg_ne_zero.2 (mul_ne_zero a1 a2)
    have a4 : x ≠ 0 := by linarith
    field_simp
    ring
  have h4 := (hasSum_nat_add_iff' (f := fun n : ℕ => 1 / (((n : ℝ) + 1) ^ 2 - x ^ 2)) 1).2 h3
  convert h4 using 1
  · ext n; push_cast; ring_nf
  · simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, zero_sub]
    rw [← neg_sub, div_neg]

end DirichletPoincare
