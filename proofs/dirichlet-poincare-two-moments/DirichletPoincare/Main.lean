module

public import DirichletPoincare.Bound
public import DirichletPoincare.Root
public import DirichletPoincare.Minimiser

@[expose] public section
open Real Set MeasureTheory intervalIntegral

namespace DirichletPoincare

/-- The values of the Rayleigh quotient on the admissible class: nonzero `u ∈ H₀¹(0,1)` with
`∫ u = 0` and `∫ x u = 0`. -/
def quotients : Set ℝ :=
  {r | ∃ u : ℝ → ℝ, IsH01 u ∧ (∃ x ∈ Icc (0 : ℝ) 1, u x ≠ 0) ∧
    ∫ x in (0 : ℝ)..1, u x = 0 ∧ ∫ x in (0 : ℝ)..1, x * u x = 0 ∧
    r = (∫ x in (0 : ℝ)..1, deriv u x ^ 2) / ∫ x in (0 : ℝ)..1, u x ^ 2}

lemma integral_sq_pos {u : ℝ → ℝ} (hu : ContinuousOn u (Icc 0 1)) (hne : ∃ x ∈ Icc (0 : ℝ) 1, u x ≠ 0) :
    0 < ∫ x in (0 : ℝ)..1, u x ^ 2 := by
  obtain ⟨c, hc, hc0⟩ := hne
  exact intervalIntegral.integral_pos zero_lt_one (hu.pow 2) (fun x _ => sq_nonneg _)
    ⟨c, hc, by simpa using pow_pos (abs_pos.2 hc0) 2⟩

lemma ext_ne_zero {z : ℝ} (h1 : π < z) (h2 : z < 3 * π / 2) : ∃ x ∈ Icc (0 : ℝ) 1, ext z x ≠ 0 := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  have hc : cos z < 0 := by
    have := cos_pos_of_mem_Ioo (x := z - π) ⟨by linarith [pi_pos], by linarith⟩
    rw [cos_sub_pi] at this; linarith
  simp only [ext, sub_self, mul_zero, cos_zero]
  linarith

theorem isLeast_quotients {z : ℝ} (h1 : π < z) (h2 : z < 3 * π / 2) (hz : sin z = z * cos z) :
    IsLeast quotients (4 * z ^ 2) := by
  have hz0 : z ≠ 0 := by linarith [pi_pos]
  constructor
  · have hne := ext_ne_zero h1 h2
    refine ⟨ext z, isH01_ext z, hne, integral_ext hz0 hz, integral_id_mul_ext hz0 hz, ?_⟩
    rw [energy_ext hz0 hz, mul_div_assoc,
      div_self (integral_sq_pos (continuous_ext z).continuousOn hne).ne', mul_one]
  · rintro r ⟨u, hu, hne, h0, hm, rfl⟩
    rw [le_div_iff₀ (integral_sq_pos hu.continuousOn hne)]
    exact lower_bound h1 (by linarith [pi_pos]) hz hu h0 hm

/-- **Sharp Dirichlet Poincaré constant with zero mean and zero first moment.**
Let `z` be the least positive solution of `tan z = z`. Then the infimum of
`∫₀¹ u'² / ∫₀¹ u²` over nonzero `u ∈ H₀¹(0,1)` with `∫₀¹ u = ∫₀¹ x u = 0` is `4 z²`, it is attained,
and it lies in the interval of TheoremDB record P2516. -/
theorem sharp_constant :
    ∃ z : ℝ, IsLeast {y : ℝ | 0 < y ∧ tan y = y} z ∧
      IsLeast quotients (4 * z ^ 2) ∧ sInf quotients = 4 * z ^ 2 ∧
      (2019072855634517187241 / 25000000000000000000 : ℝ) < sInf quotients ∧
      sInf quotients < (12323442722488347321 / 152587890625000000 : ℝ) := by
  obtain ⟨z, hleast, hlo, hhi, h1, h2, hz⟩ := exists_least_root
  have hq := isLeast_quotients h1 h2 hz
  have hlo0 : 0 < zLo := by unfold zLo; positivity
  refine ⟨z, hleast, hq, hq.csInf_eq, ?_, ?_⟩
  · rw [hq.csInf_eq]
    have e : (2019072855634517187241 / 25000000000000000000 : ℝ) = 4 * zLo ^ 2 := by
      unfold zLo; norm_num
    rw [e]; nlinarith
  · rw [hq.csInf_eq]
    have e : (12323442722488347321 / 152587890625000000 : ℝ) = 4 * zHi ^ 2 := by
      unfold zHi; norm_num
    rw [e]; nlinarith

/-- The same enclosure in decimals; its width is below `10⁻⁸`. -/
theorem sharp_constant_decimals :
    (80.762914225 : ℝ) < sInf quotients ∧ sInf quotients < (80.762914227 : ℝ) := by
  obtain ⟨z, -, -, -, h1, h2⟩ := sharp_constant
  exact ⟨lt_of_le_of_lt (by norm_num) h1, lt_of_lt_of_le h2 (by norm_num)⟩

end DirichletPoincare
