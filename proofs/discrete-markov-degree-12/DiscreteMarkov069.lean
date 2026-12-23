module

public import Mathlib

@[expose] public section

/-!
# Sharp bound for `|p'(0)|` of degree-12 polynomials bounded on a 129-point grid

Problem (TheoremDB P3670). Determine the exact constant `M = sup |p'(0)|`, where the supremum is
over real polynomials of degree at most `12` with `|p (k/64)| ≤ 1` for every integer
`-64 ≤ k ≤ 64`.

Answer: `M = 7735969990516529 / 702570300807375` (about `11.010955`), and it is attained.

* Upper bound: `deriv_zero_eq` writes `p'(0)` as a rational combination of the values of `p`
  at the 12 grid points `±9/64, ±27/64, ±42/64, ±54/64, ±61/64, ±1`; the absolute values of the
  weights add up to `M`.
* Attained: `extremal` is an explicit polynomial of degree 11 that satisfies all 129 constraints
  and has derivative `M` at `0`.
-/

open Polynomial

namespace DiscreteMarkov069

/-- The admissible polynomials: degree at most `12` and `|p (k/64)| ≤ 1` for all integers
`-64 ≤ k ≤ 64`. -/
def Admissible (p : ℝ[X]) : Prop :=
  p.natDegree ≤ 12 ∧ ∀ k : ℤ, -64 ≤ k → k ≤ 64 → |p.eval ((k : ℝ) / 64)| ≤ 1

/-- The claimed constant. -/
noncomputable def M : ℝ := 7735969990516529 / 702570300807375

/-- The fraction for `M` is in lowest terms. -/
theorem M_reduced : Nat.Coprime 7735969990516529 702570300807375 := by norm_num

/-- The dual certificate: an exact formula for `p'(0)` on polynomials of degree at most `12`. -/
theorem deriv_zero_eq (p : ℝ[X]) (hp : p.natDegree ≤ 12) :
    p.derivative.eval 0 =
      1097367552 / 244011625 * (p.eval (9 / 64) - p.eval (-9 / 64))
      - 426754048 / 837856305 * (p.eval (27 / 64) - p.eval (-27 / 64))
      + 37499106816 / 171750048085 * (p.eval (42 / 64) - p.eval (-42 / 64))
      - 1905152 / 13739625 * (p.eval (54 / 64) - p.eval (-54 / 64))
      + 2115832430592 / 20858519378125 * (p.eval (61 / 64) - p.eval (-61 / 64))
      - 3363713825661 / 83035002943750 * (p.eval 1 - p.eval (-1)) := by
  have h0 : p.derivative.eval 0 = p.coeff 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]; norm_num
  have he : ∀ x : ℝ, p.eval x = ∑ i ∈ Finset.range 13, p.coeff i * x ^ i := fun x =>
    eval_eq_sum_range' (by omega) x
  rw [h0]
  simp only [he, Finset.sum_range_succ, Finset.sum_range_zero]
  ring

/-- The upper bound `|p'(0)| ≤ M` for every admissible polynomial. -/
theorem abs_deriv_zero_le (p : ℝ[X]) (hp : Admissible p) : |p.derivative.eval 0| ≤ M := by
  obtain ⟨hdeg, hb⟩ := hp
  have key : ∀ (k : ℤ) (x : ℝ), -64 ≤ k → k ≤ 64 → x = (k : ℝ) / 64 →
      -1 ≤ p.eval x ∧ p.eval x ≤ 1 := by
    rintro k x h1 h2 rfl
    exact abs_le.mp (hb k h1 h2)
  have a1 := key 9 (9 / 64) (by norm_num) (by norm_num) (by norm_num)
  have a2 := key (-9) (-9 / 64) (by norm_num) (by norm_num) (by norm_num)
  have b1 := key 27 (27 / 64) (by norm_num) (by norm_num) (by norm_num)
  have b2 := key (-27) (-27 / 64) (by norm_num) (by norm_num) (by norm_num)
  have c1 := key 42 (42 / 64) (by norm_num) (by norm_num) (by norm_num)
  have c2 := key (-42) (-42 / 64) (by norm_num) (by norm_num) (by norm_num)
  have d1 := key 54 (54 / 64) (by norm_num) (by norm_num) (by norm_num)
  have d2 := key (-54) (-54 / 64) (by norm_num) (by norm_num) (by norm_num)
  have e1 := key 61 (61 / 64) (by norm_num) (by norm_num) (by norm_num)
  have e2 := key (-61) (-61 / 64) (by norm_num) (by norm_num) (by norm_num)
  have f1 := key 64 1 (by norm_num) (by norm_num) (by norm_num)
  have f2 := key (-64) (-1) (by norm_num) (by norm_num) (by norm_num)
  rw [deriv_zero_eq p hdeg, abs_le, M]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, b1.1, b1.2, b2.1, b2.2, c1.1, c1.2, c2.1, c2.2,
    d1.1, d1.2, d2.1, d2.2, e1.1, e1.2, e2.1, e2.2, f1.1, f1.2, f2.1, f2.2]

/-- An extremal polynomial. -/
noncomputable def extremal : ℝ[X] :=
  C (7735969990516529 / 702570300807375) * X
  + C (-790807540493032343552 / 3585216245020034625) * X ^ 3
  + C (6086125709537154433024 / 4922076539773267875) * X ^ 5
  + C (-7393562865388997757108224 / 2613622642619605241625) * X ^ 7
  + C (7399690300876827664580608 / 2613622642619605241625) * X ^ 9
  + C (-2692753594269368601018368 / 2613622642619605241625) * X ^ 11

/-- `D * extremal (k/64)` as an integer polynomial in `k`. -/
def num (k : ℤ) : ℤ :=
  460455702305770605088368 * k - 2251948035232111634568 * k ^ 3 + 3082020522846440319 * k ^ 5
    - 1721448000843869 * k ^ 7 + 420623695213 * k ^ 9 - 37369463 * k ^ 11

theorem num_bound : ∀ k ∈ Finset.Icc (-64 : ℤ) 64, |num k| ≤ 2676349586042475767424000 := by
  decide +kernel

theorem eval_extremal (k : ℤ) :
    extremal.eval ((k : ℝ) / 64) = (num k : ℝ) / 2676349586042475767424000 := by
  simp only [extremal, num, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  push_cast
  ring

theorem extremal_admissible : Admissible extremal := by
  refine ⟨?_, fun k h1 h2 => ?_⟩
  · unfold extremal
    compute_degree!
  · rw [eval_extremal, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2676349586042475767424000),
      div_le_one (by norm_num)]
    exact_mod_cast num_bound k (Finset.mem_Icc.mpr ⟨h1, h2⟩)

theorem deriv_extremal : extremal.derivative.eval 0 = M := by
  simp [extremal, M]

/-- **Main theorem.** `M` is the largest value of `|p'(0)|` over all real polynomials of degree at
most `12` with `|p (k/64)| ≤ 1` for every integer `-64 ≤ k ≤ 64`. -/
theorem isGreatest_M :
    IsGreatest {y : ℝ | ∃ p : ℝ[X], (p.natDegree ≤ 12 ∧
        ∀ k : ℤ, -64 ≤ k → k ≤ 64 → |p.eval ((k : ℝ) / 64)| ≤ 1) ∧ y = |p.derivative.eval 0|}
      (7735969990516529 / 702570300807375) := by
  constructor
  · refine ⟨extremal, extremal_admissible, ?_⟩
    rw [deriv_extremal, M, abs_of_pos (by norm_num)]
  · rintro y ⟨p, hp, rfl⟩
    exact abs_deriv_zero_le p hp

/-- The supremum, exactly as asked. -/
theorem sSup_eq :
    sSup {y : ℝ | ∃ p : ℝ[X], (p.natDegree ≤ 12 ∧
        ∀ k : ℤ, -64 ≤ k → k ≤ 64 → |p.eval ((k : ℝ) / 64)| ≤ 1) ∧ y = |p.derivative.eval 0|}
      = 7735969990516529 / 702570300807375 :=
  isGreatest_M.csSup_eq

end DiscreteMarkov069

#print axioms DiscreteMarkov069.isGreatest_M
#print axioms DiscreteMarkov069.sSup_eq
