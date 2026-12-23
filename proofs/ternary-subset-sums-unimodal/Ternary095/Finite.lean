module

public import Ternary095.Defs

@[expose] public section

/-!
# The finite part: `n < 150`

`P_n(2^240)` is one natural number whose digits in base `2^240` are the coefficients of `P_n`.
The Lean kernel computes these numbers and compares the central digits.
-/

namespace Ternary095

open Polynomial Finset

/-- The base used for packing the coefficients. -/
def b : ℕ := 2 ^ 240

lemma b_pos : 0 < b := by unfold b; positivity

/-- `pack n = P_n(b)`. -/
def pack : ℕ → ℕ
  | 0 => 1
  | n + 1 => pack n * (1 + b ^ (n + 1) + b ^ (2 * (n + 1)))

lemma pack_eq (n : ℕ) : pack n = (P n).eval b := by
  induction n with
  | zero => simp [pack, P_zero]
  | succ n ih => rw [P_succ, pack, ih]; simp

/-- Digits of `p(b)` in base `b` are the coefficients of `p`, if these are smaller than `b`. -/
lemma digit_eval (p : ℕ[X]) (B : ℕ) (hp : ∀ i, p.coeff i < B) (i : ℕ) :
    p.eval B / B ^ i % B = p.coeff i := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hp 0)
  induction i generalizing p with
  | zero =>
    conv_lhs => rw [← divX_mul_X_add p]
    simp [Nat.mod_eq_of_lt (hp 0)]
  | succ i ih =>
    have h := ih p.divX (fun k => by rw [coeff_divX]; exact hp _)
    rw [coeff_divX] at h
    rw [← h]
    conv_lhs => rw [← divX_mul_X_add p]
    rw [eval_add, eval_mul, eval_X, eval_C, pow_succ', ← Nat.div_div_eq_div_mul]
    congr 2
    rw [Nat.add_div_of_dvd_right (Dvd.intro_left _ rfl), Nat.mul_div_cancel _ hB,
      Nat.div_eq_of_lt (hp 0), Nat.add_zero]

lemma coeff_le_eval_one (p : ℕ[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  rw [eval_eq_sum, Polynomial.sum]
  by_cases h : i ∈ p.support
  · simpa using Finset.single_le_sum (f := fun k => p.coeff k * 1 ^ k)
      (fun _ _ => Nat.zero_le _) h
  · rw [notMem_support_iff.mp h]; exact Nat.zero_le _

lemma eval_one_P (n : ℕ) : (P n).eval 1 = 3 ^ n := by
  unfold P
  simp [eval_prod]

lemma coeff_lt {n : ℕ} (hn : n ≤ 150) (i : ℕ) : (P n).coeff i < b := by
  calc (P n).coeff i ≤ 3 ^ n := (coeff_le_eval_one _ i).trans_eq (eval_one_P n)
    _ ≤ 3 ^ 150 := Nat.pow_le_pow_right (by norm_num) hn
    _ < b := by unfold b; norm_num

lemma digit_pack {n : ℕ} (hn : n ≤ 150) (i : ℕ) : pack n / b ^ i % b = (P n).coeff i := by
  rw [pack_eq]; exact digit_eval _ _ (coeff_lt hn) i

/-- The first `k + 1` digits of `M` are weakly decreasing. -/
def chk (k : ℕ) : ℕ → Bool :=
  Nat.rec (fun _ => true)
    (fun _ r M => cond (Nat.ble (Nat.mod (Nat.div M b) b) (Nat.mod M b)) (r (Nat.div M b)) false) k

lemma chk_succ (k M : ℕ) :
    chk (k + 1) M = cond (Nat.ble (M / b % b) (M % b)) (chk k (M / b)) false := rfl

lemma chk_sound (k M : ℕ) (h : chk k M = true) :
    ∀ j < k, M / b ^ (j + 1) % b ≤ M / b ^ j % b := by
  induction k generalizing M with
  | zero => intro j hj; omega
  | succ k ih =>
    rw [chk_succ] at h
    cases hc : Nat.ble (M / b % b) (M % b) with
    | false => rw [hc] at h; simp at h
    | true =>
      rw [hc] at h
      have h' := ih _ h
      intro j hj
      cases j with
      | zero => simpa using Nat.le_of_ble_eq_true hc
      | succ j =>
        have := h' j (by omega)
        rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ', ← pow_succ'] at this

lemma central_of_chk {n k : ℕ} (hn : n ≤ 150) (h : chk k (pack n / b ^ N n) = true) :
    ∀ j : ℕ, j < k → A n (j + 1) ≤ A n j := by
  intro j hj
  have := chk_sound k _ h j hj
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
    digit_pack hn, digit_pack hn] at this
  have h1 := coeff_P n (N n + (j + 1))
  have h2 := coeff_P n (N n + j)
  have e1 : ((N n + (j + 1) : ℕ) : ℤ) - N n = j + 1 := by push_cast; ring
  have e2 : ((N n + j : ℕ) : ℤ) - N n = j := by push_cast; ring
  rw [e1] at h1
  rw [e2] at h2
  rw [← h1, ← h2]
  exact_mod_cast this

lemma A_nonneg (n : ℕ) (j : ℤ) : 0 ≤ A n j := by
  induction n generalizing j with
  | zero => rw [A_zero]; split_ifs <;> norm_num
  | succ n ih => rw [A_succ]; have := ih (j - (n + 1)); have := ih j; have := ih (j + (n + 1)); omega

lemma good_of_chk {n : ℕ} (hn : n ≤ 150) (h : chk (N n) (pack n / b ^ N n) = true) : Good n := by
  intro j
  by_cases hj : j < N n
  · exact central_of_chk hn h j hj
  · rw [A_eq_zero n (j + 1) (by rw [abs_of_nonneg] <;> omega)]
    exact A_nonneg n j

/-- Checks the orders `n + 1, ..., n + f`, where `Q = pack n` and `s = N n`. -/
def run (f : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ _ => true)
    (fun _ r n s Q =>
      cond (chk (n + 1) (Nat.div (Nat.mul Q (1 + b ^ (n + 1) + b ^ (2 * (n + 1)))) (b ^ (s + (n + 1)))))
        (r (n + 1) (s + (n + 1)) (Nat.mul Q (1 + b ^ (n + 1) + b ^ (2 * (n + 1))))) false) f

lemma run_succ (f n s Q : ℕ) :
    run (f + 1) n s Q
      = cond (chk (n + 1) ((Q * (1 + b ^ (n + 1) + b ^ (2 * (n + 1)))) / b ^ (s + (n + 1))))
        (run f (n + 1) (s + (n + 1)) (Q * (1 + b ^ (n + 1) + b ^ (2 * (n + 1))))) false := rfl

lemma run_sound (f n : ℕ) (h : run f n (N n) (pack n) = true) :
    ∀ m, n < m → m ≤ n + f → chk m (pack m / b ^ N m) = true := by
  induction f generalizing n with
  | zero => intro m h1 h2; omega
  | succ f ih =>
    rw [run_succ] at h
    have e1 : pack n * (1 + b ^ (n + 1) + b ^ (2 * (n + 1))) = pack (n + 1) := rfl
    have e2 : N n + (n + 1) = N (n + 1) := rfl
    rw [e1, e2] at h
    cases hc : chk (n + 1) (pack (n + 1) / b ^ N (n + 1)) with
    | false => rw [hc] at h; simp at h
    | true =>
      rw [hc] at h
      intro m h1 h2
      rcases Nat.lt_or_ge (n + 1) m with h3 | h3
      · exact ih (n + 1) h m h3 (by omega)
      · obtain rfl : m = n + 1 := by omega
        exact hc

set_option maxRecDepth 100000 in
lemma run_true : run 138 11 (N 11) (pack 11) = true := by decide +kernel

lemma central_small {n : ℕ} (h1 : 12 ≤ n) (h2 : n < 150) :
    ∀ j : ℕ, j < n → A n (j + 1) ≤ A n j :=
  central_of_chk (by omega) (run_sound 138 11 run_true n (by omega) (by omega))

lemma good_0 : Good 0 := good_of_chk (by omega) (by decide +kernel)
lemma good_1 : Good 1 := good_of_chk (by omega) (by decide +kernel)
lemma good_3 : Good 3 := good_of_chk (by omega) (by decide +kernel)
lemma good_5 : Good 5 := good_of_chk (by omega) (by decide +kernel)
lemma good_7 : Good 7 := good_of_chk (by omega) (by decide +kernel)
lemma good_11 : Good 11 := good_of_chk (by omega) (by decide +kernel)

/-- A valley at `i + 1` excludes unimodality. -/
lemma not_unimodal_of_valley {n : ℕ} (hn : n ≤ 150) (i : ℕ) (hi : i + 1 < 2 * N n)
    (h1 : pack n / b ^ (i + 1) % b < pack n / b ^ i % b)
    (h2 : pack n / b ^ (i + 1) % b < pack n / b ^ (i + 2) % b) : ¬ UnimodalCoeffs (P n) := by
  rw [digit_pack hn, digit_pack hn] at h1 h2
  rintro ⟨m, _, hup, hdown⟩
  rw [natDegree_P] at hdown
  rcases Nat.lt_or_ge i m with h | h
  · have := hup i h; omega
  · have := hdown (i + 1) (by omega) hi
    have e : i + 1 + 1 = i + 2 := rfl
    rw [e] at this; omega

lemma not_2 : ¬ UnimodalCoeffs (P 2) :=
  not_unimodal_of_valley (by omega) 2 (by decide) (by decide +kernel) (by decide +kernel)
lemma not_4 : ¬ UnimodalCoeffs (P 4) :=
  not_unimodal_of_valley (by omega) 8 (by decide) (by decide +kernel) (by decide +kernel)
lemma not_6 : ¬ UnimodalCoeffs (P 6) :=
  not_unimodal_of_valley (by omega) 20 (by decide) (by decide +kernel) (by decide +kernel)
lemma not_8 : ¬ UnimodalCoeffs (P 8) :=
  not_unimodal_of_valley (by omega) 34 (by decide) (by decide +kernel) (by decide +kernel)
lemma not_9 : ¬ UnimodalCoeffs (P 9) :=
  not_unimodal_of_valley (by omega) 44 (by decide) (by decide +kernel) (by decide +kernel)
lemma not_10 : ¬ UnimodalCoeffs (P 10) :=
  not_unimodal_of_valley (by omega) 54 (by decide) (by decide +kernel) (by decide +kernel)

end Ternary095
