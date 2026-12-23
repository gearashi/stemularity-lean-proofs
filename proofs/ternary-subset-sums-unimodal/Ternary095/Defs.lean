module

public import Mathlib

@[expose] public section

/-!
# Problem 095: unimodality of `∏ (1 + x^k + x^(2k))`

Definitions used in the statement, and elementary facts about the centred coefficients.
-/

namespace Ternary095

open Polynomial Finset

/-- The polynomial `P_n(x) = ∏_{k=1}^n (1 + x^k + x^(2k))`. -/
noncomputable def P (n : ℕ) : ℕ[X] := ∏ k ∈ Finset.Icc 1 n, (1 + X ^ k + X ^ (2 * k))

/-- The finite sequence `a 0, a 1, ..., a d` is unimodal: it weakly increases up to some
index `m` and weakly decreases afterwards. -/
def UnimodalUpTo (a : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ m ≤ d, (∀ i < m, a i ≤ a (i + 1)) ∧ (∀ i, m ≤ i → i < d → a (i + 1) ≤ a i)

/-- The coefficient sequence of a polynomial, from degree `0` to the degree of the polynomial,
is unimodal. -/
def UnimodalCoeffs (p : ℕ[X]) : Prop := UnimodalUpTo p.coeff p.natDegree

lemma P_zero : P 0 = 1 := by simp [P]

lemma P_succ (n : ℕ) : P (n + 1) = P n * (1 + X ^ (n + 1) + X ^ (2 * (n + 1))) := by
  unfold P
  rw [Finset.prod_Icc_succ_top (by omega)]

/-- Half of the degree: `N n = n (n + 1) / 2`, written by recursion. -/
def N : ℕ → ℕ
  | 0 => 0
  | n + 1 => N n + (n + 1)

lemma two_mul_N (n : ℕ) : 2 * N n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [N]; rw [Nat.mul_add, ih]; ring

lemma le_N (n : ℕ) : n ≤ N n := by
  cases n with
  | zero => simp [N]
  | succ n => simp [N]

/-- The centred coefficients. -/
def A : ℕ → ℤ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | n + 1, j => A n (j - (n + 1)) + A n j + A n (j + (n + 1))

lemma A_zero (j : ℤ) : A 0 j = if j = 0 then 1 else 0 := rfl

lemma A_succ (n : ℕ) (j : ℤ) :
    A (n + 1) j = A n (j - (n + 1)) + A n j + A n (j + (n + 1)) := rfl

lemma A_neg (n : ℕ) (j : ℤ) : A n (-j) = A n j := by
  induction n generalizing j with
  | zero => simp [A_zero]
  | succ n ih =>
    rw [A_succ, A_succ, ih j]
    have h1 : -j - ((n : ℤ) + 1) = -(j + (n + 1)) := by ring
    have h2 : -j + ((n : ℤ) + 1) = -(j - (n + 1)) := by ring
    rw [h1, h2, ih, ih]
    ring

lemma A_eq_zero (n : ℕ) (j : ℤ) (h : (N n : ℤ) < |j|) : A n j = 0 := by
  induction n generalizing j with
  | zero =>
    rw [A_zero, ite_eq_right]
    rintro rfl
    simp [N] at h
  | succ n ih =>
    have hN : ((N (n + 1) : ℕ) : ℤ) = N n + (n + 1) := by simp [N]
    rw [hN] at h
    rw [A_succ, ih, ih, ih]
    · simp
    · rcases abs_cases j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases abs_cases (j + ((n : ℤ) + 1)) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
    · omega
    · rcases abs_cases j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases abs_cases (j - ((n : ℤ) + 1)) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega

/-- The coefficients of `P n` are the centred coefficients, shifted by `N n`. -/
lemma coeff_P (n i : ℕ) : ((P n).coeff i : ℤ) = A n ((i : ℤ) - N n) := by
  induction n generalizing i with
  | zero =>
    rw [P_zero, A_zero, coeff_one]
    simp [N]
  | succ n ih =>
    have hN : ((N (n + 1) : ℕ) : ℤ) = N n + (n + 1) := by simp [N]
    rw [P_succ, mul_add, mul_add, mul_one, coeff_add, coeff_add, coeff_mul_X_pow',
      coeff_mul_X_pow', hN, A_succ]
    push_cast
    have e1 : (i : ℤ) - (N n + (n + 1)) + (n + 1) = i - N n := by ring
    rw [e1, ← ih i]
    have h1 : ((if n + 1 ≤ i then (P n).coeff (i - (n + 1)) else 0 : ℕ) : ℤ)
        = A n ((i : ℤ) - (N n + (n + 1))) := by
      split_ifs with h
      · rw [ih]; congr 1; push_cast [Nat.cast_sub h]; ring
      · rw [A_eq_zero]
        · simp
        · rw [abs_of_neg] <;> omega
    have h2 : ((if 2 * (n + 1) ≤ i then (P n).coeff (i - 2 * (n + 1)) else 0 : ℕ) : ℤ)
        = A n ((i : ℤ) - (N n + (n + 1)) - (n + 1)) := by
      split_ifs with h
      · rw [ih]; congr 1; push_cast [Nat.cast_sub h]; ring
      · rw [A_eq_zero]
        · simp
        · rw [abs_of_neg] <;> omega
    push_cast at h1 h2
    rw [h1, h2]
    ring

lemma natDegree_P (n : ℕ) : (P n).natDegree = 2 * N n := by
  have hle : (P n).natDegree ≤ 2 * N n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    have := coeff_P n i
    rw [A_eq_zero n _ (by rw [abs_of_nonneg] <;> omega)] at this
    exact_mod_cast this
  have hA : ∀ n : ℕ, A n (N n) = 1 := by
    intro n
    induction n with
    | zero => simp [A_zero, N]
    | succ n ih =>
      have hN : ((N (n + 1) : ℕ) : ℤ) = N n + (n + 1) := by simp [N]
      have hn := le_N n
      rw [A_succ, hN, A_eq_zero n (N n + (n + 1)) (by rw [abs_of_nonneg] <;> omega),
        A_eq_zero n (N n + (n + 1) + (n + 1)) (by rw [abs_of_nonneg] <;> omega)]
      have : (N n : ℤ) + (n + 1) - (n + 1) = N n := by ring
      rw [this, ih]; norm_num
  refine le_antisymm hle (le_natDegree_of_ne_zero ?_)
  have := coeff_P n (2 * N n)
  have e : ((2 * N n : ℕ) : ℤ) - N n = N n := by push_cast; ring
  rw [e, hA n] at this
  intro h0
  rw [h0] at this
  norm_num at this

/-- The first differences are nonnegative on the right half. -/
def Good (n : ℕ) : Prop := ∀ j : ℕ, A n (j + 1) ≤ A n j

/-- If `Good n`, the coefficient sequence of `P n` is unimodal, with its peak in the middle. -/
lemma unimodal_of_good {n : ℕ} (h : Good n) : UnimodalCoeffs (P n) := by
  refine ⟨N n, by rw [natDegree_P]; omega, ?_, ?_⟩
  · intro i hi
    have h1 := coeff_P n i
    have h2 := coeff_P n (i + 1)
    have h3 := h (N n - (i + 1))
    have e1 : ((i : ℤ) - N n) = -(((N n - (i + 1) : ℕ) : ℤ) + 1) := by omega
    have e2 : (((i + 1 : ℕ) : ℤ) - N n) = -((N n - (i + 1) : ℕ) : ℤ) := by omega
    rw [e1, A_neg] at h1
    rw [e2, A_neg] at h2
    rw [← h1, ← h2] at h3
    exact_mod_cast h3
  · intro i hi _
    have h1 := coeff_P n i
    have h2 := coeff_P n (i + 1)
    have h3 := h (i - N n)
    have e1 : ((i : ℤ) - N n) = ((i - N n : ℕ) : ℤ) := by omega
    have e2 : (((i + 1 : ℕ) : ℤ) - N n) = ((i - N n : ℕ) : ℤ) + 1 := by omega
    rw [e1] at h1
    rw [e2] at h2
    rw [← h1, ← h2] at h3
    exact_mod_cast h3

/-- Induction step: only the `n + 1` central differences have to be checked. -/
lemma good_succ {n : ℕ} (h : Good n)
    (hc : ∀ j : ℕ, j < n + 1 → A (n + 1) (j + 1) ≤ A (n + 1) j) : Good (n + 1) := by
  intro j
  by_cases hj : j < n + 1
  · exact hc j hj
  · push Not at hj
    rw [A_succ, A_succ]
    have h1 := h (j - (n + 1))
    have h2 := h j
    have h3 := h (j + (n + 1))
    have e1 : ((j - (n + 1) : ℕ) : ℤ) = (j : ℤ) - (n + 1) := by omega
    have e2 : (j : ℤ) + 1 - (n + 1) = (j : ℤ) - (n + 1) + 1 := by ring
    have e3 : (j : ℤ) + 1 + (n + 1) = (j : ℤ) + (n + 1) + 1 := by ring
    rw [e1] at h1
    push_cast at h3
    rw [e2, e3]
    linarith

end Ternary095
