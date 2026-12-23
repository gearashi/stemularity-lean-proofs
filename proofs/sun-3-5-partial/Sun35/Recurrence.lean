module

public import Mathlib

@[expose] public section

/-!
# The Apéry-like numbers `a n = ∑ j, C(n,j)^2 C(2j,j)` and their recurrence

`(n+2)^2 a(n+2) = (10(n+1)(n+2)+3) a(n+1) - 9 (n+1)^2 a(n)`, proved by creative telescoping
with the certificate `G(k) = k^3 (3k - 4N) τ(N,k)`, `N = n+2`.
-/

open Finset

namespace Sun35

/-- Sun's sequence `a_n = ∑_{j=0}^n C(n,j)^2 C(2j,j)` (Z.-H. Sun, AIMS Math. 7 (2022), p. 2729). -/
def a (n : ℕ) : ℕ := ∑ j ∈ range (n + 1), (n.choose j) ^ 2 * (2 * j).choose j

/-- The summand `τ(n,k) = C(n,k)^2 C(2k,k)`, as a rational number. -/
def tau (n k : ℕ) : ℚ := ((n.choose k : ℚ)) ^ 2 * ((2 * k).choose k : ℚ)

/-- The telescoping certificate, multiplied by `N^2`. -/
def G (N k : ℕ) : ℚ := (k : ℚ) ^ 3 * (3 * k - 4 * N) * tau N k

lemma choose_rel1 (m k : ℕ) (hk : k ≤ m + 2) :
    ((m + 1).choose k : ℚ) * (m + 2) = ((m + 2).choose k : ℚ) * ((m : ℚ) + 2 - k) := by
  have h := Nat.choose_mul_succ_eq (m + 1) k
  have h' : ((m + 1).choose k * (m + 2) : ℕ) = ((m + 2).choose k * (m + 2 - k) : ℕ) := by
    simpa [add_assoc] using h
  have := congrArg (fun x : ℕ => (x : ℚ)) h'
  push_cast [Nat.cast_sub hk] at this
  linarith

lemma choose_rel2 (m k : ℕ) (hk : k ≤ m + 2) :
    (m.choose k : ℚ) * (m + 1) = ((m + 1).choose k : ℚ) * ((m : ℚ) + 1 - k) := by
  rcases Nat.lt_or_ge (m + 1) k with h | h
  · have hk2 : k = m + 2 := by omega
    subst hk2
    rw [Nat.choose_eq_zero_of_lt (by omega : m < m + 2),
      Nat.choose_eq_zero_of_lt (by omega : m + 1 < m + 2)]
    simp
  · have h0 := Nat.choose_mul_succ_eq m k
    have := congrArg (fun x : ℕ => (x : ℚ)) h0
    push_cast [Nat.cast_sub h] at this
    linarith

lemma choose_rel3 (n k : ℕ) (hk : k ≤ n) :
    (n.choose (k + 1) : ℚ) * (k + 1) = (n.choose k : ℚ) * ((n : ℚ) - k) := by
  have h0 := Nat.choose_succ_right_eq n k
  have := congrArg (fun x : ℕ => (x : ℚ)) h0
  push_cast [Nat.cast_sub hk] at this
  linarith

lemma central_rel (k : ℕ) :
    ((2 * (k + 1)).choose (k + 1) : ℚ) * (k + 1) = 2 * (2 * k + 1) * ((2 * k).choose k : ℚ) := by
  have h0 := Nat.succ_mul_centralBinom_succ k
  simp only [Nat.centralBinom_eq_two_mul_choose] at h0
  have := congrArg (fun x : ℕ => (x : ℚ)) h0
  push_cast at this
  linarith

/-- The telescoping identity, for every `m` and `k`, with `N = m + 2`. -/
lemma telescope (m k : ℕ) :
    ((m : ℚ) + 2) ^ 2 * (((m : ℚ) + 2) ^ 2 * tau (m + 2) k
      - (10 * ((m : ℚ) + 2) * ((m : ℚ) + 1) + 3) * tau (m + 1) k
      + 9 * ((m : ℚ) + 1) ^ 2 * tau m k)
    = G (m + 2) (k + 1) - G (m + 2) k := by
  rcases Nat.lt_or_ge (m + 2) k with hk | hk
  · simp only [G, tau]
    rw [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (by omega : m + 1 < k),
      Nat.choose_eq_zero_of_lt (by omega : m < k),
      Nat.choose_eq_zero_of_lt (by omega : m + 2 < k + 1)]
    simp
  · set x : ℚ := ((m + 2).choose k : ℚ)
    set y : ℚ := ((2 * k).choose k : ℚ)
    have hm2 : (m : ℚ) + 2 ≠ 0 := by positivity
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hB : ((m + 1).choose k : ℚ) = x * ((m : ℚ) + 2 - k) / ((m : ℚ) + 2) := by
      rw [eq_div_iff hm2]; exact choose_rel1 m k hk
    have hA : (m.choose k : ℚ) =
        x * ((m : ℚ) + 2 - k) * ((m : ℚ) + 1 - k) / (((m : ℚ) + 2) * ((m : ℚ) + 1)) := by
      rw [eq_div_iff (mul_ne_zero hm2 hm1)]
      have h2 := choose_rel2 m k hk
      rw [hB] at h2
      field_simp at h2 ⊢
      linarith
    have hY : ((m + 2).choose (k + 1) : ℚ) = x * ((m : ℚ) + 2 - k) / ((k : ℚ) + 1) := by
      rw [eq_div_iff hk1]
      have := choose_rel3 (m + 2) k hk
      push_cast at this
      linarith
    have hc : ((2 * (k + 1)).choose (k + 1) : ℚ) = 2 * (2 * k + 1) * y / ((k : ℚ) + 1) := by
      rw [eq_div_iff hk1]; exact central_rel k
    simp only [G, tau]
    rw [hB, hA, hY, hc]
    push_cast
    field_simp
    ring

lemma sum_tau (n : ℕ) : ∑ k ∈ range (n + 1), tau n k = (a n : ℚ) := by
  simp [a, tau]

lemma sum_tau_extend (n e : ℕ) : ∑ k ∈ range (n + 1 + e), tau n k = (a n : ℚ) := by
  induction e with
  | zero => simpa using sum_tau n
  | succ e ih =>
    rw [← add_assoc, sum_range_succ, ih]
    simp [tau, Nat.choose_eq_zero_of_lt (by omega : n < n + 1 + e)]

/-- The three-term recurrence of `a`, with parameters `(10, 3, 9)`. -/
theorem a_rec (m : ℕ) :
    ((m : ℤ) + 2) ^ 2 * a (m + 2) =
      (10 * ((m : ℤ) + 1) * ((m : ℤ) + 2) + 3) * a (m + 1) - 9 * ((m : ℤ) + 1) ^ 2 * a m := by
  have hsum := Finset.sum_range_sub (G (m + 2)) (m + 3)
  have hG0 : G (m + 2) 0 = 0 := by simp [G]
  have hGe : G (m + 2) (m + 3) = 0 := by
    simp [G, tau, Nat.choose_eq_zero_of_lt (by omega : m + 2 < m + 3)]
  rw [hG0, hGe, sub_zero] at hsum
  simp_rw [← telescope] at hsum
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have e2 : ∑ k ∈ range (m + 3), tau (m + 2) k = a (m + 2) := sum_tau_extend (m + 2) 0
  have e1 : ∑ k ∈ range (m + 3), tau (m + 1) k = a (m + 1) := by
    simpa using sum_tau_extend (m + 1) 1
  have e0 : ∑ k ∈ range (m + 3), tau m k = a m := by
    simpa using sum_tau_extend m 2
  rw [e2, e1, e0] at hsum
  have hm2 : ((m : ℚ) + 2) ^ 2 ≠ 0 := by positivity
  have key := (mul_eq_zero.mp hsum).resolve_left hm2
  have : (((m : ℤ) + 2) ^ 2 * a (m + 2) : ℚ) =
      ((10 * ((m : ℤ) + 1) * ((m : ℤ) + 2) + 3) * a (m + 1) - 9 * ((m : ℤ) + 1) ^ 2 * a m : ℤ) := by
    push_cast; linarith
  exact_mod_cast this

lemma a_zero : a 0 = 1 := by decide
lemma a_one : a 1 = 3 := by decide

end Sun35
