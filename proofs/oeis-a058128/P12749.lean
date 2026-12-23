module

public import Mathlib

@[expose] public section

/-!
# Rotondo's conjecture on OEIS A058128 (TheoremDB P12749)

OEIS A058128: `a(1) = 1`, `a(n) = (n^n - n) / (n - 1)^2` for `n ≥ 2`.
Comment by Davide Rotondo, 6 Nov 2024:
"Conjecture: For even n, a(n) is prime or a weak Fermat pseudoprime to base n."

A weak Fermat pseudoprime to base `b` is a composite `m` with `b ^ m ≡ b (mod m)`.

Main results:
* `rotondo_conjecture`: the conjecture, with the quotient taken in `ℚ`, so that nothing is hidden by
  truncated subtraction or by rounding in natural number division.
* `rotondo_conjecture_nat`: the same for the natural number quotient, together with exactness.
* `prime_iff`: for even `n ≥ 2` the value is prime only for `n = 2`.
* `not_fermatPsp`: the value is never a Fermat pseudoprime to base `n` in the usual (coprime) sense,
  so the word "weak" in the conjecture is needed.
-/

namespace P12749

/-- `m` is a weak Fermat pseudoprime to base `b`: `m` is composite and `b ^ m ≡ b (mod m)`. -/
def WeakFermatPsp (b m : ℕ) : Prop :=
  1 < m ∧ ¬ m.Prime ∧ b ^ m ≡ b [MOD m]

/-- The term `a(n)` of OEIS A058128 for `n ≥ 2`, as a natural number quotient. -/
def a (n : ℕ) : ℕ := (n ^ n - n) / (n - 1) ^ 2

/-- Binomial expansion of `(1 + d) ^ j` up to a multiple of `d ^ 3`. -/
lemma expansion (d j : ℕ) :
    ∃ c : ℕ, (1 + d) ^ j = 1 + j * d + j.choose 2 * d ^ 2 + c * d ^ 3 := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + c * d + j.choose 2, ?_⟩
    have h2 : (j + 1).choose 2 = j + j.choose 2 := by
      rw [Nat.choose_succ_succ' j 1, Nat.choose_one_right]
    rw [pow_succ, hc, h2]
    ring

/-- For `n = 2 * k + 2` and `d = n - 1 = 2 * k + 1`:
`n ^ d = 1 + d ^ 2 * (1 + d * q)` with `k ≤ q`. -/
lemma key (k : ℕ) :
    ∃ q : ℕ, k ≤ q ∧
      (2 * k + 2) ^ (2 * k + 1) = 1 + (2 * k + 1) ^ 2 * (1 + (2 * k + 1) * q) := by
  obtain ⟨c, hc⟩ := expansion (2 * k + 1) (2 * k + 1)
  have hch : (2 * k + 1).choose 2 = k * (2 * k + 1) := by
    rw [Nat.choose_two_right]
    have : (2 * k + 1) * (2 * k + 1 - 1) = 2 * (k * (2 * k + 1)) := by
      rw [Nat.add_sub_cancel]; ring
    rw [this]
    exact Nat.mul_div_cancel_left _ (by norm_num)
  refine ⟨k + c, Nat.le_add_right _ _, ?_⟩
  have h : 2 * k + 2 = 1 + (2 * k + 1) := by ring
  rw [h, hc, hch]
  ring

/-- Structure of the quotient for even `n ≥ 2`: there is `m` with `n ^ n = n + (n - 1) ^ 2 * m`,
`m ∣ n ^ m - n`, and `m = n * s` with `s = 1` only for `n = 2`. -/
lemma structure_thm (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    ∃ m s : ℕ, n ^ n = n + (n - 1) ^ 2 * m ∧ m = n * s ∧ (n = 2 → s = 1) ∧ (n ≠ 2 → 1 < s) ∧
      n ^ m ≡ n [MOD m] := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 2 := by
    obtain ⟨r, hr⟩ := he
    exact ⟨r - 1, by omega⟩
  obtain ⟨q, hkq, hq⟩ := key k
  set d := 2 * k + 1 with hd
  have hnd : 2 * k + 2 = d + 1 := by omega
  have hsub : 2 * k + 2 - 1 = d := by omega
  refine ⟨(2 * k + 2) * (1 + d * q), 1 + d * q, ?_, rfl, ?_, ?_, ?_⟩
  · rw [hsub]
    calc (2 * k + 2) ^ (2 * k + 2) = (2 * k + 2) ^ d * (2 * k + 2) := by rw [← pow_succ]
      _ = _ := by rw [hq]; ring
  · -- for `n = 2` the expansion reads `2 = 1 + 1 * (1 + q)`
    intro h2
    have hk : k = 0 := by omega
    subst hk
    norm_num [hd] at hq
    have hq0 : q = 0 := by omega
    simp [hq0]
  · intro h2
    have hk : 1 ≤ k := by omega
    have : 0 < d * q := Nat.mul_pos (by omega) (by omega)
    omega
  · -- `m - 1 = d * t`, hence `n ^ d - 1 ∣ n ^ (m - 1) - 1`
    set m := (2 * k + 2) * (1 + d * q) with hm
    set t := 1 + (2 * k + 2) * q with ht
    have hmt : m = d * t + 1 := by rw [hm, ht, hnd]; ring
    have hdvd : (2 * k + 2) ^ d - 1 ∣ (2 * k + 2) ^ (d * t) - 1 := by
      have := Nat.sub_dvd_pow_sub_pow ((2 * k + 2) ^ d) 1 t
      rwa [one_pow, ← pow_mul] at this
    have hs : 1 + d * q ∣ (2 * k + 2) ^ (d * t) - 1 := by
      refine dvd_trans ⟨d ^ 2, ?_⟩ hdvd
      rw [hq, Nat.add_sub_cancel_left, mul_comm]
    have hmul : m ∣ (2 * k + 2) ^ m - (2 * k + 2) := by
      have h1 : (2 * k + 2) ^ m - (2 * k + 2) = (2 * k + 2) * ((2 * k + 2) ^ (d * t) - 1) := by
        rw [Nat.mul_sub, mul_one, ← pow_succ', ← hmt]
      rw [h1, hm]
      exact Nat.mul_dvd_mul_left _ hs
    have hle : 2 * k + 2 ≤ (2 * k + 2) ^ m := by
      calc 2 * k + 2 = (2 * k + 2) ^ 1 := (pow_one _).symm
        _ ≤ (2 * k + 2) ^ m := Nat.pow_le_pow_right (by omega) (by omega)
    exact ((Nat.modEq_iff_dvd' hle).mpr hmul).symm

/-- The division in `a n` is exact for even `n ≥ 2`. -/
lemma exact_division (n : ℕ) (hn : 2 ≤ n) (he : Even n) : n ^ n = n + (n - 1) ^ 2 * a n := by
  obtain ⟨m, s, h, -⟩ := structure_thm n hn he
  have hpos : 0 < (n - 1) ^ 2 := pow_pos (by omega) 2
  have : a n = m := by
    unfold a
    rw [h, Nat.add_sub_cancel_left]
    exact Nat.mul_div_cancel_left _ hpos
  rw [this]; exact h

lemma a_eq_of (n m : ℕ) (hn : 2 ≤ n) (h : n ^ n = n + (n - 1) ^ 2 * m) : a n = m := by
  have hpos : 0 < (n - 1) ^ 2 := pow_pos (by omega) 2
  unfold a
  rw [h, Nat.add_sub_cancel_left]
  exact Nat.mul_div_cancel_left _ hpos

/-- For even `n ≥ 2`, `a n` is prime exactly when `n = 2`. -/
theorem prime_iff (n : ℕ) (hn : 2 ≤ n) (he : Even n) : (a n).Prime ↔ n = 2 := by
  obtain ⟨m, s, h, hms, h2, hs, -⟩ := structure_thm n hn he
  rw [a_eq_of n m hn h, hms]
  constructor
  · intro hp
    by_contra hne
    exact Nat.not_prime_mul (by omega) (by have := hs hne; omega) hp
  · intro hn2
    rw [h2 hn2, hn2]
    norm_num

/-- For every even `n ≥ 4`, `a n` is a weak Fermat pseudoprime to base `n`. -/
theorem weakFermatPsp_of_four_le (n : ℕ) (hn : 4 ≤ n) (he : Even n) :
    WeakFermatPsp n (a n) := by
  have hn2 : 2 ≤ n := by omega
  have hnp : ¬ (a n).Prime := fun hp => by
    have := (prime_iff n hn2 he).mp hp
    omega
  obtain ⟨m, s, h, hms, -, hs, hmod⟩ := structure_thm n hn2 he
  rw [a_eq_of n m hn2 h] at hnp ⊢
  refine ⟨?_, hnp, hmod⟩
  have hs' := hs (by omega)
  rw [hms]
  nlinarith

/-- **Rotondo's conjecture (natural number form).** For even `n ≥ 2` the number `(n-1)^2` divides
`n^n - n`, and `a n = (n^n - n)/(n-1)^2` is prime or a weak Fermat pseudoprime to base `n`. -/
theorem rotondo_conjecture_nat (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    (n - 1) ^ 2 ∣ n ^ n - n ∧ ((a n).Prime ∨ WeakFermatPsp n (a n)) := by
  refine ⟨⟨a n, ?_⟩, ?_⟩
  · have := exact_division n hn he
    omega
  · by_cases h2 : n = 2
    · exact Or.inl ((prime_iff n hn he).mpr h2)
    · refine Or.inr (weakFermatPsp_of_four_le n ?_ he)
      obtain ⟨r, hr⟩ := he
      omega

/-- **Rotondo's conjecture (OEIS A058128, TheoremDB P12749).** For every even `n ≥ 2` the rational
number `(n^n - n)/(n-1)^2` is a natural number `m`, and `m` is prime, or `m` is composite with
`n ^ m ≡ n (mod m)`. -/
theorem rotondo_conjecture (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    ∃ m : ℕ, (m : ℚ) = ((n : ℚ) ^ n - n) / ((n : ℚ) - 1) ^ 2 ∧
      (m.Prime ∨ (1 < m ∧ ¬ m.Prime ∧ n ^ m ≡ n [MOD m])) := by
  refine ⟨a n, ?_, (rotondo_conjecture_nat n hn he).2⟩
  have hex := exact_division n hn he
  have hn1 : ((n : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  have hcast : ((n : ℚ)) ^ n = n + ((n : ℚ) - 1) ^ 2 * (a n : ℚ) := by
    have h := congrArg (fun x : ℕ => (x : ℚ)) hex
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at h
    exact h
  rw [hcast, add_sub_cancel_left, mul_div_cancel_left₀ _ (pow_ne_zero 2 hn1)]

/-- The word "weak" is needed: for even `n ≥ 2`, `a n` is never a Fermat pseudoprime to base `n` in
the usual sense (Mathlib's `Nat.FermatPsp`, `a n ∣ n ^ (a n - 1) - 1`), because `n ∣ a n`. -/
theorem not_fermatPsp (n : ℕ) (hn : 2 ≤ n) (he : Even n) : ¬ Nat.FermatPsp (a n) n := by
  intro hpsp
  obtain ⟨m, s, h, hms, -⟩ := structure_thm n hn he
  have hm := a_eq_of n m hn h
  have hcop : Nat.Coprime (a n) n := Nat.coprime_of_fermatPsp hpsp (by omega)
  rw [hm, hms] at hcop
  have : n ∣ 1 := by
    have h1 : n ∣ Nat.gcd (n * s) n := Nat.dvd_gcd (Dvd.intro s rfl) dvd_rfl
    rwa [hcop] at h1
  have := Nat.le_of_dvd one_pos this
  omega

-- Sanity checks of the definitions on small values
example : a 2 = 2 := by decide
example : a 4 = 28 := by decide
example : a 6 = 1866 := by norm_num [a]
example : a 10 = 123456790 := by norm_num [a]

end P12749

#print axioms P12749.rotondo_conjecture
#print axioms P12749.rotondo_conjecture_nat
#print axioms P12749.prime_iff
#print axioms P12749.weakFermatPsp_of_four_le
#print axioms P12749.not_fermatPsp
