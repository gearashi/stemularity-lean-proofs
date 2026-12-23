module

public import Sun35.Recurrence
public import Sun35.Lift

@[expose] public section

/-!
# Sun's Conjecture 3.5, the primes `p ≡ 2 (mod 3)`: from `p` to `p^2`

Z.-H. Sun, *Supercongruences involving Apéry-like numbers and binomial coefficients*,
AIMS Math. 7 (2022) 2729–2781, Conjecture 3.5 (p. 2742): for primes `p > 3`,

  `(-1)^((p-1)/2) ∑_{n=0}^{p-1} C(2n,n) a_n / 54^n ≡ 4x^2 - 2p (mod p^2)` if `p = x^2 + 3y^2`,
  `≡ 0 (mod p^2)` if `p ≡ 2 (mod 3)`,

with `a_n = ∑_k C(n,k)^2 C(2k,k)`.

Proved here, with no hypothesis: the sum vanishes modulo `p^2` whenever it vanishes modulo `p`,
for every prime `p > 5` (`lift_54`), and the case `p = 5` (`sum_five`). Together with Sun's
Theorem 3.5 (same paper, p. 2739: the sum vanishes modulo `p` for primes `p > 5`,
`p ≡ 2 (mod 3)`), taken as the hypothesis `sun_mod_p`, this gives the second line of the
conjecture (`conjecture_3_5_inert`). The first line (primes `p ≡ 1 (mod 3)`) is not proved here.
-/

open Polynomial Finset

namespace Sun35

/-- `v_n = C(2n,n) a_n`. -/
def va (n : ℕ) : ℤ := ((2 * n).choose n : ℤ) * a n

lemma va_rec : VRec 10 3 9 va := by
  intro N
  rcases N with _ | m
  · norm_num [va, a_one, a_zero]
  · have c1 : ((2 * (m + 2)).choose (m + 2) : ℤ) * ((m : ℤ) + 2) =
        2 * (2 * ((m : ℤ) + 1) + 1) * ((2 * (m + 1)).choose (m + 1) : ℤ) := by
      have h0 := Nat.succ_mul_centralBinom_succ (m + 1)
      simp only [Nat.centralBinom_eq_two_mul_choose] at h0
      have := congrArg (fun x : ℕ => (x : ℤ)) h0
      push_cast at this
      linarith
    have c2 : ((2 * (m + 1)).choose (m + 1) : ℤ) * ((m : ℤ) + 1) =
        2 * (2 * (m : ℤ) + 1) * ((2 * m).choose m : ℤ) := by
      have h0 := Nat.succ_mul_centralBinom_succ m
      simp only [Nat.centralBinom_eq_two_mul_choose] at h0
      have := congrArg (fun x : ℕ => (x : ℤ)) h0
      push_cast at this
      linarith
    have ra := a_rec m
    simp only [va, Nat.add_sub_cancel]
    push_cast
    linear_combination ((m : ℤ) + 2) ^ 2 * (a (m + 2) : ℤ) * c1
      + 2 * (2 * (m : ℤ) + 3) * ((2 * (m + 1)).choose (m + 1) : ℤ) * ra
      - 18 * (2 * (m : ℤ) + 3) * ((m : ℤ) + 1) * (a m : ℤ) * c2

lemma va_zero : va 0 = 1 := by simp [va, a_zero]

lemma prime_dvd_va (N : ℕ) (hp : (N + 1).Prime) : ((N : ℤ) + 1) ∣ va N := by
  have hN : 1 ≤ N := by have := hp.two_le; omega
  have h := Nat.Prime.dvd_choose hp (a := N) (b := 2 * N) (by omega) (by omega) (by omega)
  have h' : ((N + 1 : ℕ) : ℤ) ∣ ((2 * N).choose N : ℤ) := by exact_mod_cast h
  push_cast at h'
  exact h'.mul_right _

lemma le_five_of_dvd_900 {p : ℕ} (hp : p.Prime) (h : p ∣ 900) : p ≤ 5 := by
  have e : (900 : ℕ) = 2 ^ 2 * 3 ^ 2 * 5 ^ 2 := by norm_num
  rw [e] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)).trans (by norm_num)
    · exact (Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)).trans (by norm_num)
  · exact Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)

lemma le_three_of_dvd_54 {p : ℕ} (hp : p.Prime) (h : p ∣ 54) : p ≤ 3 := by
  have e : (54 : ℕ) = 2 * 3 ^ 3 := by norm_num
  rw [e] at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · exact (Nat.le_of_dvd (by norm_num) h).trans (by norm_num)
  · exact Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h)

lemma coprime_54 {p : ℕ} (hp : p.Prime) (h5 : 5 < p) : Nat.Coprime 54 p := by
  rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have := le_three_of_dvd_54 hp h
  omega

/-- The sum of the conjecture in `ZMod q`. -/
noncomputable def S (q p : ℕ) : ZMod q :=
  ∑ n ∈ range p, (((2 * n).choose n * a n : ℕ) : ZMod q) * (54 : ZMod q)⁻¹ ^ n

lemma eval_U_cast (q N : ℕ) (t0 : ℤ) :
    (((U va N).eval t0 : ℤ) : ZMod q) =
      ∑ n ∈ range (N + 1), (((2 * n).choose n * a n : ℕ) : ZMod q) * (t0 : ZMod q) ^ n := by
  simp [U, eval_finsetSum, va]

/-- For every prime `p > 5`: if Sun's sum vanishes modulo `p`, it vanishes modulo `p^2`.
(Babanskyy, aiXiv:2610.00155v3, Theorem 2.3 with (2.10).) -/
theorem lift_54 (p : ℕ) [hp : Fact p.Prime] (h5 : 5 < p) (h : S p p = 0) : S (p ^ 2) p = 0 := by
  obtain ⟨N, rfl⟩ : ∃ N, p = N + 1 := ⟨p - 1, by omega⟩
  have hpr := hp.out
  have hcop2 : Nat.Coprime 54 ((N + 1) ^ 2) := (coprime_54 hpr h5).pow_right 2
  have hmul : (54 : ZMod ((N + 1) ^ 2)) * (54 : ZMod ((N + 1) ^ 2))⁻¹ = 1 := by
    exact_mod_cast ZMod.coe_mul_inv_eq_one 54 hcop2
  set x : ZMod ((N + 1) ^ 2) := (54 : ZMod ((N + 1) ^ 2))⁻¹ with hx
  set t0 : ℤ := (x.val : ℤ) with ht0
  have hq : (t0 : ZMod ((N + 1) ^ 2)) = x := by simp [ht0]
  have hp' : (t0 : ZMod (N + 1)) = (54 : ZMod (N + 1))⁻¹ := by
    have hd : (N + 1) ∣ (N + 1) ^ 2 := dvd_pow_self _ two_ne_zero
    have e1 : (t0 : ZMod (N + 1)) = ZMod.castHom hd (ZMod (N + 1)) x := by
      rw [ZMod.castHom_apply, ht0, Int.cast_natCast, ZMod.natCast_val]
    have e2 : (54 : ZMod (N + 1)) * ZMod.castHom hd (ZMod (N + 1)) x = 1 := by
      have := congrArg (ZMod.castHom hd (ZMod (N + 1))) hmul
      rw [map_mul, map_one, map_ofNat] at this
      exact this
    rw [e1]; exact eq_inv_of_mul_eq_one_right e2
  have hcastz : ∀ (q : ℕ) (z : ℤ), (z : ZMod q) = 0 ↔ (q : ℤ) ∣ z :=
    fun q z => ZMod.intCast_zmod_eq_zero_iff_dvd z q
  have hU : ((N : ℤ) + 1) ∣ (U va N).eval t0 := by
    have := (hcastz (N + 1) ((U va N).eval t0)).mp (by rw [eval_U_cast, hp']; exact h)
    simpa using this
  have hD : ¬ ((N : ℤ) + 1) ∣ t0 * (Dp (10 : ℤ) 9).eval t0 := by
    intro hdiv
    have h0 : ((t0 * (Dp (10 : ℤ) 9).eval t0 : ℤ) : ZMod (N + 1)) = 0 :=
      (hcastz (N + 1) _).mpr (by simpa using hdiv)
    have h54 : (54 : ZMod (N + 1)) ≠ 0 := by
      intro h'
      have : ((54 : ℕ) : ZMod (N + 1)) = 0 := by exact_mod_cast h'
      rw [ZMod.natCast_eq_zero_iff] at this
      have := le_three_of_dvd_54 hpr this
      omega
    set u : ZMod (N + 1) := (54 : ZMod (N + 1))⁻¹
    have hu : (54 : ZMod (N + 1)) * u = 1 := mul_inv_cancel₀ h54
    simp only [Dp, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_pow, eval_one,
      Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_one, Int.cast_ofNat,
      hp'] at h0
    have h900 : (900 : ZMod (N + 1)) = 0 := by
      linear_combination (54 : ZMod (N + 1)) ^ 3 * h0
        - (144 * (54 * u) ^ 2 - 2016 * (54 * u) + 900) * hu
    have : ((900 : ℕ) : ZMod (N + 1)) = 0 := by exact_mod_cast h900
    rw [ZMod.natCast_eq_zero_iff] at this
    have := le_five_of_dvd_900 hpr this
    omega
  have key := lift (10 : ℤ) 3 9 va va_rec va_zero N hpr (by omega) (prime_dvd_va N hpr) t0 hD hU
  have : (((U va N).eval t0 : ℤ) : ZMod ((N + 1) ^ 2)) = 0 :=
    (hcastz _ _).mpr (by push_cast; exact key)
  rw [eval_U_cast, hq] at this
  exact this

/-- The prime `5`, by direct computation (the parameter `1/54` is singular there). -/
theorem sum_five : S 25 5 = 0 := by
  have hinv : (54 : ZMod 25)⁻¹ = 19 := by
    rw [ZMod.inv_eq_of_mul_eq_one]; decide
  simp only [S, sum_range_succ, sum_range_zero, hinv]
  decide +kernel

/-- Second line of Sun's Conjecture 3.5, given Sun's Theorem 3.5 (modulo `p`, for `p > 5`):
for every prime `p > 3` with `p ≡ 2 (mod 3)`,
`(-1)^((p-1)/2) ∑_{n<p} C(2n,n) a_n / 54^n ≡ 0 (mod p^2)`. -/
theorem conjecture_3_5_inert
    (sun_mod_p : ∀ p : ℕ, p.Prime → 5 < p → p % 3 = 2 → S p p = 0)
    (p : ℕ) [hp : Fact p.Prime] (h3 : 3 < p) (h2 : p % 3 = 2) :
    (-1 : ZMod (p ^ 2)) ^ ((p - 1) / 2) * S (p ^ 2) p = 0 := by
  rcases Nat.lt_or_ge 5 p with h5 | h5
  · rw [lift_54 p h5 (sun_mod_p p hp.out h5 h2), mul_zero]
  · have : p = 5 := by
      interval_cases p
      · exact absurd hp.out (by norm_num)
      · rfl
    subst this
    rw [show (5 : ℕ) ^ 2 = 25 by norm_num, sum_five, mul_zero]

end Sun35
