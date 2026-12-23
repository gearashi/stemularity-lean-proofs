module

public import Sun37.Tables

@[expose] public section
/-! General lemmas: the inverses in `ZMod (p^2)` are true inverses, the definitions agree with the tables,
and each case of the statement follows from finitely many kernel computations. -/
namespace Sun37
open Finset

theorem coprime_of_prime {p c : ℕ} (hp : p.Prime) (h : ¬ p ∣ c) : Nat.Coprime c (p^2) :=
  Nat.Coprime.pow_right 2 ((Nat.Prime.coprime_iff_not_dvd hp).2 h).symm

theorem not_dvd_20 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) : ¬ p ∣ 20 := by
  intro h
  have hle : p ≤ 20 := Nat.le_of_dvd (by norm_num) h
  interval_cases p <;> simp_all (config := {decide := true})

theorem not_dvd_16 {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) : ¬ p ∣ 16 := by
  intro h
  have hle : p ≤ 16 := Nat.le_of_dvd (by norm_num) h
  interval_cases p <;> simp_all (config := {decide := true})

/-- `20` is a unit modulo p² and `⁻¹` is its true inverse. -/
theorem twenty_mul_inv {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) :
    (20 : ZMod (p^2)) * (20 : ZMod (p^2))⁻¹ = 1 := by
  have := ZMod.coe_mul_inv_eq_one 20 (coprime_of_prime hp (not_dvd_20 hp h2 h5))
  simpa using this

/-- `-16` is a unit modulo p² and `⁻¹` is its true inverse. -/
theorem neg_sixteen_mul_inv {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (-16 : ZMod (p^2)) * (-16 : ZMod (p^2))⁻¹ = 1 := by
  have h16 : IsUnit (16 : ZMod (p^2)) := by
    have := ZMod.coe_mul_inv_eq_one 16 (coprime_of_prime hp (not_dvd_16 hp h2))
    exact IsUnit.of_mul_eq_one _ (by simpa using this)
  exact ZMod.mul_inv_of_unit _ h16.neg

theorem inv_eq_of_mul {m : ℕ} {u w : ZMod m} (h : u * w = 1) : u⁻¹ = w := by
  have hu : IsUnit u := IsUnit.of_mul_eq_one _ h
  calc u⁻¹ = u⁻¹ * (u * w) := by rw [h, mul_one]
    _ = (u⁻¹ * u) * w := by ring
    _ = w := by rw [ZMod.inv_mul_of_unit u hu, one_mul]

theorem aSeq_tab {n : ℕ} (hn : n < B) : aSeq n = tabA.getD n 0 := by
  rw [← aSeqC_eq]; exact tabA_check n hn

theorem QSeq_tab {n : ℕ} (hn : n < B) : QSeq n = tabQ.getD n 0 := by
  rw [← tabQ_check n hn, QSeq]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' : k < B := by simp at hk; omega
  rw [binom_eq, ← franelC_eq, tabF_check k hk']

theorem SA_eq (p : ℕ) (hB : p ≤ B) (w : ZMod (p^2)) (hw : (20 : ZMod (p^2)) * w = 1) :
    SA p = eps p * ∑ n ∈ range p, (binom (2*n) n : ZMod (p^2)) * (tabA.getD n 0 : ZMod (p^2)) * w ^ n := by
  rw [SA, inv_eq_of_mul hw]
  congr 1
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have : n < B := by simp at hn; omega
  rw [binom_eq, aSeq_tab this]

theorem SQ_eq (p : ℕ) (hB : p ≤ B) (w : ZMod (p^2)) (hw : (-16 : ZMod (p^2)) * w = 1) :
    SQ p = eps p * ∑ n ∈ range p, (binom (2*n) n : ZMod (p^2)) * (tabQ.getD n 0 : ZMod (p^2)) * w ^ n := by
  rw [SQ, inv_eq_of_mul hw]
  congr 1
  refine Finset.sum_congr rfl (fun n hn => ?_)
  have : n < B := by simp at hn; omega
  rw [binom_eq, QSeq_tab this]

/-- every representation N = x² + 5y² has |x|, |y| ≤ N, so a bounded check covers all of them -/
theorem rep_univ {m : ℕ} (N : ℕ) (c d : ℤ) (v : ZMod m)
    (H : ∀ a < N+1, ∀ b < N+1, a^2 + 5*b^2 = N → (((c*(a:ℤ)^2 - d : ℤ)) : ZMod m) = v) :
    ∀ x y : ℤ, (N : ℤ) = x^2 + 5*y^2 → ((c*x^2 - d : ℤ) : ZMod m) = v := by
  intro x y h
  have hx : x^2 = ((x.natAbs : ℕ) : ℤ)^2 := (Int.natAbs_sq x).symm
  have hy : y^2 = ((y.natAbs : ℕ) : ℤ)^2 := (Int.natAbs_sq y).symm
  have hN : x.natAbs^2 + 5*y.natAbs^2 = N := by
    have : ((x.natAbs^2 + 5*y.natAbs^2 : ℕ) : ℤ) = (N : ℤ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq, Nat.cast_ofNat]; exact h.symm
    exact_mod_cast this
  have ha : x.natAbs < N+1 := by
    have : x.natAbs ≤ x.natAbs^2 := Nat.le_self_pow (by norm_num) _
    omega
  have hb : y.natAbs < N+1 := by
    have : y.natAbs ≤ y.natAbs^2 := Nat.le_self_pow (by norm_num) _
    omega
  rw [hx]; exact H _ ha _ hb hN

theorem sun37_case1 (p : ℕ) (hB : p ≤ B) (hc : p % 20 = 1 ∨ p % 20 = 9) (v w20 w16 : ZMod (p^2))
    (h20 : (20 : ZMod (p^2)) * w20 = 1) (h16 : (-16 : ZMod (p^2)) * w16 = 1)
    (hA : eps p * (∑ n ∈ range p, (binom (2*n) n : ZMod (p^2)) * (tabA.getD n 0 : ZMod (p^2)) * w20 ^ n) = v)
    (hQ : eps p * (∑ n ∈ range p, (binom (2*n) n : ZMod (p^2)) * (tabQ.getD n 0 : ZMod (p^2)) * w16 ^ n) = v)
    (hr : ∀ a < p+1, ∀ b < p+1, a^2 + 5*b^2 = p → (((4*(a:ℤ)^2 - 2*p : ℤ)) : ZMod (p^2)) = v) :
    Sun37 p := by
  refine ⟨fun _ x y h => ?_, fun h => ?_, fun h => ?_⟩
  · have := rep_univ p 4 (2*p) v hr x y h
    rw [SA_eq p hB w20 h20, SQ_eq p hB w16 h16, hA, hQ, this]; exact ⟨rfl, rfl⟩
  · omega
  · omega

theorem sun37_case2 (p : ℕ) (hB : p ≤ B) (hc : p % 20 = 3 ∨ p % 20 = 7) (v w20 w16 : ZMod (p^2))
    (h20 : (20 : ZMod (p^2)) * w20 = 1) (h16 : (-16 : ZMod (p^2)) * w16 = 1)
    (hA : eps p * (∑ n ∈ range p, (binom (2*n) n : ZMod (p^2)) * (tabA.getD n 0 : ZMod (p^2)) * w20 ^ n) = v)
    (hQ : eps p * (∑ n ∈ range p, (binom (2*n) n : ZMod (p^2)) * (tabQ.getD n 0 : ZMod (p^2)) * w16 ^ n) = v)
    (hr : ∀ a < 2*p+1, ∀ b < 2*p+1, a^2 + 5*b^2 = 2*p → (((2*(a:ℤ)^2 - 2*p : ℤ)) : ZMod (p^2)) = v) :
    Sun37 p := by
  refine ⟨fun h => ?_, fun _ x y h => ?_, fun h => ?_⟩
  · omega
  · have := rep_univ (2*p) 2 (2*p) v (by simpa using hr) x y (by push_cast; exact h)
    rw [SA_eq p hB w20 h20, SQ_eq p hB w16 h16, hA, hQ, this]; exact ⟨rfl, rfl⟩
  · omega

theorem sun37_case3 (p : ℕ) (hB : p ≤ B) (hc : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19)
    (w20 w16 : ZMod (p^2))
    (h20 : (20 : ZMod (p^2)) * w20 = 1) (h16 : (-16 : ZMod (p^2)) * w16 = 1)
    (hA : eps p * (∑ n ∈ range p, (binom (2*n) n : ZMod (p^2)) * (tabA.getD n 0 : ZMod (p^2)) * w20 ^ n) = 0)
    (hQ : eps p * (∑ n ∈ range p, (binom (2*n) n : ZMod (p^2)) * (tabQ.getD n 0 : ZMod (p^2)) * w16 ^ n) = 0) :
    Sun37 p := by
  refine ⟨fun h => ?_, fun h => ?_, fun _ => ?_⟩
  · omega
  · omega
  · rw [SA_eq p hB w20 h20, SQ_eq p hB w16 h16, hA, hQ]; exact ⟨rfl, rfl⟩
end Sun37
