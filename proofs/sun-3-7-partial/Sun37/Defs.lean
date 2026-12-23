module

public import Mathlib

@[expose] public section
/-!
# Zhi-Hong Sun's Conjecture 3.7: the exact statement

Source: Z.-H. Sun, *Supercongruences involving Apéry-like numbers and binomial coefficients*,
AIMS Mathematics 7(2) (2022), 2729–2781, Conjecture 3.7 (p. 2742), with the sequences of pp. 2729–2730:
  f_n = ∑_{k=0}^n C(n,k)^3,   a_n = ∑_{k=0}^n C(n,k)^2 C(2k,k),   Q_n = ∑_{k=0}^n C(n,k) (-8)^(n-k) f_k.
Conjecture 3.7: for every prime p ≠ 2, 5, both
  (-1)^((p-1)/2) ∑_{n=0}^{p-1} C(2n,n) a_n / 20^n   and   (-1)^((p-1)/2) ∑_{n=0}^{p-1} C(2n,n) Q_n / (-16)^n
are congruent modulo p² to 4x² - 2p if p ≡ 1, 9 (mod 20) and p = x² + 5y²,
to 2x² - 2p if p ≡ 3, 7 (mod 20) and 2p = x² + 5y², and to 0 if p ≡ 11, 13, 17, 19 (mod 20).

A congruence of p-integral rationals modulo p² is stated in `ZMod (p^2)`, where `20` and `-16` are
units for p ≠ 2, 5 (lemmas `twenty_mul_inv`, `neg_sixteen_mul_inv` in `Sun37.Lemmas`), so `⁻¹` is the
true inverse there.
-/
namespace Sun37
open Finset

def franel (n : ℕ) : ℤ := ∑ k ∈ range (n+1), ((n.choose k : ℕ) : ℤ) ^ 3
def aSeq (n : ℕ) : ℤ := ∑ k ∈ range (n+1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((2*k).choose k : ℕ) : ℤ)
def QSeq (n : ℕ) : ℤ := ∑ k ∈ range (n+1), ((n.choose k : ℕ) : ℤ) * (-8) ^ (n - k) * franel k

/-- the sign (-1)^((p-1)/2) -/
def eps (p : ℕ) : ZMod (p^2) := (-1) ^ ((p - 1) / 2)
/-- (-1)^((p-1)/2) ∑_{n<p} C(2n,n) a_n / 20^n, modulo p² -/
def SA (p : ℕ) : ZMod (p^2) :=
  eps p * ∑ n ∈ range p, (((2*n).choose n : ℕ) : ZMod (p^2)) * ((aSeq n : ℤ) : ZMod (p^2)) * ((20 : ZMod (p^2))⁻¹) ^ n
/-- (-1)^((p-1)/2) ∑_{n<p} C(2n,n) Q_n / (-16)^n, modulo p² -/
def SQ (p : ℕ) : ZMod (p^2) :=
  eps p * ∑ n ∈ range p, (((2*n).choose n : ℕ) : ZMod (p^2)) * ((QSeq n : ℤ) : ZMod (p^2)) * ((-16 : ZMod (p^2))⁻¹) ^ n

/-- Sun's Conjecture 3.7 at the prime p (all three cases, both sums). -/
def Sun37 (p : ℕ) : Prop :=
  ((p % 20 = 1 ∨ p % 20 = 9) → ∀ x y : ℤ, (p : ℤ) = x^2 + 5*y^2 →
      SA p = ((4*x^2 - 2*p : ℤ) : ZMod (p^2)) ∧ SQ p = ((4*x^2 - 2*p : ℤ) : ZMod (p^2))) ∧
  ((p % 20 = 3 ∨ p % 20 = 7) → ∀ x y : ℤ, 2*(p : ℤ) = x^2 + 5*y^2 →
      SA p = ((2*x^2 - 2*p : ℤ) : ZMod (p^2)) ∧ SQ p = ((2*x^2 - 2*p : ℤ) : ZMod (p^2))) ∧
  ((p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) → SA p = 0 ∧ SQ p = 0)

/-- The full conjecture. -/
def Conjecture37 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → Sun37 p

/-! Computable versions used only to evaluate the definitions in the kernel. -/
def binom (n k : ℕ) : ℕ := n.descFactorial k / k.factorial
theorem binom_eq (n k : ℕ) : binom n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm
def franelC (n : ℕ) : ℤ := ∑ k ∈ range (n+1), ((binom n k : ℕ) : ℤ) ^ 3
def aSeqC (n : ℕ) : ℤ := ∑ k ∈ range (n+1), ((binom n k : ℕ) : ℤ) ^ 2 * ((binom (2*k) k : ℕ) : ℤ)
theorem franelC_eq (n : ℕ) : franelC n = franel n := by simp [franelC, franel, binom_eq]
theorem aSeqC_eq (n : ℕ) : aSeqC n = aSeq n := by simp [aSeqC, aSeq, binom_eq]
end Sun37
