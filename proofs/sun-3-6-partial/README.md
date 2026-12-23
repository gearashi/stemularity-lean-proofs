# sun-3-6-partial

**Problem.** Z.-H. Sun's Conjecture 3.6

**In short.** Two Apéry-like sums modulo p²

**What is proved.** The statement for all odd primes p < 200.

**This is a partial result.** It does not settle the whole problem.

**Earlier and related work.** General proof claimed by O. Babanskyy ([repository](https://github.com/aconsciousfractal/Sun-3-6-Supercongruence)).

## Main theorem

`Sun093.sun_conjecture_3_6_lt` in [`Sun093.lean`](Sun093.lean)

```lean
theorem sun_conjecture_3_6_lt (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hN : p < N) :
    S p (-32) = S p 64 ∧
    ((p % 8 = 5 ∨ p % 8 = 7) → S p 64 = 0) ∧
    (∀ x y : ℤ, (p : ℤ) = x ^ 2 + 2 * y ^ 2 →
      S p 64 = ((4 * x ^ 2 - 2 * p : ℤ) : ZMod (p ^ 2))) ∧
    ((p % 8 = 1 ∨ p % 8 = 3) → ∃ x y : ℤ, (p : ℤ) = x ^ 2 + 2 * y ^ 2)
```

## Definitions used in the statement

From [`Sun093.lean`](Sun093.lean), line 62:

```lean
/-- Bound of the computation. -/
def N : ℕ := 200
```

From [`Sun093.lean`](Sun093.lean), line 39:

```lean
/-- `∑_{n=0}^{p-1} C(2n,n) Q_n / m^n` in `ZMod (p^2)`. -/
def S (p : ℕ) (m : ℤ) : ZMod (p ^ 2) :=
  ∑ n ∈ range p, (((2 * n).choose n : ℕ) : ZMod (p ^ 2)) * (Q n : ZMod (p ^ 2)) *
    ((m : ZMod (p ^ 2))⁻¹) ^ n
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Sun093
python3 scripts/check.py Sun093
```
