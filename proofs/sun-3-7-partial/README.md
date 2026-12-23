# sun-3-7-partial

**Problem.** Z.-H. Sun's Conjecture 3.7

**In short.** Two Apéry-like sums modulo p² at discriminant −20

**What is proved.** The statement for all primes p < 200 except 2 and 5.

**This is a partial result.** It does not settle the whole problem.

**Earlier and related work.** General proof claimed by O. Babanskyy ([repository](https://github.com/aconsciousfractal/Sun-3-7-Supercongruence)).

## Main theorem

`Sun37.sun37_lt` in [`Sun37/Main.lean`](Sun37/Main.lean)

```lean
theorem sun37_lt (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h5 : p ≠ 5) (hB : p < 200) : Sun37 p
```

## Definitions used in the statement

From [`Sun37/Defs.lean`](Sun37/Defs.lean), line 38:

```lean
/-- Sun's Conjecture 3.7 at the prime p (all three cases, both sums). -/
def Sun37 (p : ℕ) : Prop :=
  ((p % 20 = 1 ∨ p % 20 = 9) → ∀ x y : ℤ, (p : ℤ) = x^2 + 5*y^2 →
      SA p = ((4*x^2 - 2*p : ℤ) : ZMod (p^2)) ∧ SQ p = ((4*x^2 - 2*p : ℤ) : ZMod (p^2))) ∧
  ((p % 20 = 3 ∨ p % 20 = 7) → ∀ x y : ℤ, 2*(p : ℤ) = x^2 + 5*y^2 →
      SA p = ((2*x^2 - 2*p : ℤ) : ZMod (p^2)) ∧ SQ p = ((2*x^2 - 2*p : ℤ) : ZMod (p^2))) ∧
  ((p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19) → SA p = 0 ∧ SQ p = 0)
```

From [`Sun37/Defs.lean`](Sun37/Defs.lean), line 31:

```lean
/-- (-1)^((p-1)/2) ∑_{n<p} C(2n,n) a_n / 20^n, modulo p² -/
def SA (p : ℕ) : ZMod (p^2) :=
  eps p * ∑ n ∈ range p, (((2*n).choose n : ℕ) : ZMod (p^2)) * ((aSeq n : ℤ) : ZMod (p^2)) * ((20 : ZMod (p^2))⁻¹) ^ n
```

From [`Sun37/Defs.lean`](Sun37/Defs.lean), line 34:

```lean
/-- (-1)^((p-1)/2) ∑_{n<p} C(2n,n) Q_n / (-16)^n, modulo p² -/
def SQ (p : ℕ) : ZMod (p^2) :=
  eps p * ∑ n ∈ range p, (((2*n).choose n : ℕ) : ZMod (p^2)) * ((QSeq n : ℤ) : ZMod (p^2)) * ((-16 : ZMod (p^2))⁻¹) ^ n
```

From [`Sun37/Defs.lean`](Sun37/Defs.lean), line 29:

```lean
/-- the sign (-1)^((p-1)/2) -/
def eps (p : ℕ) : ZMod (p^2) := (-1) ^ ((p - 1) / 2)
```

From [`Sun37/Defs.lean`](Sun37/Defs.lean), line 25:

```lean
def aSeq (n : ℕ) : ℤ := ∑ k ∈ range (n+1), ((n.choose k : ℕ) : ℤ) ^ 2 * (((2*k).choose k : ℕ) : ℤ)
```

From [`Sun37/Defs.lean`](Sun37/Defs.lean), line 26:

```lean
def QSeq (n : ℕ) : ℤ := ∑ k ∈ range (n+1), ((n.choose k : ℕ) : ℤ) * (-8) ^ (n - k) * franel k
```

From [`Sun37/Defs.lean`](Sun37/Defs.lean), line 24:

```lean
def franel (n : ℕ) : ℤ := ∑ k ∈ range (n+1), ((n.choose k : ℕ) : ℤ) ^ 3
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Sun37
python3 scripts/check.py Sun37
```
