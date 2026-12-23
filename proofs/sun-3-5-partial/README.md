# sun-3-5-partial

**Problem.** Z.-H. Sun's Conjecture 3.5

**In short.** A congruence modulo p² for an Apéry-like sum

**What is proved.** The statement for all primes 3 < p < 200.

**This is a partial result.** It does not settle the whole problem.

**Earlier and related work.** General proof claimed by O. Babanskyy ([repository](https://github.com/aconsciousfractal/Sun-3-5-Supercongruence)).

## Main theorem

`Sun35.conjecture_3_5_lt` in [`Sun35/Small.lean`](Sun35/Small.lean)

```lean
theorem conjecture_3_5_lt (p : ℕ) (hp : p.Prime) (h3 : 3 < p) (h200 : p < 200) :
    (∀ x y : ℤ, (p : ℤ) = x ^ 2 + 3 * y ^ 2 →
      (-1 : ZMod (p ^ 2)) ^ ((p - 1) / 2) * S (p ^ 2) p = 4 * (x : ZMod (p ^ 2)) ^ 2 - 2 * (p : ZMod (p ^ 2))) ∧
    (p % 3 = 2 → (-1 : ZMod (p ^ 2)) ^ ((p - 1) / 2) * S (p ^ 2) p = 0)
```

## Definitions used in the statement

From [`Sun35/Main.lean`](Sun35/Main.lean), line 90:

```lean
/-- The sum of the conjecture in `ZMod q`. -/
noncomputable def S (q p : ℕ) : ZMod q :=
  ∑ n ∈ range p, (((2 * n).choose n * a n : ℕ) : ZMod q) * (54 : ZMod q)⁻¹ ^ n
```

From [`Sun35/Recurrence.lean`](Sun35/Recurrence.lean), line 19:

```lean
/-- Sun's sequence `a_n = ∑_{j=0}^n C(n,j)^2 C(2j,j)` (Z.-H. Sun, AIMS Math. 7 (2022), p. 2729). -/
def a (n : ℕ) : ℕ := ∑ j ∈ range (n + 1), (n.choose j) ^ 2 * (2 * j).choose j
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Sun35
python3 scripts/check.py Sun35
```
