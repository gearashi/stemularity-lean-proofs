# oeis-a058128

**Problem.** [OEIS A058128](https://oeis.org/A058128)

**In short.** For even n, is (nⁿ − n)/(n − 1)² always a prime or a weak Fermat pseudoprime to base n (D. Rotondo)?

**Answer.** Yes.

**Earlier and related work.** Also [TheoremDB P12749](https://theoremdb.org/statements/P12749).

## Main theorem

`P12749.rotondo_conjecture` in [`P12749.lean`](P12749.lean)

```lean
theorem rotondo_conjecture (n : ℕ) (hn : 2 ≤ n) (he : Even n) :
    ∃ m : ℕ, (m : ℚ) = ((n : ℚ) ^ n - n) / ((n : ℚ) - 1) ^ 2 ∧
      (m.Prime ∨ (1 < m ∧ ¬ m.Prime ∧ n ^ m ≡ n [MOD m]))
```

The statement uses only Mathlib's own definitions.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build P12749
python3 scripts/check.py P12749
```
