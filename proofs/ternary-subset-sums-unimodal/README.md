# ternary-subset-sums-unimodal

**Problem.** [P2448](https://theoremdb.org/statements/P2448)

**In short.** Is ∏ (1 + xᵏ + x²ᵏ), k ≤ n, unimodal for large n?

**Answer.** Yes, exactly for n not in {2, 4, 6, 8, 9, 10}.

**Earlier and related work.** Related earlier work: G. Almkvist, [J. Number Theory 32 (1989)](https://doi.org/10.1016/0022-314X(89)90096-6).

## Main theorem

`Ternary095.unimodal_iff` in [`Ternary095/Main.lean`](Ternary095/Main.lean)

```lean
theorem unimodal_iff (n : ℕ) :
    UnimodalCoeffs (∏ k ∈ Finset.Icc 1 n, (1 + X ^ k + X ^ (2 * k)))
      ↔ n ∉ ({2, 4, 6, 8, 9, 10} : Finset ℕ)
```

## Definitions used in the statement

From [`Ternary095/Defs.lean`](Ternary095/Defs.lean), line 27:

```lean
/-- The coefficient sequence of a polynomial, from degree `0` to the degree of the polynomial,
is unimodal. -/
def UnimodalCoeffs (p : ℕ[X]) : Prop := UnimodalUpTo p.coeff p.natDegree
```

From [`Ternary095/Defs.lean`](Ternary095/Defs.lean), line 22:

```lean
/-- The finite sequence `a 0, a 1, ..., a d` is unimodal: it weakly increases up to some
index `m` and weakly decreases afterwards. -/
def UnimodalUpTo (a : ℕ → ℕ) (d : ℕ) : Prop :=
  ∃ m ≤ d, (∀ i < m, a i ≤ a (i + 1)) ∧ (∀ i, m ≤ i → i < d → a (i + 1) ≤ a i)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Ternary095
python3 scripts/check.py Ternary095
```
