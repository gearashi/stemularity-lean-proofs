# ternary-partition-polynomial

**Problem.** Ballantine–Beck–Feigon–Maurischat conjecture

**In short.** Is the ternary partition polynomial at 1 given by 3 to the power v₃(n!)?

**Answer.** Yes.

**Earlier and related work.** E. Chen, K. Ono and J. Zhang, [arXiv:2605.21718](https://arxiv.org/abs/2605.21718), with [AxiomMath's Lean proof](https://github.com/AxiomMath/PartitionPolynomial).

## Main theorem

`Ternary080.theoremDB_P11100` in [`Ternary080/Main.lean`](Ternary080/Main.lean)

```lean
theorem theoremDB_P11100 (n : ℕ) :
    s (3 * n) = s (3 * n + 1) ∧ s (3 * n + 1) = s (3 * n + 2) ∧
      s (3 * n + 2) = 3 ^ padicValNat 3 (3 * n).factorial
```

## Definitions used in the statement

From [`Ternary080/Main.lean`](Ternary080/Main.lean), line 384:

```lean
/-- `s(n) = num(n, -1)`. -/
noncomputable def s (n : ℕ) : ℚ := (num n).eval (-1)
```

From [`Ternary080/Main.lean`](Ternary080/Main.lean), line 377:

```lean
/-- `num(n, x) = G(n, x)⁻¹ ∑_{λ ∈ T(n)} h_λ(x)`. -/
noncomputable def num (n : ℕ) : ℚ[X] := (∑ p ∈ ternary n, h ℚ p) / G n
```

From [`Ternary080/Main.lean`](Ternary080/Main.lean), line 34:

```lean
/-- The finite set `T(n)`. -/
noncomputable def ternary (n : ℕ) : Finset n.Partition := univ.filter IsTernary
```

From [`Ternary080/Main.lean`](Ternary080/Main.lean), line 37:

```lean
/-- `h_λ(x) = ∏_{k ≥ 0} (1 + x^(3^k)) ^ (⌊n/3^k⌋ - m_λ(3^k))`, a product over all `k : ℕ`. -/
noncomputable def h (R : Type*) [CommRing R] {n : ℕ} (p : n.Partition) : R[X] :=
  ∏ᶠ k : ℕ, (1 + X ^ 3 ^ k) ^ (n / 3 ^ k - p.parts.count (3 ^ k))
```

From [`Ternary080/Main.lean`](Ternary080/Main.lean), line 372:

```lean
/-- `G(n, x)`: the monic greatest common divisor of the `h_λ`, `λ ∈ T(n)`. -/
noncomputable def G (n : ℕ) : ℚ[X] := (existsUnique_gcd n).choose
```

From [`Ternary080/Main.lean`](Ternary080/Main.lean), line 30:

```lean
/-- `λ` is a ternary partition: every part is a power of `3` (with `3^0 = 1` allowed). -/
def IsTernary {n : ℕ} (p : n.Partition) : Prop := ∀ i ∈ p.parts, ∃ k : ℕ, i = 3 ^ k
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Ternary080
python3 scripts/check.py Ternary080
```
