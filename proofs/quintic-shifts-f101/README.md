# quintic-shifts-f101

**Problem.** [P2662](https://theoremdb.org/statements/P2662)

**In short.** Most constants c for which x⁵ + ax² + bx + c is irreducible over F₁₀₁

**Answer.** 29.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`Quintic056.max_N_eq_29` in [`Quintic056/Main.lean`](Quintic056/Main.lean)

```lean
theorem max_N_eq_29 :
    IsGreatest {n : ℕ | ∃ a b : F, a ≠ 0 ∧ b ≠ 0 ∧ N a b = n} 29
```

## Definitions used in the statement

From [`Quintic056/Main.lean`](Quintic056/Main.lean), line 19:

```lean
abbrev F := ZMod 101
```

From [`Quintic056/Main.lean`](Quintic056/Main.lean), line 24:

```lean
/-- `N a b` = number of constants `c` with `x^5 + a x^2 + b x + c` irreducible over F_101. -/
noncomputable def N (a b : F) : ℕ := by
  classical
  exact (Finset.univ.filter fun c : F => Irreducible (quint a b c)).card
```

From [`Quintic056/Basic.lean`](Quintic056/Basic.lean), line 22:

```lean
/-- The quintic `x^5 + a x^2 + b x + c`. -/
noncomputable def quint (a b c : K) : K[X] := X ^ 5 + C a * X ^ 2 + C b * X + C c
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Quintic056
python3 scripts/check.py Quintic056
```
