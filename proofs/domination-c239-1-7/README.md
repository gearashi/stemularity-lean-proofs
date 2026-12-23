# domination-c239-1-7

**Problem.** [P3834](https://theoremdb.org/statements/P3834)

**In short.** Domination number of C(239; 1, 7)

**Answer.** 49.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`Circulant239.dominationNumber_C239` in [`Circulant239.lean`](Circulant239.lean)

```lean
theorem dominationNumber_C239 : dominationNumber C239 = 49
```

## Definitions used in the statement

From [`Circulant239.lean`](Circulant239.lean), line 31:

```lean
/-- The domination number: the least size of a dominating set. -/
noncomputable def dominationNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, IsDominating G D ∧ D.card = k}
```

From [`Circulant239.lean`](Circulant239.lean), line 35:

```lean
/-- The graph on `ℤ/239ℤ` in which `x` is adjacent to `x ± 1` and `x ± 7`. -/
def C239 : SimpleGraph (ZMod 239) where
  Adj x y := y = x + 1 ∨ y = x - 1 ∨ y = x + 7 ∨ y = x - 7
  symm := by
    constructor
    rintro x y (h | h | h | h) <;> subst h <;> simp
  loopless := by
    constructor
    intro x h
    have h1 : (1 : ZMod 239) ≠ 0 := by decide
    have h7 : (7 : ZMod 239) ≠ 0 := by decide
    rcases h with h | h | h | h
    · exact h1 (by linear_combination -h)
    · exact h1 (by linear_combination h)
    · exact h7 (by linear_combination -h)
    · exact h7 (by linear_combination h)
```

From [`Circulant239.lean`](Circulant239.lean), line 27:

```lean
/-- `D` is a dominating set of `G`: every vertex is in `D` or adjacent to a vertex of `D`. -/
def IsDominating {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, G.Adj u v
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Circulant239
python3 scripts/check.py Circulant239
```
