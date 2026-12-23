# domination-c241-1-8

**Problem.** [P3836](https://theoremdb.org/statements/P3836)

**In short.** Domination number of C(241; 1, 8)

**Answer.** 50.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`Circulant241.dominationNumber_eq` in [`Circulant241.lean`](Circulant241.lean)

```lean
theorem dominationNumber_eq : dominationNumber G = 50
```

## Definitions used in the statement

From [`Circulant241.lean`](Circulant241.lean), line 72:

```lean
/-- The domination number: the least size of a dominating set. -/
noncomputable def dominationNumber {V : Type*} (H : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, IsDominating H D ∧ D.card = k}
```

From [`Circulant241.lean`](Circulant241.lean), line 31:

```lean
/-- Vertices of `ℤ/241ℤ`, with `x` adjacent to `x ± 1` and `x ± 8`. -/
def G : SimpleGraph (ZMod 241) where
  Adj x y := y = x + 1 ∨ y = x - 1 ∨ y = x + 8 ∨ y = x - 8
  symm := ⟨by
    rintro x y (h | h | h | h) <;> subst h <;> simp⟩
  loopless := ⟨by
    intro x h
    have h' : (0 : ZMod 241) = 1 ∨ (0 : ZMod 241) = -1 ∨ (0 : ZMod 241) = 8 ∨
        (0 : ZMod 241) = -8 := by
      rcases h with h | h | h | h
      · left; linear_combination h
      · right; left; linear_combination h
      · right; right; left; linear_combination h
      · right; right; right; linear_combination h
    revert h'
    decide⟩
```

From [`Circulant241.lean`](Circulant241.lean), line 68:

```lean
/-- `D` dominates `H`: every vertex is in `D` or adjacent to a member of `D`. -/
def IsDominating {V : Type*} (H : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ u ∈ D, H.Adj v u
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Circulant241
python3 scripts/check.py Circulant241
```
