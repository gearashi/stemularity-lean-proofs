# lyndon-superstring-8

**Problem.** [P2600](https://theoremdb.org/statements/P2600)

**In short.** Shortest binary word containing all 30 Lyndon words of length 8

**Answer.** 94 letters.

**Earlier and related work.** J. Shahbazian at TheoremDB.

## Main theorem

`Lyndon066.shortest_superstring_lyndon_eight` in [`Lyndon066.lean`](Lyndon066.lean)

```lean
theorem shortest_superstring_lyndon_eight :
    IsLeast {n | ∃ s : List Bool, s.length = n ∧
      ∀ w : List Bool, w.length = 8 → IsLyndon w → w <:+: s} 94
```

## Definitions used in the statement

From [`Lyndon066.lean`](Lyndon066.lean), line 30:

```lean
/-- A binary word is a Lyndon word if it is nonempty and strictly smaller, in the lexicographic
order with `false < true`, than each of its nontrivial cyclic rotations. -/
def IsLyndon (w : List Bool) : Prop :=
  w ≠ [] ∧ ∀ k < w.length, 0 < k → w < w.rotate k
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Lyndon066
python3 scripts/check.py Lyndon066
```
