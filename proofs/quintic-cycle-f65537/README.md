# quintic-cycle-f65537

**Problem.** [P3638](https://theoremdb.org/statements/P3638)

**In short.** Longest cycle of x ↦ x⁵ + b on F₆₅₅₃₇

**Answer.** 65,537 (b = 7460).

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`Quintic055.longest_cycle` in [`Quintic055.lean`](Quintic055.lean)

```lean
theorem longest_cycle :
    IsGreatest {n : ℕ | ∃ b : F, n ∈ (perm b).partition.parts} 65537
```

## Definitions used in the statement

From [`Quintic055.lean`](Quintic055.lean), line 26:

```lean
/-- The field `F_65537`. -/
abbrev F : Type := ZMod 65537
```

From [`Quintic055.lean`](Quintic055.lean), line 49:

```lean
/-- `f_b` as a permutation of the field. -/
noncomputable def perm (b : F) : Equiv.Perm F := Equiv.ofBijective (f b) (f_bijective b)
```

From [`Quintic055.lean`](Quintic055.lean), line 29:

```lean
/-- The map `x ↦ x ^ 5 + b`. -/
def f (b x : F) : F := x ^ 5 + b
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Quintic055
python3 scripts/check.py Quintic055
```
