# kourovka-8-75

**Problem.** Kourovka Notebook 8.75 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** In a finite primitive permutation group, is there for any two different points a fixed-point-free element taking the first to the second?

**Answer.** No, not always (the group ³D₄(2) in degree 4,064,256).

**Earlier and related work.** P. Müller, [arXiv:2304.08459](https://arxiv.org/abs/2304.08459).

## Main theorem

`Derangement875.kourovka_8_75_negative` in [`Derangement875/Main.lean`](Derangement875/Main.lean)

```lean
theorem kourovka_8_75_negative : ¬ Question875
```

## Definitions used in the statement

From [`Derangement875/Group.lean`](Derangement875/Group.lean), line 179:

```lean
/-- Kourovka Notebook 8.75, asked by J. G. Thompson: for every finite primitive permutation group
`G` on `Ω` and any two different points `α, β` there is `g` in `G` that sends `α` to `β` and
fixes no point. -/
def Question875 : Prop :=
  ∀ (Ω : Type) [Finite Ω] (G : Subgroup (Equiv.Perm Ω)), MulAction.IsPreprimitive G Ω →
    ∀ α β : Ω, α ≠ β → ∃ g : G, g • α = β ∧ ∀ ω : Ω, g • ω ≠ ω
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Derangement875
python3 scripts/check.py Derangement875
```
