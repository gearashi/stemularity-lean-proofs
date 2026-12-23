# kourovka-21-99

**Problem.** Kourovka Notebook 21.99 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** In a finite transitive group, can all elements taking one point to another fix exactly one point?

**Answer.** Yes, so the conjecture is false (degree 23,437,500).

**Earlier and related work.** K. Muliarchyk (preprint, 2026). [alunik/kourovka-lean](https://github.com/alunik/kourovka-lean) has a separate Lean proof with a different group.

## Main theorem

`K2199.kourovka_21_99` in [`K2199/Main.lean`](K2199/Main.lean)

```lean
theorem kourovka_21_99 : ¬ MullerConjecture
```

## Definitions used in the statement

From [`K2199/Main.lean`](K2199/Main.lean), line 462:

```lean
/-- The conjecture of Kourovka Notebook 21.99, word for word: if `G` is a transitive permutation
group on a finite set `Ω`, then for any distinct `α, β` in `Ω` there is an element `g ∈ G` with
`α g = β` whose number of fixed points is different from 1. -/
def MullerConjecture : Prop :=
  ∀ (Ω : Type) [Finite Ω] (G : Subgroup (Equiv.Perm Ω)), MulAction.IsPretransitive G Ω →
    ∀ α β : Ω, α ≠ β → ∃ g ∈ G, g α = β ∧ {ω : Ω | g ω = ω}.ncard ≠ 1
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build K2199
python3 scripts/check.py K2199
```
