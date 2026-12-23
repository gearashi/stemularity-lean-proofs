# kourovka-20-125

**Problem.** Kourovka Notebook 20.125 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Is there a non-abelian group with a Rota–Baxter operator that is surjective but not injective?

**Answer.** Yes; also two-generated and perfect examples.

**Earlier and related work.** W. van Doorn, E. Judin, P. Monticone and D. Morrison, [arXiv:2607.17477](https://arxiv.org/abs/2607.17477), Theorem 5.1, with their own [Lean proof](https://github.com/pitmonticone/Kourovka).

## Main theorems

`Kourovka20125.question_answered_yes` in [`RotaBaxter20125/PaperExample.lean`](RotaBaxter20125/PaperExample.lean)

```lean
theorem question_answered_yes : Question
```

`Kourovka20125.exists_two_generated` in [`RotaBaxter20125/FinitelyGenerated.lean`](RotaBaxter20125/FinitelyGenerated.lean)

```lean
theorem exists_two_generated :
    ∃ (G : Type) (_ : Group G) (s t : G) (B : G → G),
      Subgroup.closure {s, t} = ⊤ ∧ s * t ≠ t * s ∧
        IsRotaBaxter B ∧ Surjective B ∧ ¬ Injective B
```

`Kourovka20125.exists_perfect_centreless` in [`RotaBaxter20125/Perfect.lean`](RotaBaxter20125/Perfect.lean)

```lean
theorem exists_perfect_centreless :
    ∃ (G : Type) (_ : Group G) (B : G → G),
      Nontrivial G ∧ Countable G ∧ commutator G = ⊤ ∧ Subgroup.center G = ⊥ ∧
        IsRotaBaxter B ∧ Surjective B ∧ ¬ Injective B
```

## Definitions used in the statement

From [`RotaBaxter20125/Basic.lean`](RotaBaxter20125/Basic.lean), line 27:

```lean
/-- Problem 20.125, word for word. -/
def Question : Prop :=
  ∃ (G : Type) (_ : Group G) (B : G → G),
    (∃ a b : G, a * b ≠ b * a) ∧ IsRotaBaxter B ∧ Surjective B ∧ ¬ Injective B
```

From [`RotaBaxter20125/Basic.lean`](RotaBaxter20125/Basic.lean), line 23:

```lean
/-- The definition of Problem 20.124, with the product order used there. -/
def IsRotaBaxter {G : Type*} [Group G] (B : G → G) : Prop :=
  ∀ g h : G, B g * B h = B (g * B g * h * (B g)⁻¹)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build RotaBaxter20125
python3 scripts/check.py RotaBaxter20125
```
