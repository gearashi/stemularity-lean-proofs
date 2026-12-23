# kourovka-19-20

**Problem.** Kourovka Notebook 19.20 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** If a finite group has as many endomorphisms as partial isomorphisms, must it be abelian?

**Answer.** No (a group of order 512).

**Earlier and related work.** K. Muliarchyk (preprint, 2026); the example here was found separately and has the same order.

## Main theorem

`Kourovka1920.kourovka_19_20` in [`Kourovka1920.lean`](Kourovka1920.lean)

```lean
theorem kourovka_19_20 : ¬ EndPartialIsoCountImpliesAbelian
```

## Definitions used in the statement

From [`Kourovka1920.lean`](Kourovka1920.lean), line 42:

```lean
/-- The statement that the question asks about: equal counts force the group to be abelian. -/
def EndPartialIsoCountImpliesAbelian : Prop :=
  ∀ (G : Type) [Group G] [Finite G],
    Nat.card (G →* G) = Nat.card (Σ H : Subgroup G, Σ K : Subgroup G, (H ≃* K)) →
      ∀ x y : G, x * y = y * x
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka1920
python3 scripts/check.py Kourovka1920
```
