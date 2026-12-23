# kourovka-21-18

**Problem.** Kourovka Notebook 21.18 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** If a finite group is a product A₁A₂A₃ with unique factorization, does |A₂| divide the order of the subgroup A₂ generates?

**Answer.** No (the alternating group A₄).

**Earlier and related work.** M. Kabenyuk, [arXiv:2102.08605](https://arxiv.org/abs/2102.08605).

## Main theorem

`Kourovka2118.kourovka_21_18` in [`Kourovka2118.lean`](Kourovka2118.lean)

```lean
theorem kourovka_21_18 :
    ¬ ∀ (G : Type) [Group G] [Finite G] (A₁ A₂ A₃ : Set G),
      Function.Bijective (fun p : A₁ × A₂ × A₃ => (p.1 : G) * p.2.1 * p.2.2) →
        A₂.ncard ∣ Nat.card (Subgroup.closure A₂)
```

The statement uses only Mathlib's own definitions.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka2118
python3 scripts/check.py Kourovka2118
```
