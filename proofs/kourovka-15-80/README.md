# kourovka-15-80

**Problem.** Kourovka Notebook 15.80 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** If a topological group splits into countably many dense subsets, does it have an expansive sequence?

**Answer.** No (a countable Hausdorff abelian example).

**Earlier and related work.** S. Corson and I. V. Protasov (letters of 2025, cited in the Notebook). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof.

## Main theorem

`Kourovka1580.kourovka_15_80` in [`Kourovka1580.lean`](Kourovka1580.lean)

```lean
theorem kourovka_15_80 :
    ¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G],
      HasCountableDensePartition G → ∃ F : ℕ → Set G, IsExpansive F
```

## Definitions used in the statement

From [`Kourovka1580.lean`](Kourovka1580.lean), line 41:

```lean
/-- `G` is the disjoint union of dense sets `P 0, P 1, P 2, …`. -/
def HasCountableDensePartition (G : Type*) [TopologicalSpace G] : Prop :=
  ∃ P : ℕ → Set G, (Pairwise fun i j => Disjoint (P i) (P j)) ∧ (⋃ i, P i) = univ ∧
    ∀ i, Dense (P i)
```

From [`Kourovka1580.lean`](Kourovka1580.lean), line 36:

```lean
/-- Pairwise disjoint finite sets `F n` such that each nonempty open set meets all but finitely
many of them. -/
def IsExpansive {G : Type*} [TopologicalSpace G] (F : ℕ → Set G) : Prop :=
  (∀ n, (F n).Finite) ∧ (Pairwise fun i j => Disjoint (F i) (F j)) ∧
    ∀ U : Set G, IsOpen U → U.Nonempty → ∃ m : ℕ, ∀ n > m, (F n ∩ U).Nonempty
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka1580
python3 scripts/check.py Kourovka1580
```
