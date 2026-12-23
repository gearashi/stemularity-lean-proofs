# kourovka-14-85

**Problem.** Kourovka Notebook 14.85 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Is an endomorphism of a free metabelian group of finite rank that keeps primitive elements primitive always an automorphism?

**Answer.** Yes.

**Earlier and related work.** V. Ionin and A. Semidetnov, [arXiv:2608.29219](https://arxiv.org/abs/2608.29219), Section 1. The proof here is shorter.

## Main theorem

`Kourovka1485.kourovka_14_85` in [`Kourovka1485/Main.lean`](Kourovka1485/Main.lean)

```lean
theorem kourovka_14_85 (r : ℕ) (φ : FreeMetabelian (Fin r) →* FreeMetabelian (Fin r))
    (h : ∀ u, IsPrimitive u → IsPrimitive (φ u)) : Bijective φ
```

## Definitions used in the statement

From [`Kourovka1485/Derivations.lean`](Kourovka1485/Derivations.lean), line 17:

```lean
/-- The free metabelian group on `ι`: the free group modulo its second derived subgroup. -/
abbrev FreeMetabelian (ι : Type) : Type :=
  FreeGroup ι ⧸ Subgroup.derivedSeries (FreeGroup ι) 2
```

From [`Kourovka1485/Main.lean`](Kourovka1485/Main.lean), line 32:

```lean
/-- An element of a free metabelian group is primitive if it can be included in a basis
(Kourovka Notebook, Problem 14.84). -/
def IsPrimitive {κ : Type} (u : FreeMetabelian κ) : Prop :=
  ∃ (ι : Type) (b : ι → FreeMetabelian κ), IsFreeBasis b ∧ u ∈ Set.range b
```

From [`Kourovka1485/Main.lean`](Kourovka1485/Main.lean), line 26:

```lean
/-- The family `b` is a free basis of the free metabelian group on `κ`: every map from the index
set to a metabelian group extends in exactly one way to a homomorphism. -/
def IsFreeBasis {ι κ : Type} (b : ι → FreeMetabelian κ) : Prop :=
  ∀ (G : Type) [Group G], Subgroup.derivedSeries G 2 = ⊥ → ∀ g : ι → G,
    ∃! f : FreeMetabelian κ →* G, ∀ i, f (b i) = g i
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka1485
python3 scripts/check.py Kourovka1485
```
