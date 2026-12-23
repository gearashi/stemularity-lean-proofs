# kourovka-19-94

**Problem.** Kourovka Notebook 19.94 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** If two elements of a free metabelian group have the same distribution on all finite metabelian groups, does an automorphism carry one to the other?

**Answer.** No for every rank n ≥ 2, yes for n ≤ 1.

**Earlier and related work.** V. Ionin and A. Semidetnov, [arXiv:2608.29219](https://arxiv.org/abs/2608.29219), Section 2.

## Main theorem

`Kourovka1994.kourovka_19_94` in [`Kourovka1994/Main.lean`](Kourovka1994/Main.lean)

```lean
theorem kourovka_19_94 (n : ℕ) :
    (∀ g₁ g₂ : FreeMetabelianGroup n, SameDistribution.{u} g₁ g₂ ↔
      ∃ φ : FreeMetabelianGroup n ≃* FreeMetabelianGroup n, φ g₁ = g₂) ↔ n ≤ 1
```

## Definitions used in the statement

From [`Kourovka1994/Defs.lean`](Kourovka1994/Defs.lean), line 25:

```lean
/-- The free metabelian group of rank `n`: the free group modulo its second derived subgroup. -/
abbrev FreeMetabelianGroup (n : ℕ) : Type :=
  FreeGroup (Fin n) ⧸ Subgroup.derivedSeries (FreeGroup (Fin n)) 2
```

From [`Kourovka1994/Defs.lean`](Kourovka1994/Defs.lean), line 57:

```lean
/-- Two elements have the same distribution if for every finite metabelian group `G` and every
`g ∈ G` the equations `w₁ = g` and `w₂ = g` have the same number of solutions in `G`. -/
def SameDistribution {n : ℕ} (w₁ w₂ : FreeMetabelianGroup n) : Prop :=
  ∀ (G : Type u) [Group G] [Finite G] (hG : IsMetabelian G) (g : G),
    numSolutions hG w₁ g = numSolutions hG w₂ g
```

From [`Kourovka1994/Defs.lean`](Kourovka1994/Defs.lean), line 22:

```lean
/-- A group is metabelian if its second derived subgroup is trivial. -/
def IsMetabelian (G : Type*) [Group G] : Prop := Subgroup.derivedSeries G 2 = ⊥
```

From [`Kourovka1994/Defs.lean`](Kourovka1994/Defs.lean), line 51:

```lean
/-- The number of solutions of the equation `w(x₁,…,xₙ) = g` in `G`. -/
noncomputable def numSolutions {n : ℕ} {G : Type*} [Group G] (hG : IsMetabelian G)
    (w : FreeMetabelianGroup n) (g : G) : ℕ :=
  Nat.card {a : Fin n → G // eval hG a w = g}
```

From [`Kourovka1994/Defs.lean`](Kourovka1994/Defs.lean), line 41:

```lean
/-- Substitution of a tuple `a` of elements of a metabelian group: `eval hG a w = w(a₁,…,aₙ)`. -/
def eval {n : ℕ} {G : Type*} [Group G] (hG : IsMetabelian G) (a : Fin n → G) :
    FreeMetabelianGroup n →* G :=
  QuotientGroup.lift _ (FreeGroup.lift a) (derivedSeries_le_ker hG a)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka1994
python3 scripts/check.py Kourovka1994
```
