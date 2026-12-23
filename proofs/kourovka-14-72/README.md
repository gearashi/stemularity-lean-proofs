# kourovka-14-72

**Problem.** Kourovka Notebook 14.72 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** If a finite cyclic p-group acts on a regular affine variety and the fixed points form a hypersurface, is the quotient regular?

**Answer.** No.

**Earlier and related work.** M. Kinyon and J. Urban, [Results on problems from the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf), Section 3.14. The counterexample here is a different one.

## Main theorems

`Kourovka1472.kourovka_14_72_scheme` in [`Kourovka1472.lean`](Kourovka1472.lean)

```lean
theorem kourovka_14_72_scheme : ¬ QuestionScheme
```

`Kourovka1472.kourovka_14_72_reduced` in [`Kourovka1472.lean`](Kourovka1472.lean)

```lean
theorem kourovka_14_72_reduced : ¬ QuestionReduced
```

## Definitions used in the statement

From [`Kourovka1472.lean`](Kourovka1472.lean), line 526:

```lean
/-- Kourovka Notebook 14.72 for affine varieties, with `X^G` read as a scheme.
`X = Spec R` is a regular variety over a field `k`, `G` is a finite cyclic group of automorphisms
of `X` over `k`, the fixed locus `X^G` is regular of codimension 1. Is `X / G = Spec R^G` regular? -/
def QuestionScheme : Prop :=
  ∀ (k R G : Type) [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [IsRegularRing R] [Group G] [Finite G] [IsCyclic G] [MulSemiringAction G R]
    [SMulCommClass G k R] [FaithfulSMul G R],
    (fixedIdeal G R).IsPrime → (fixedIdeal G R).height = 1 → IsRegularRing (R ⧸ fixedIdeal G R) →
      IsRegularRing (FixedPoints.subalgebra k R G)
```

From [`Kourovka1472.lean`](Kourovka1472.lean), line 534:

```lean
/-- The same question with `X^G` read as a variety, that is with its reduced structure. -/
def QuestionReduced : Prop :=
  ∀ (k R G : Type) [Field k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [IsRegularRing R] [Group G] [Finite G] [IsCyclic G] [MulSemiringAction G R]
    [SMulCommClass G k R] [FaithfulSMul G R],
    (fixedIdeal G R).radical.IsPrime → (fixedIdeal G R).radical.height = 1 →
      IsRegularRing (R ⧸ (fixedIdeal G R).radical) →
      IsRegularRing (FixedPoints.subalgebra k R G)
```

From [`Kourovka1472.lean`](Kourovka1472.lean), line 323:

```lean
/-- The ideal of the scheme of fixed points `X^G` of `X = Spec R`: the quotient by it is the largest
quotient of `R` on which `G` acts trivially. -/
def fixedIdeal (G R : Type) [Group G] [CommRing R] [MulSemiringAction G R] : Ideal R :=
  Ideal.span {x | ∃ (g : G) (b : R), x = g • b - b}
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka1472
python3 scripts/check.py Kourovka1472
```
