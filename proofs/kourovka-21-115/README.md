# kourovka-21-115

**Problem.** Kourovka Notebook 21.115 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** If n cosets do not cover a finite group G, are at least |G|/2ⁿ elements left over?

**Answer.** Yes, and the bound is sharp.

**Earlier and related work.** B. Sambale, [arXiv:2609.09052](https://arxiv.org/abs/2609.09052), and DannyExperiments, [Zenodo](https://doi.org/10.5281/zenodo.21762471).

## Main theorems

`CosetUnion.kourovka_21_115` in [`CosetUnion.lean`](CosetUnion.lean)

```lean
theorem kourovka_21_115 {G : Type*} [Group G] [Finite G] {n : ℕ} (C : Fin n → Set G)
    (hC : ∀ i, IsLeftOrRightCoset (C i)) (hU : (⋃ i, C i) ≠ Set.univ) :
    (Nat.card G : ℝ) / 2 ^ n ≤ ((Set.univ \ ⋃ i, C i).ncard : ℝ)
```

`CosetUnion.kourovka_21_115_sharp` in [`CosetUnion.lean`](CosetUnion.lean)

```lean
theorem kourovka_21_115_sharp (n : ℕ) :
    ∃ C : Fin n → Set (Multiplicative (Fin n → ZMod 2)),
      (∀ i, IsLeftOrRightCoset (C i)) ∧ (⋃ i, C i) ≠ Set.univ ∧
      ((Set.univ \ ⋃ i, C i).ncard : ℝ) =
        (Nat.card (Multiplicative (Fin n → ZMod 2)) : ℝ) / 2 ^ n
```

## Definitions used in the statement

From [`CosetUnion.lean`](CosetUnion.lean), line 32:

```lean
/-- `S` is a left coset `g H` or a right coset `H g` of some subgroup `H` of `G`. -/
def IsLeftOrRightCoset {G : Type*} [Group G] (S : Set G) : Prop :=
  ∃ (H : Subgroup G) (g : G), S = g • (H : Set G) ∨ S = MulOpposite.op g • (H : Set G)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build CosetUnion
python3 scripts/check.py CosetUnion
```
