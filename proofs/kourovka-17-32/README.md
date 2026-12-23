# kourovka-17-32

**Problem.** Kourovka Notebook 17.32 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** In a free group of rank n, if w, φ(w), …, φⁿ(w) generate, do the first n of them generate?

**Answer.** No; true in rank n exactly when n ≤ 1.

**Earlier and related work.** V. Ionin and A. Semidetnov, [arXiv:2608.29219](https://arxiv.org/abs/2608.29219), and O. Kharlampovich (note, 2026). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof.

## Main theorems

`Kourovka1732.not_question` in [`Kourovka1732.lean`](Kourovka1732.lean)

```lean
theorem not_question : ¬ Question
```

`Kourovka1732.holdsInRank_iff` in [`Kourovka1732.lean`](Kourovka1732.lean)

```lean
theorem holdsInRank_iff (n : ℕ) : HoldsInRank n ↔ n ≤ 1
```

## Definitions used in the statement

From [`Kourovka1732.lean`](Kourovka1732.lean), line 44:

```lean
/-- Kourovka 17.32: the implication holds in every rank. -/
def Question : Prop := ∀ n : ℕ, HoldsInRank n
```

From [`Kourovka1732.lean`](Kourovka1732.lean), line 38:

```lean
/-- Bogopolski's implication in the free group of rank `n`: if `w, φ(w), …, φ^n(w)` generate `F_n`,
then `w, φ(w), …, φ^(n-1)(w)` generate `F_n`. -/
def HoldsInRank (n : ℕ) : Prop :=
  ∀ (w : FreeGroup (Fin n)) (φ : MulAut (FreeGroup (Fin n))),
    Subgroup.closure {x | ∃ i ≤ n, x = (φ ^ i) w} = ⊤ →
      Subgroup.closure {x | ∃ i < n, x = (φ ^ i) w} = ⊤
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka1732
python3 scripts/check.py Kourovka1732
```
