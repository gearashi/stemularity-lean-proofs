# kourovka-20-30

**Problem.** Kourovka Notebook 20.30 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Is the order of a perfect centreless finite group at most the square of its largest class size?

**Answer.** No, and no polynomial bound works.

**Earlier and related work.** K. Muliarchyk (preprint, 2026). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof.

## Main theorems

`Kourovka2030.kourovka_20_30` in [`Kourovka2030.lean`](Kourovka2030.lean)

```lean
theorem kourovka_20_30 :
    ¬ ∀ (A : Type) [Group A] [Finite A], commutator A = ⊤ → Subgroup.center A = ⊥ →
      ∀ n : ℕ, IsGreatest {k | ∃ x : A, k = (conjugatesOf x).ncard} n → Nat.card A ≤ n ^ 2
```

`Kourovka2030.no_polynomial_bound` in [`Kourovka2030.lean`](Kourovka2030.lean)

```lean
theorem no_polynomial_bound (C c : ℕ) : ∃ (A : Type) (_ : Group A) (_ : Finite A),
    commutator A = ⊤ ∧ Subgroup.center A = ⊥ ∧
      ∀ n : ℕ, IsGreatest {k | ∃ x : A, k = (conjugatesOf x).ncard} n → C * n ^ c < Nat.card A
```

The statement uses only Mathlib's own definitions.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka2030
python3 scripts/check.py Kourovka2030
```
