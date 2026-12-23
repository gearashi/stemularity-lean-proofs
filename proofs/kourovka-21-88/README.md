# kourovka-21-88

**Problem.** Kourovka Notebook 21.88 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Is there a non-abelian group of odd order in which two elements commute with probability 1/17?

**Answer.** No.

**Earlier and related work.** J. De Caro, [Zenodo](https://doi.org/10.5281/zenodo.21538839), and B. Beyer de Ryke, [arXiv:2608.03003](https://arxiv.org/abs/2608.03003). The proof here avoids the two theorems the latter cites.

## Main theorem

`Kourovka2188.kourovka_21_88` in [`Kourovka2188.lean`](Kourovka2188.lean)

```lean
theorem kourovka_21_88 :
    ¬ ∃ (G : Type*) (_ : Group G) (_ : Finite G), (∃ a b : G, a * b ≠ b * a) ∧
      Odd (Nat.card G) ∧ (Nat.card (ConjClasses G) : ℚ) / Nat.card G = 1 / 17
```

The statement uses only Mathlib's own definitions.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka2188
python3 scripts/check.py Kourovka2188
```
