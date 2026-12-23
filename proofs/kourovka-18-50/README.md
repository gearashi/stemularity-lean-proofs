# kourovka-18-50

**Problem.** Kourovka Notebook 18.50 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** For every k from 1 to n!, are there n distinct group elements with exactly k different permuted products?

**Answer.** Yes, even in a finite group.

**Earlier and related work.** W. van Doorn, E. Judin, P. Monticone and D. Morrison, [arXiv:2607.17477](https://arxiv.org/abs/2607.17477), Theorem 3.1, with their own [Lean proof](https://github.com/pitmonticone/Kourovka).

## Main theorem

`P04.kourovka_18_50_finite` in [`Kourovka1850.lean`](Kourovka1850.lean)

```lean
theorem kourovka_18_50_finite (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n.factorial) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (g : Fin n → G), Injective g ∧
      Set.ncard {x : G | ∃ σ : Perm (Fin n), x = (List.ofFn fun i => g (σ i)).prod} = k
```

The statement uses only Mathlib's own definitions.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka1850
python3 scripts/check.py Kourovka1850
```
