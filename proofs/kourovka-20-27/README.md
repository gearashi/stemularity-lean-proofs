# kourovka-20-27

**Problem.** Kourovka Notebook 20.27 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Does a p-element whose class size has the largest p-part force a normal p-complement?

**Answer.** No; there is an example for every prime p.

**Earlier and related work.** B. Sambale (letter of 2022, cited in the Notebook). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof.

## Main theorems

`Kourovka2027.kourovka_20_27` in [`Kourovka2027.lean`](Kourovka2027.lean)

```lean
theorem kourovka_20_27 :
    ¬ ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G] (g : G),
      (∃ k : ℕ, orderOf g = p ^ k) → (∀ x : G, classPPart p x ≤ classPPart p g) →
        HasNormalPComplement p G
```

`Kourovka2027.kourovka_20_27_every_prime` in [`Kourovka2027.lean`](Kourovka2027.lean)

```lean
theorem kourovka_20_27_every_prime {p : ℕ} (hp : p.Prime) : ¬ Question p
```

## Definitions used in the statement

From [`Kourovka2027.lean`](Kourovka2027.lean), line 32:

```lean
/-- `|x^G|_p`, the largest power of `p` that divides the size of the conjugacy class of `x`. -/
noncomputable def classPPart (p : ℕ) {G : Type*} [Group G] (x : G) : ℕ :=
  p ^ (Nat.card (conjugatesOf x)).factorization p
```

From [`Kourovka2027.lean`](Kourovka2027.lean), line 28:

```lean
/-- `G` has a normal `p`-complement: a normal subgroup of order prime to `p` whose index is a
power of `p`. -/
def HasNormalPComplement (p : ℕ) (G : Type*) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ (Nat.card N).Coprime p ∧ ∃ k : ℕ, N.index = p ^ k
```

From [`Kourovka2027.lean`](Kourovka2027.lean), line 36:

```lean
/-- The question of Problem 20.27 for one prime `p`. -/
def Question (p : ℕ) : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (g : G), (∃ k : ℕ, orderOf g = p ^ k) →
    (∀ x : G, classPPart p x ≤ classPPart p g) → HasNormalPComplement p G
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka2027
python3 scripts/check.py Kourovka2027
```
