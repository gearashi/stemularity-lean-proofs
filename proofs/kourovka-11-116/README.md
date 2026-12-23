# kourovka-11-116

**Problem.** Kourovka Notebook 11.116 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Does the subgroup lattice of a Chernikov group without a product of two quasicyclic groups over the same prime have finite dimension?

**Answer.** Yes; at most 2rm if some subgroup of index m is a direct product of r ≥ 1 quasicyclic groups for different primes.

**Earlier and related work.** M. Kinyon and J. Urban, [Results on problems from the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf), Section 3.9. [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof.

## Main theorems

`Kourovka11116.kourovka_11_116` in [`Kourovka11116.lean`](Kourovka11116.lean)

```lean
theorem kourovka_11_116 (G : Type u) [Group G] (hG : IsChernikov G) (hsq : ¬ ContainsSquare G) :
    HasFiniteDimension (Subgroup G)
```

`Kourovka11116.dimension_le` in [`Kourovka11116.lean`](Kourovka11116.lean)

```lean
theorem dimension_le (G : Type u) [Group G] (N : Subgroup G) [Finite (G ⧸ N)] {r : ℕ} (hr : 0 < r)
    (p : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (e : N ≃* Multiplicative (∀ i, Quasicyclic (p i))) :
    ∃ n : ℕ, n ≤ 2 * r * N.index ∧ HasDimension (Subgroup G) (n : Cardinal.{u})
```

## Definitions used in the statement

From [`Kourovka11116.lean`](Kourovka11116.lean), line 57:

```lean
/-- A Chernikov group: an extension of a direct product of finitely many quasicyclic groups by a
finite group (no factors at all gives the finite groups). -/
def IsChernikov (G : Type u) [Group G] : Prop :=
  ∃ N : Subgroup G, N.Normal ∧ Finite (G ⧸ N) ∧
    ∃ (r : ℕ) (p : Fin r → ℕ), (∀ i, (p i).Prime) ∧
      Nonempty (N ≃* Multiplicative (∀ i, Quasicyclic (p i)))
```

From [`Kourovka11116.lean`](Kourovka11116.lean), line 63:

```lean
/-- `G` contains a direct product of two quasicyclic groups over the same prime number. -/
def ContainsSquare (G : Type u) [Group G] : Prop :=
  ∃ p : ℕ, p.Prime ∧
    ∃ f : Multiplicative (Quasicyclic p × Quasicyclic p) →* G, Function.Injective f
```

From [`Kourovka11116.lean`](Kourovka11116.lean), line 40:

```lean
/-- The dimension of `P` exists and is a natural number. -/
def HasFiniteDimension (P : Type u) [PartialOrder P] : Prop :=
  ∃ n : ℕ, HasDimension P (n : Cardinal.{u})
```

From [`Kourovka11116.lean`](Kourovka11116.lean), line 44:

```lean
/-- The quasicyclic group `C_{p^∞}`: the elements of `ℚ/ℤ` killed by some power of `p`. -/
def Quasicyclic (p : ℕ) : AddSubgroup (ℚ ⧸ AddSubgroup.zmultiples (1 : ℚ)) where
  carrier := {x | ∃ n : ℕ, p ^ n • x = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [smul_add, pow_add, mul_smul, mul_smul, hn, smul_zero, add_zero, smul_comm, hm, smul_zero]
  neg_mem' := by
    rintro a ⟨m, hm⟩
    exact ⟨m, by rw [smul_neg, hm, neg_zero]⟩
```

From [`Kourovka11116.lean`](Kourovka11116.lean), line 36:

```lean
/-- `δ` is the dimension of `P`: the least cardinal number such that the order relation is an
intersection of `δ` linear orders. -/
def HasDimension (P : Type u) [PartialOrder P] (δ : Cardinal.{u}) : Prop :=
  IsLeast {δ : Cardinal.{u} | IsIntersectionOf P δ} δ
```

From [`Kourovka11116.lean`](Kourovka11116.lean), line 31:

```lean
/-- The order relation of `P` is the intersection of `δ` linear orders on the set `P`. -/
def IsIntersectionOf (P : Type u) [PartialOrder P] (δ : Cardinal.{u}) : Prop :=
  ∃ (ι : Type u) (L : ι → LinearOrder P), #ι = δ ∧ ∀ x y : P, x ≤ y ↔ ∀ i, (L i).le x y
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka11116
python3 scripts/check.py Kourovka11116
```
