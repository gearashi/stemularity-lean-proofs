# kourovka-9-43a

**Problem.** Kourovka Notebook 9.43 a) ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Are the projective planes built from the groups of 8.73 always Galois planes?

**Answer.** No (a plane of order 9).

**Earlier and related work.** The Notebook records the answer from a letter; the proof here is our own.

## Main theorem

`Kourovka943.kourovka_9_43_a` in [`Kourovka943.lean`](Kourovka943.lean)

```lean
theorem kourovka_9_43_a :
    ∃ (G : Type) (_ : Group G) (r : Fin (3 ^ 2 + 1) → ℕ) (R : Fin (3 ^ 2 + 1) → Subgroup G)
      (S C : Subgroup G),
      Like873 3 (3 ^ (2 * 2)) r R S ∧ C ≤ (⨆ i, R i) ∧ IsCyclic C ∧ Nat.card C = ∏ i, r i ∧
      (∃ h : ProjectivePlane (Point C) (Line C), @ProjectivePlane.order _ _ _ h = 3 ^ 2) ∧
      ¬ IsGaloisPlane (Point C) (Line C)
```

## Definitions used in the statement

From [`Kourovka943.lean`](Kourovka943.lean), line 822:

```lean
/-- `G` is built like the group of 8.73: `G = (R 0 × R 1 × ...) ⋊ S`, where the `R i` are normal
elementary abelian subgroups for different primes `r i`, `S` is an elementary abelian `p`-group of
order `N`, and `G` has no nontrivial cyclic normal subgroup. -/
structure Like873 {G : Type*} [Group G] {k : ℕ} (p N : ℕ) (r : Fin k → ℕ) (R : Fin k → Subgroup G)
    (S : Subgroup G) : Prop where
  r_prime : ∀ i, (r i).Prime
  r_inj : Function.Injective r
  R_normal : ∀ i, (R i).Normal
  R_comm : ∀ i, ∀ x ∈ R i, ∀ j, ∀ y ∈ R j, x * y = y * x
  R_exp : ∀ i, ∀ x ∈ R i, x ^ r i = 1
  S_comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x
  S_exp : ∀ x ∈ S, x ^ p = 1
  S_card : Nat.card S = N
  compl : Subgroup.IsComplement' (⨆ i, R i) S
  no_cyclic : ∀ N : Subgroup G, N.Normal → IsCyclic N → N = ⊥
```

From [`Kourovka943.lean`](Kourovka943.lean), line 155:

```lean
/-- Points: the subgroups of prime order lying in some conjugate of `C`, and one added point. -/
def Point (C : Subgroup G) : Type _ :=
  {P : Subgroup G // (Nat.card P).Prime ∧ ∃ g : G, P ≤ conjBy g C} ⊕ Unit
```

From [`Kourovka943.lean`](Kourovka943.lean), line 151:

```lean
/-- Lines: the conjugates of `C`, and one added line for every prime divisor of `|C|`. -/
def Line (C : Subgroup G) : Type _ :=
  {H : Subgroup G // ∃ g : G, H = conjBy g C} ⊕ {l : ℕ // l.Prime ∧ l ∣ Nat.card C}
```

From [`Kourovka943.lean`](Kourovka943.lean), line 171:

```lean
/-- `(P, L)` is a Galois plane: isomorphic to the projective plane over a field. -/
def IsGaloisPlane (P L : Type*) [Membership P L] : Prop :=
  ∃ (K : Type) (_ : Field K) (f : P ≃ ℙ K (Fin 3 → K)) (g : L ≃ ℙ K (Fin 3 → K)),
    ∀ p l, p ∈ l ↔ f p ∈ g l
```

From [`Kourovka943.lean`](Kourovka943.lean), line 148:

```lean
/-- The conjugate `g H g⁻¹`. -/
def conjBy (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka943
python3 scripts/check.py Kourovka943
```
