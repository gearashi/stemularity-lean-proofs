# kourovka-9-41a

**Problem.** Kourovka Notebook 9.41 a) ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Is there, for each finite k ≥ 2, a permutation group transitive on k-sections but not on ordered k-sections?

**Answer.** Yes.

**Earlier and related work.** The group is P. M. Neumann's (letter of 1989, cited in the Notebook).

## Main theorem

`Kourovka941a.kourovka_9_41_a` in [`Kourovka941a.lean`](Kourovka941a.lean)

```lean
theorem kourovka_9_41_a (Ω : Type*) [Countable Ω] [Infinite Ω] :
    ∃ G : Subgroup (Equiv.Perm Ω), MulAction.IsPretransitive G Ω ∧
      ∀ k : ℕ, 2 ≤ k → TransitiveOnSections G k ∧ ¬ TransitiveOnOrderedSections G k
```

## Definitions used in the statement

From [`Kourovka941a.lean`](Kourovka941a.lean), line 40:

```lean
/-- `G` is transitive on the `k`-sections of `Ω`. -/
def TransitiveOnSections (G : Subgroup (Equiv.Perm Ω)) (k : ℕ∞) : Prop :=
  ∀ P Q : Set (Set Ω), IsSection k P → IsSection k Q → ∃ g ∈ G, (fun A => g '' A) '' P = Q
```

From [`Kourovka941a.lean`](Kourovka941a.lean), line 44:

```lean
/-- `G` is transitive on the ordered `k`-sections of `Ω`. -/
def TransitiveOnOrderedSections (G : Subgroup (Equiv.Perm Ω)) (k : ℕ) : Prop :=
  ∀ A B : Fin k → Set Ω, IsOrderedSection k A → IsOrderedSection k B →
    ∃ g ∈ G, ∀ i, g '' A i = B i
```

From [`Kourovka941a.lean`](Kourovka941a.lean), line 29:

```lean
/-- `P` is a `k`-section of `Ω`: a partition of `Ω` into exactly `k` infinite sets.
Here `k = ⊤` means infinitely many sets; for countable `Ω` this is `k = ℵ₀`. -/
structure IsSection (k : ℕ∞) (P : Set (Set Ω)) : Prop where
  isPartition : Setoid.IsPartition P
  infinite : ∀ A ∈ P, A.Infinite
  card : P.encard = k
```

From [`Kourovka941a.lean`](Kourovka941a.lean), line 36:

```lean
/-- An ordered `k`-section (`k` finite): the cells of a `k`-section listed without repetition
as `A 0, …, A (k-1)`. -/
def IsOrderedSection (k : ℕ) (A : Fin k → Set Ω) : Prop :=
  Injective A ∧ IsSection (k : ℕ∞) (range A)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka941a
python3 scripts/check.py Kourovka941a
```
