# kourovka-3-22

**Problem.** Kourovka Notebook 3.22 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Is the inverse limit of a directed system of non-zero finitely generated free abelian groups with onto maps always non-zero? Equivalently, does every non-zero abelian group whose finite subsets all lie in pure finitely generated free subgroups have a direct summand Z?

**Answer.** No, in ZFC.

**Earlier and related work.** Examples were published before: K. Eda (1988), R. Göbel and S. Shelah (1995). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof.

## Main theorem

`Kourovka322.kourovka_3_22` in [`Kourovka322/Corson.lean`](Kourovka322/Corson.lean)

```lean
theorem kourovka_3_22 : ¬ FirstForm ∧ ¬ FirstFormPoset ∧ ¬ SecondForm
```

## Definitions used in the statement

From [`Kourovka322/Forms.lean`](Kourovka322/Forms.lean), line 30:

```lean
/-- First form of 3.22. For every projective system `{G i, π i j}` over a directed set `I` of
non-zero finitely generated free abelian groups whose projections `π i j : G j → G i` (`i ≤ j`)
are all epimorphisms, the inverse limit is non-zero: there is a non-zero compatible family. -/
def FirstForm : Prop :=
  ∀ (I : Type) [Preorder I] [IsDirectedOrder I] [Nonempty I]
    (G : I → Type) [∀ i, AddCommGroup (G i)]
    (π : ∀ i j, i ≤ j → G j →+ G i),
    (∀ i x, π i i le_rfl x = x) →
    (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) (x : G k),
      π i j hij (π j k hjk x) = π i k (hij.trans hjk) x) →
    (∀ i, AddGroup.FG (G i)) → (∀ i, Module.Free ℤ (G i)) → (∀ i, Nontrivial (G i)) →
    (∀ i j h, Function.Surjective (π i j h)) →
    ∃ x : ∀ i, G i, x ≠ 0 ∧ ∀ i j (h : i ≤ j), π i j h (x j) = x i
```

From [`Kourovka322/Forms.lean`](Kourovka322/Forms.lean), line 42:

```lean
/-- The same with a partially ordered directed set `I`. -/
def FirstFormPoset : Prop :=
  ∀ (I : Type) [PartialOrder I] [IsDirectedOrder I] [Nonempty I]
    (G : I → Type) [∀ i, AddCommGroup (G i)]
    (π : ∀ i j, i ≤ j → G j →+ G i),
    (∀ i x, π i i le_rfl x = x) →
    (∀ i j k (hij : i ≤ j) (hjk : j ≤ k) (x : G k),
      π i j hij (π j k hjk x) = π i k (hij.trans hjk) x) →
    (∀ i, AddGroup.FG (G i)) → (∀ i, Module.Free ℤ (G i)) → (∀ i, Nontrivial (G i)) →
    (∀ i j h, Function.Surjective (π i j h)) →
    ∃ x : ∀ i, G i, x ≠ 0 ∧ ∀ i j (h : i ≤ j), π i j h (x j) = x i
```

From [`Kourovka322/Forms.lean`](Kourovka322/Forms.lean), line 55:

```lean
/-- Second form of 3.22, for non-zero `A` (the zero group satisfies the hypothesis for a trivial
reason and has no summand `ℤ`; it corresponds to the excluded systems of zero groups). -/
def SecondForm : Prop :=
  ∀ (A : Type) [AddCommGroup A], Nontrivial A → LocallyPureFree A → HasZSummand A
```

From [`Kourovka322/Forms.lean`](Kourovka322/Forms.lean), line 19:

```lean
/-- Every finite set of elements of `A` is contained in a pure finitely generated free
subgroup of `A`. -/
def LocallyPureFree (A : Type) [AddCommGroup A] : Prop :=
  ∀ S : Finset A, ∃ B : AddSubgroup A,
    (S : Set A) ⊆ B ∧ IsPure B ∧ B.FG ∧ Module.Free ℤ B
```

From [`Kourovka322/Forms.lean`](Kourovka322/Forms.lean), line 24:

```lean
/-- `A` has a direct summand isomorphic to the infinite cyclic group. -/
def HasZSummand (A : Type) [AddCommGroup A] : Prop :=
  ∃ C D : AddSubgroup A, IsCompl C D ∧ Nonempty (C ≃+ ℤ)
```

From [`Kourovka322/Forms.lean`](Kourovka322/Forms.lean), line 14:

```lean
/-- `B` is pure in `A`: `nA ∩ B = nB` for every integer `n`. -/
def IsPure {A : Type} [AddCommGroup A] (B : AddSubgroup A) : Prop :=
  ∀ (n : ℤ) (a : A), n • a ∈ B → ∃ b ∈ B, n • b = n • a
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka322
python3 scripts/check.py Kourovka322
```
