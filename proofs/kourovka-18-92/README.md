# kourovka-18-92

**Problem.** Kourovka Notebook 18.92 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Is there a non-algebraic, and is there a non-modular, complete lattice of formations of finite groups?

**Answer.** Yes to both, with one lattice.

**Earlier and related work.** M. Kinyon and J. Urban, [Results on problems from the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf), Section 3.29. [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof.

## Main theorem

`Kourovka1892.kourovka_18_92` in [`Kourovka1892.lean`](Kourovka1892.lean)

```lean
theorem kourovka_18_92 :
    ∃ (θ : Set GroupClass.{u}) (h : IsCompleteLatticeOfFormations θ), allFinite ∈ θ ∧
      ¬ @Algebraic θ h.completeLattice ∧ ¬ @IsModularLattice θ h.completeLattice.toLattice
```

## Definitions used in the statement

From [`Kourovka1892.lean`](Kourovka1892.lean), line 39:

```lean
/-- A class of finite groups that is closed under isomorphism. -/
@[ext]
structure GroupClass where
  Mem : (G : Type u) → [Group G] → Prop
  finite : ∀ {G : Type u} [Group G], Mem G → Finite G
  iso : ∀ {G H : Type u} [Group G] [Group H], G ≃* H → Mem G → Mem H
```

From [`Kourovka1892.lean`](Kourovka1892.lean), line 80:

```lean
/-- Skiba's definition of a complete lattice of formations. -/
structure IsCompleteLatticeOfFormations (θ : Set GroupClass.{u}) : Prop where
  nonempty : θ.Nonempty
  formation : ∀ X ∈ θ, IsFormation X
  inter_mem : ∀ (S : Set GroupClass.{u}) (hS : S.Nonempty), S ⊆ θ → inter S hS ∈ θ
  greatest : ∃ T ∈ θ, ∀ X ∈ θ, X ≤ T
```

From [`Kourovka1892.lean`](Kourovka1892.lean), line 58:

```lean
/-- The class of all finite groups. -/
def allFinite : GroupClass.{u} where
  Mem G _ := Finite G
  finite h := h
  iso e h := by
    have := h
    exact Finite.of_equiv _ e.toEquiv
```

From [`Kourovka1892.lean`](Kourovka1892.lean), line 116:

```lean
/-- Algebraic lattices, in the words of the Notebook. -/
def Algebraic (L : Type*) [CompleteLattice L] : Prop :=
  ∀ a : L, ∃ C : Set L, (∀ c ∈ C, Compact c) ∧ a = sSup C
```

From [`Kourovka1892.lean`](Kourovka1892.lean), line 88:

```lean
/-- The complete lattice given by a complete lattice of formations. Its order is inclusion. -/
@[instance_reducible]
noncomputable def IsCompleteLatticeOfFormations.completeLattice {θ : Set GroupClass.{u}}
    (h : IsCompleteLatticeOfFormations θ) : CompleteLattice θ :=
  letI : InfSet θ := ⟨fun s ↦
    if hs : s.Nonempty then
      ⟨inter (Subtype.val '' s) (hs.image _), h.inter_mem _ _ (by rintro _ ⟨X, _, rfl⟩; exact X.2)⟩
    else ⟨h.greatest.choose, h.greatest.choose_spec.1⟩⟩
  completeLatticeOfInf θ fun s ↦ by
    by_cases hs : s.Nonempty
    · have e : sInf s = ⟨inter (Subtype.val '' s) (hs.image _),
          h.inter_mem _ _ (by rintro _ ⟨X, _, rfl⟩; exact X.2)⟩ := dite_eq_left hs
      rw [e]
      refine ⟨fun X hX G _ hG ↦ hG X.1 ⟨X, hX, rfl⟩, fun Y hY G _ hG ↦ ?_⟩
      rintro _ ⟨X, hX, rfl⟩
      exact hY hX G hG
    · have e : sInf s = ⟨h.greatest.choose, h.greatest.choose_spec.1⟩ := dite_eq_right hs
      rw [e, Set.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨by simp, fun Y _ ↦ h.greatest.choose_spec.2 Y.1 Y.2⟩
```

From [`Kourovka1892.lean`](Kourovka1892.lean), line 73:

```lean
/-- A formation of finite groups: a (nonempty) class of finite groups that contains `G ⧸ N` with
`G`, and contains `G ⧸ (N ⊓ M)` with `G ⧸ N` and `G ⧸ M`. -/
structure IsFormation (X : GroupClass.{u}) : Prop where
  trivial_mem : X.Mem PUnit
  quotient : ∀ (G : Type u) [Group G] (N : Subgroup G) [N.Normal], X.Mem G → X.Mem (G ⧸ N)
  subdirect : ∀ (G : Type u) [Group G] [Finite G] (N M : Subgroup G) [N.Normal] [M.Normal],
    X.Mem (G ⧸ N) → X.Mem (G ⧸ M) → X.Mem (G ⧸ (N ⊓ M))
```

From [`Kourovka1892.lean`](Kourovka1892.lean), line 66:

```lean
/-- The intersection of a nonempty set of classes. -/
def inter (S : Set GroupClass.{u}) (hS : S.Nonempty) : GroupClass.{u} where
  Mem G _ := ∀ X ∈ S, X.Mem G
  finite h := hS.elim fun X hX ↦ X.finite (h X hX)
  iso e h X hX := X.iso e (h X hX)
```

From [`Kourovka1892.lean`](Kourovka1892.lean), line 112:

```lean
/-- Compact elements, in the words of the Notebook. -/
def Compact {L : Type*} [CompleteLattice L] (a : L) : Prop :=
  ∀ X : Set L, a ≤ sSup X → ∃ X₁ ⊆ X, X₁.Finite ∧ a ≤ sSup X₁
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka1892
python3 scripts/check.py Kourovka1892
```
