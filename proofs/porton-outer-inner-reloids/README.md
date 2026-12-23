# porton-outer-inner-reloids

**Problem.** [Open Problem Garden](https://www.openproblemgarden.org/op/what_outer_reloids_are_equal_to_inner_ones)

**In short.** Which outer reloids are equal to inner ones (V. Porton)?

**Answer.** Exactly those where every binary relation above f contains a finite union of rectangles above f, plus a second criterion below the first weakly inaccessible cardinal.

**Earlier and related work.** [Left to Solve](https://github.com/lefttosolve2/open-math-agents/pull/193133) has a separate Lean proof of the first criterion.

## Main theorems

`Porton.Funcoid.rldIn_eq_rldOut_iff_rect` in [`OuterInner.lean`](OuterInner.lean)

```lean
theorem rldIn_eq_rldOut_iff_rect (f : Funcoid A B) :
    f.rldIn = f.rldOut ↔
      ∀ R : Set (A × B), f ≤ ofRel R →
        ∃ G, Contact.IsRectUnion G ∧ G ⊆ R ∧ f ≤ ofRel G
```

`Porton.Funcoid.rldIn_eq_rldOut_iff_complete_sup` in [`OuterInner.lean`](OuterInner.lean)

```lean
theorem rldIn_eq_rldOut_iff_complete_sup (hA : Contact.NoWeaklyInaccessible #A)
    (hB : Contact.NoWeaklyInaccessible #B) (f : Funcoid A B) :
    f.rldIn = f.rldOut ↔
      ∃ c d : Filter (A × B), IsComplete c ∧ IsCoComplete d ∧ f.rldIn = c ⊔ d
```

## Definitions used in the statement

From [`OuterInner.lean`](OuterInner.lean), line 520:

```lean
/-- A funcoid from `A` to `B` (Definition 6.1): `fwd` is `⟨f⟩` and `bwd` is `⟨f⁻¹⟩`. -/
structure Funcoid (A : Type u) (B : Type v) where
  fwd : Filter A → Filter B
  bwd : Filter B → Filter A
  adj : ∀ X Y, Y ⊓ fwd X ≠ ⊥ ↔ X ⊓ bwd Y ≠ ⊥
```

From [`OuterInner.lean`](OuterInner.lean), line 653:

```lean
/-- The inward reloid `(RLD)_in f`: the join of all `a ×RLD b` with `a ×FCD b ⊑ f` (Section 8.2). -/
def rldIn (f : Funcoid A B) : Filter (A × B) :=
  ⨆ (a : Filter A) (b : Filter B) (_ : prod a b ≤ f), a ×ˢ b
```

From [`OuterInner.lean`](OuterInner.lean), line 647:

```lean
/-- The outward reloid `(RLD)_out f`: the meet of all binary relations above `f` (Section 8.2). -/
def rldOut (f : Funcoid A B) : Filter (A × B) := ⨅ (F : Set (A × B)) (_ : f ≤ ofRel F), 𝓟 F
```

From [`OuterInner.lean`](OuterInner.lean), line 607:

```lean
/-- The principal funcoid of a binary relation (Definition 6.29). -/
def ofRel (F : Set (A × B)) : Funcoid A B where
  fwd X := ⨅ S ∈ X, 𝓟 {y | ∃ x ∈ S, (x, y) ∈ F}
  bwd Y := ⨅ T ∈ Y, 𝓟 {x | ∃ y ∈ T, (x, y) ∈ F}
  adj X Y := by
    rw [inf_iInf_image_ne_bot (fun x y => (x, y) ∈ F),
      inf_iInf_image_ne_bot (fun y x => (x, y) ∈ F)]
    constructor
    · intro h T hT S hS
      obtain ⟨x, hx, y, hy, hxy⟩ := h S hS T hT
      exact ⟨y, hy, x, hx, hxy⟩
    · intro h S hS T hT
      obtain ⟨y, hy, x, hx, hxy⟩ := h T hT S hS
      exact ⟨x, hx, y, hy, hxy⟩
```

From [`OuterInner.lean`](OuterInner.lean), line 63:

```lean
/-- A relation between subsets of `A` and subsets of `B` with the properties (6.3) of the book. -/
structure Contact (A : Type u) (B : Type v) where
  con : Set A → Set B → Prop
  empty_left : ∀ Y, ¬ con ∅ Y
  empty_right : ∀ X, ¬ con X ∅
  union_left : ∀ X X' Y, con (X ∪ X') Y ↔ con X Y ∨ con X' Y
  union_right : ∀ X Y Y', con X (Y ∪ Y') ↔ con X Y ∨ con X Y'
```

From [`OuterInner.lean`](OuterInner.lean), line 168:

```lean
/-- `G` is a finite union of rectangles. -/
def IsRectUnion (G : Set (A × B)) : Prop :=
  ∃ s : Set (Set A × Set B), s.Finite ∧ G = ⋃ i ∈ s, i.1 ×ˢ i.2
```

From [`OuterInner.lean`](OuterInner.lean), line 484:

```lean
/-- No weakly inaccessible cardinal is at most `m`: every uncountable regular cardinal up to `m` is a
successor. -/
def NoWeaklyInaccessible (m : Cardinal.{u}) : Prop :=
  ∀ κ ≤ m, ℵ₀ < κ → κ.IsRegular → ∃ μ, κ = Order.succ μ
```

From [`OuterInner.lean`](OuterInner.lean), line 710:

```lean
/-- Complete reloids: joins of products `{x} ×RLD b` with `b` an ultrafilter (Definition 7.44). -/
def IsComplete (g : Filter (A × B)) : Prop :=
  ∃ s : Set (A × Ultrafilter B), g = ⨆ p ∈ s, 𝓟 {p.1} ×ˢ (p.2 : Filter B)
```

From [`OuterInner.lean`](OuterInner.lean), line 714:

```lean
/-- Co-complete reloids: joins of products `a ×RLD {y}` with `a` an ultrafilter (Definition 7.45). -/
def IsCoComplete (g : Filter (A × B)) : Prop :=
  ∃ s : Set (Ultrafilter A × B), g = ⨆ p ∈ s, (p.1 : Filter A) ×ˢ 𝓟 {p.2}
```

From [`OuterInner.lean`](OuterInner.lean), line 635:

```lean
/-- The funcoidal product `a ×FCD b` (Definition 6.71 and Proposition 6.72). -/
noncomputable def prod (a : Filter A) (b : Filter B) : Funcoid A B where
  fwd X := if X ⊓ a = ⊥ then ⊥ else b
  bwd Y := if Y ⊓ b = ⊥ then ⊥ else a
  adj X Y := by
    by_cases h1 : X ⊓ a = ⊥ <;> by_cases h2 : Y ⊓ b = ⊥ <;> simp [h1, h2]
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build OuterInner
python3 scripts/check.py OuterInner
```
