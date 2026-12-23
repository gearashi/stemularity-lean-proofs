# kourovka-18-60

**Problem.** Kourovka Notebook 18.60 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Does the automorphism group of an infinite countable elementary abelian 2-group have a subgroup that is transitive on non-zero elements and whose point stabilizers act like the multiplicative group of a locally finite field?

**Answer.** No.

**Earlier and related work.** K. Muliarchyk (preprint, 2026). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof.

## Main theorem

`Kourovka1860.kourovka_18_60` in [`Kourovka1860/Main.lean`](Kourovka1860/Main.lean)

```lean
theorem kourovka_18_60 (V : Type u) [AddCommGroup V] [Countable V] [Infinite V]
    (h2 : ∀ x : V, x + x = 0) :
    ¬ ∃ G : AddSubgroup (AddAut V), TransitiveOnNonzero G ∧
      ∃ o : V, o ≠ 0 ∧ ∃ (P : Type v) (_ : Field P),
        CharP P 2 ∧ IsLocallyFiniteField P ∧ Nonempty (FieldLike G o P)
```

## Definitions used in the statement

From [`Kourovka1860/Main.lean`](Kourovka1860/Main.lean), line 47:

```lean
/-- Condition (a): `G` is transitive on the non-zero elements of `V`. -/
def TransitiveOnNonzero (G : AddSubgroup (AddAut V)) : Prop :=
  ∀ a b : V, a ≠ 0 → b ≠ 0 → ∃ g ∈ G, g a = b
```

From [`Kourovka1860/Main.lean`](Kourovka1860/Main.lean), line 43:

```lean
/-- A field is locally finite if every finite subset generates a finite subfield. -/
def IsLocallyFiniteField (P : Type v) [Field P] : Prop :=
  ∀ s : Set P, s.Finite → ((Subfield.closure s : Subfield P) : Set P).Finite
```

From [`Kourovka1860/Main.lean`](Kourovka1860/Main.lean), line 66:

```lean
/-- Condition (b) at the element `v` with the field `P`. Here `compl` is `V_v`,
`ψ : H ≃ P*` is an isomorphism of groups and `θ : V_v ≃ P` is the similarity of the two actions. The
map `θ` is any bijection; it is not assumed to be additive. -/
structure FieldLike (G : AddSubgroup (AddAut V)) (v : V) (P : Type v) [Field P] where
  compl : AddSubgroup V
  isCompl : IsCompl (AddSubgroup.zmultiples v) compl
  invariant : ∀ h : stab G v, ∀ w ∈ compl, (h : AddAut V) w ∈ compl
  ψ : stab G v ≃+ Additive Pˣ
  θ : compl ≃ P
  similar : ∀ (h : stab G v) (w : compl),
    θ ⟨(h : AddAut V) w, invariant h w w.2⟩ = ((ψ h).toMul : P) * θ w
```

From [`Kourovka1860/Main.lean`](Kourovka1860/Main.lean), line 51:

```lean
/-- The stabilizer `H` of `v` in `G`. -/
def stab (G : AddSubgroup (AddAut V)) (v : V) : AddSubgroup (AddAut V) where
  carrier := {g | g ∈ G ∧ g v = v}
  zero_mem' := ⟨G.zero_mem, rfl⟩
  add_mem' := by
    rintro a b ⟨ha, hav⟩ ⟨hb, hbv⟩
    exact ⟨G.add_mem ha hb, by rw [AddAut.add_apply, hbv, hav]⟩
  neg_mem' := by
    rintro a ⟨ha, hav⟩
    refine ⟨G.neg_mem ha, ?_⟩
    conv_lhs => rw [← hav]
    exact AddAut.neg_apply_self V a v
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka1860
python3 scripts/check.py Kourovka1860
```
