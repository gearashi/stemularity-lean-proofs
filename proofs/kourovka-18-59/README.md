# kourovka-18-59

**Problem.** Kourovka Notebook 18.59 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Is there a periodic group with all involutions conjugate and every involution centralizer C₂ × L₂(P), P infinite locally finite of characteristic 2?

**Answer.** No.

**Earlier and related work.** K. Muliarchyk (preprint, 2026). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof.

## Main theorem

`Kourovka1859.kourovka_18_59` in [`Kourovka1859.lean`](Kourovka1859.lean)

```lean
theorem kourovka_18_59 :
    ¬ ∃ (G : Type u) (_ : Group G),
      (∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n = 1) ∧
      (∃ i : G, orderOf i = 2) ∧
      (∀ i j : G, orderOf i = 2 → orderOf j = 2 → ∃ g : G, g * i * g⁻¹ = j) ∧
      ∀ i : G, orderOf i = 2 →
        ∃ (P : Type v) (_ : Field P), CharP P 2 ∧ Infinite P ∧ IsLocallyFiniteField P ∧
          Nonempty (Subgroup.centralizer {i} ≃*
            Subgroup.zpowers i × ProjectiveSpecialLinearGroup (Fin 2) P)
```

## Definitions used in the statement

From [`Kourovka1859.lean`](Kourovka1859.lean), line 536:

```lean
/-- A field is locally finite when every finite subset generates a finite subfield. -/
def IsLocallyFiniteField (P : Type v) [Field P] : Prop :=
  ∀ s : Finset P, Finite (Subfield.closure (s : Set P))
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka1859
python3 scripts/check.py Kourovka1859
```
