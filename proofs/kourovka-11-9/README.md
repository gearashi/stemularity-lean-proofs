# kourovka-11-9

**Problem.** Kourovka Notebook 11.9 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Is there a non-soluble finite group whose permutation-type characters are linearly independent?

**Answer.** No; they are independent exactly for cyclic groups.

**Earlier and related work.** M. Brescia, E. Ingrosso and M. Trombetti, [arXiv:2608.16957](https://arxiv.org/abs/2608.16957). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof.

## Main theorems

`Kourovka119.kourovka_11_9` in [`Kourovka119.lean`](Kourovka119.lean)

```lean
theorem kourovka_11_9 :
    ¬ ∃ (G : Type) (_ : Group G) (_ : Fintype G), ¬ Group.IsSolvable G ∧
      ∃ R : Set (Subgroup G), IsRepSet R ∧ LinearIndepOn ℂ id (indTriv '' R)
```

`Kourovka119.set_iff_isCyclic` in [`Kourovka119.lean`](Kourovka119.lean)

```lean
theorem set_iff_isCyclic {R : Set (Subgroup G)} (hR : IsRepSet R) :
    LinearIndepOn ℂ id (indTriv '' R) ↔ IsCyclic G
```

## Definitions used in the statement

From [`Kourovka119.lean`](Kourovka119.lean), line 39:

```lean
/-- `R` contains exactly one member of each conjugacy class of subgroups of `G`. -/
def IsRepSet {G : Type*} [Group G] (R : Set (Subgroup G)) : Prop :=
  ∀ H : Subgroup G, ∃! K, K ∈ R ∧ SubConj H K
```

From [`Kourovka119.lean`](Kourovka119.lean), line 31:

```lean
/-- The character of `G` induced by the trivial character of `H`, by the standard formula. -/
noncomputable def indTriv {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (g : G) : ℂ :=
  (Nat.card H : ℂ)⁻¹ * ∑ x : G, if x⁻¹ * g * x ∈ H then (1 : ℂ) else 0
```

From [`Kourovka119.lean`](Kourovka119.lean), line 35:

```lean
/-- `H` and `K` are conjugate subgroups. -/
def SubConj {G : Type*} [Group G] (H K : Subgroup G) : Prop :=
  ∃ a : G, H.map (MulAut.conj a).toMonoidHom = K
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka119
python3 scripts/check.py Kourovka119
```
