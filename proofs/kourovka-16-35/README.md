# kourovka-16-35

**Problem.** Kourovka Notebook 16.35 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Is every finitely presented soluble group nilpotent-by-nilpotent-by-finite?

**Answer.** No; for every prime p a group of derived length 3.

**Earlier and related work.** V. V. Bludov (letter of 2007, cited in the Notebook). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof.

## Main theorems

`Kourovka1635.kourovka_16_35` in [`Kourovka1635.lean`](Kourovka1635.lean)

```lean
theorem kourovka_16_35 :
    (¬ ∀ (G : Type) [Group G], Group.IsFinitelyPresented G → Group.IsSolvable G →
        MetanilpotentByFinite G) ∧
    (¬ ∀ (G : Type) [Group G], Group.IsFinitelyPresented G → Group.IsSolvable G →
        NilpotentByNilpotentByFinite G)
```

`Kourovka1635.bludov` in [`Kourovka1635.lean`](Kourovka1635.lean)

```lean
theorem bludov (p : ℕ) [Fact p.Prime] :
    Group.IsFinitelyPresented (Bludov p) ∧
      Subgroup.derivedSeries (Bludov p) 3 = ⊥ ∧ Subgroup.derivedSeries (Bludov p) 2 ≠ ⊥ ∧
      ¬ VirtuallyMetanilpotent (Bludov p)
```

## Definitions used in the statement

From [`Kourovka1635.lean`](Kourovka1635.lean), line 69:

```lean
/-- (Nilpotent-by-nilpotent)-by-finite, with a normal subgroup of finite index. -/
def MetanilpotentByFinite (G : Type*) [Group G] : Prop :=
  ∃ M : Subgroup G, M.Normal ∧ M.FiniteIndex ∧
    ∃ N : Subgroup M, ∃ _ : N.Normal, Group.IsNilpotent N ∧ Group.IsNilpotent (M ⧸ N)
```

From [`Kourovka1635.lean`](Kourovka1635.lean), line 74:

```lean
/-- Nilpotent-by-(nilpotent-by-finite). -/
def NilpotentByNilpotentByFinite (G : Type*) [Group G] : Prop :=
  ∃ N : Subgroup G, ∃ _ : N.Normal, Group.IsNilpotent N ∧
    ∃ M : Subgroup (G ⧸ N), M.Normal ∧ M.FiniteIndex ∧ Group.IsNilpotent M
```

From [`Kourovka1635.lean`](Kourovka1635.lean), line 60:

```lean
/-- Bludov's group. -/
abbrev Bludov (p : ℕ) : Type := PresentedGroup (relators p)
```

From [`Kourovka1635.lean`](Kourovka1635.lean), line 64:

```lean
/-- Metanilpotent-by-finite, in the weakest form: some subgroup of finite index (not required to be
normal) has a normal nilpotent subgroup with nilpotent quotient. -/
def VirtuallyMetanilpotent (G : Type*) [Group G] : Prop :=
  ∃ M : Subgroup G, M.FiniteIndex ∧
    ∃ N : Subgroup M, ∃ _ : N.Normal, Group.IsNilpotent N ∧ Group.IsNilpotent (M ⧸ N)
```

From [`Kourovka1635.lean`](Kourovka1635.lean), line 56:

```lean
/-- The relators as elements of the free group on `a, b, c, d = 0, 1, 2, 3`. -/
def relators (p : ℕ) : Set (FreeGroup (Fin 4)) :=
  Set.range (relatorList p (FreeGroup.of 0) (FreeGroup.of 1) (FreeGroup.of 2) (FreeGroup.of 3))
```

From [`Kourovka1635.lean`](Kourovka1635.lean), line 49:

```lean
/-- The corresponding relators `lhs * rhs⁻¹`. -/
def relatorList (p : ℕ) (a b c d : G) : Fin 7 → G :=
  ![rconj b a * (b ^ p)⁻¹, rconj c a * (c ^ p)⁻¹, rconj d a * d⁻¹, rconj c b * c⁻¹,
    rconj d c * (d * rconj d b)⁻¹, rcomm d (rconj d b), d ^ p]
```

From [`Kourovka1635.lean`](Kourovka1635.lean), line 38:

```lean
/-- The Notebook's `x^y = y⁻¹ x y`. -/
def rconj (x y : G) : G := y⁻¹ * x * y
```

From [`Kourovka1635.lean`](Kourovka1635.lean), line 41:

```lean
/-- The Notebook's `[x, y] = x⁻¹ y⁻¹ x y`. -/
def rcomm (x y : G) : G := x⁻¹ * y⁻¹ * x * y
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka1635
python3 scripts/check.py Kourovka1635
```
