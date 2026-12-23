# kourovka-18-48

**Problem.** Kourovka Notebook 18.48 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Do only finitely many integers occur as orders of products of two class transpositions?

**Answer.** Yes; every finite order divides 840, and 840 occurs.

**Earlier and related work.** A. Iskra, [arXiv:2610.01793](https://arxiv.org/abs/2610.01793). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof.

## Main theorems

`Kourovka1848.kourovka_18_48` in [`Kourovka1848.lean`](Kourovka1848.lean)

```lean
theorem kourovka_18_48 : orders.Finite
```

`Kourovka1848.kourovka_18_48_max` in [`Kourovka1848.lean`](Kourovka1848.lean)

```lean
theorem kourovka_18_48_max : IsGreatest orders 840
```

`Kourovka1848.orderOf_dvd_840` in [`Kourovka1848.lean`](Kourovka1848.lean)

```lean
theorem orderOf_dvd_840 {σ τ : Equiv.Perm ℤ} (hσ : IsClassTransposition σ)
    (hτ : IsClassTransposition τ) (hfin : IsOfFinOrder (σ * τ)) : orderOf (σ * τ) ∣ 840
```

## Definitions used in the statement

From [`Kourovka1848.lean`](Kourovka1848.lean), line 712:

```lean
/-- The set of the integers that occur as orders of products of two class transpositions. -/
def orders : Set ℕ :=
  {n | 0 < n ∧ ∃ σ τ : Equiv.Perm ℤ, IsClassTransposition σ ∧ IsClassTransposition τ ∧
    orderOf (σ * τ) = n}
```

From [`Kourovka1848.lean`](Kourovka1848.lean), line 49:

```lean
/-- `τ` is a class transposition. -/
def IsClassTransposition (τ : Equiv.Perm ℤ) : Prop :=
  ∃ r₁ m₁ r₂ m₂ : ℤ, IsCT τ r₁ m₁ r₂ m₂
```

From [`Kourovka1848.lean`](Kourovka1848.lean), line 40:

```lean
/-- `τ` is the class transposition `τ_{r₁(m₁), r₂(m₂)}` of Kourovka 17.57. -/
structure IsCT (τ : Equiv.Perm ℤ) (r₁ m₁ r₂ m₂ : ℤ) : Prop where
  range₁ : 0 ≤ r₁ ∧ r₁ < m₁
  range₂ : 0 ≤ r₂ ∧ r₂ < m₂
  disj : cls r₁ m₁ ∩ cls r₂ m₂ = ∅
  map₁ : ∀ k : ℤ, τ (r₁ + k * m₁) = r₂ + k * m₂
  map₂ : ∀ k : ℤ, τ (r₂ + k * m₂) = r₁ + k * m₁
  fix : ∀ x : ℤ, x ∉ cls r₁ m₁ → x ∉ cls r₂ m₂ → τ x = x
```

From [`Kourovka1848.lean`](Kourovka1848.lean), line 37:

```lean
/-- The residue class `r(m) = {r + k m | k ∈ ℤ}`. -/
def cls (r m : ℤ) : Set ℤ := {x | ∃ k : ℤ, x = r + k * m}
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka1848
python3 scripts/check.py Kourovka1848
```
