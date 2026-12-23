# porton-reloids-idempotent

**Problem.** [Open Problem Garden](https://www.openproblemgarden.org/)

**In short.** Is S(S(f)) = S(f) for every endoreloid f (V. Porton)?

**Answer.** No.

**Earlier and related work.** [Left to Solve](https://github.com/lefttosolve2/open-math-agents) has a separate Lean disproof.

## Main theorem

`Porton.not_S_idempotent` in [`PortonReloids.lean`](PortonReloids.lean)

```lean
theorem not_S_idempotent : ¬ ∀ (U : Type u) (f : Endoreloid U), S (S f) = S f
```

## Definitions used in the statement

From [`PortonReloids.lean`](PortonReloids.lean), line 43:

```lean
/-- An endoreloid on `U` is a filter on `U × U`. -/
abbrev Endoreloid (U : Type u) := Filter (U × U)
```

From [`PortonReloids.lean`](PortonReloids.lean), line 61:

```lean
/-- `S(f) = f⁰ ⊔ f ⊔ f² ⊔ …` (Definition 11.6). -/
def S (f : Endoreloid U) : Endoreloid U := ⨆ n, pow f n
```

From [`PortonReloids.lean`](PortonReloids.lean), line 56:

```lean
/-- Powers: `f⁰` is the identity reloid and `fⁿ⁺¹ = f ∘ fⁿ`. -/
def pow (f : Endoreloid U) : ℕ → Endoreloid U
  | 0 => 𝓟 (idRel U)
  | n + 1 => comp f (pow f n)
```

From [`PortonReloids.lean`](PortonReloids.lean), line 50:

```lean
/-- The identity relation. -/
def idRel (U : Type u) : Set (U × U) := {p | p.1 = p.2}
```

From [`PortonReloids.lean`](PortonReloids.lean), line 53:

```lean
/-- Composition of reloids (Definition 7.11). -/
def comp (g f : Endoreloid U) : Endoreloid U := ⨅ F ∈ f, ⨅ G ∈ g, 𝓟 (relComp G F)
```

From [`PortonReloids.lean`](PortonReloids.lean), line 46:

```lean
/-- Composition of binary relations, `F` acting first. -/
def relComp (G F : Set (U × U)) : Set (U × U) :=
  {p | ∃ y, (p.1, y) ∈ F ∧ (y, p.2) ∈ G}
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build PortonReloids
python3 scripts/check.py PortonReloids
```
