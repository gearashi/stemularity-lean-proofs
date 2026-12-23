# ryser-four-partite

**Problem.** Ryser's conjecture, r = 4, ν = 2

**In short.** Does every 4-partite 4-uniform hypergraph with matching number 2 have a cover of 6 vertices?

**Answer.** Yes.

**Earlier and related work.** P. White, [arXiv:2609.14281](https://arxiv.org/abs/2609.14281); K. Kitamura has a [Lean proof](https://github.com/KitaKen1/ryser-4partite-nu3) of the case ν = 3. Google DeepMind has a separate Lean proof in [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2609.14281).

## Main theorem

`RyserFourTwo.ryser_four_two` in [`RyserFourTwo.lean`](RyserFourTwo.lean)

```lean
theorem ryser_four_two {V : Fin 4 → Type*} (H : Finset (Edge V))
    (hν : IsGreatest {n | ∃ M ⊆ H, IsMatching M ∧ M.card = n} 2) :
    ∃ K : Finset (Σ i, V i), IsCover H K ∧ K.card ≤ 6
```

## Definitions used in the statement

From [`RyserFourTwo.lean`](RyserFourTwo.lean), line 399:

```lean
/-- An edge of a 4-partite 4-uniform hypergraph with classes `V 0, V 1, V 2, V 3`. -/
abbrev Edge (V : Fin 4 → Type*) : Type _ := (i : Fin 4) → V i
```

From [`RyserFourTwo.lean`](RyserFourTwo.lean), line 402:

```lean
/-- `M` is a matching: different members differ in every class. -/
def IsMatching {V : Fin 4 → Type*} (M : Finset (Edge V)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ∀ i, e i ≠ f i
```

From [`RyserFourTwo.lean`](RyserFourTwo.lean), line 406:

```lean
/-- `K` is a vertex cover of `H`: every edge has a vertex in `K`. -/
def IsCover {V : Fin 4 → Type*} (H : Finset (Edge V)) (K : Finset (Σ i, V i)) : Prop :=
  ∀ e ∈ H, ∃ i, (⟨i, e i⟩ : Σ i, V i) ∈ K
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build RyserFourTwo
python3 scripts/check.py RyserFourTwo
```
