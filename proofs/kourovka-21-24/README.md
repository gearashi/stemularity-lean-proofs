# kourovka-21-24

**Problem.** Kourovka Notebook 21.24 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** If the power graph of a finite group is a cograph, is it chordal?

**Answer.** Yes, for infinite groups too.

**Earlier and related work.** M. Rundström (note, January 2026), then W. van Doorn, E. Judin, P. Monticone and D. Morrison, [arXiv:2607.17477](https://arxiv.org/abs/2607.17477), Theorem 7.1.

## Main theorems

`Kourovka2124.kourovka_21_24` in [`PowerGraph2124.lean`](PowerGraph2124.lean)

```lean
theorem kourovka_21_24 :
    ∀ (G : Type*) [Group G] [Finite G], IsCograph (powerGraph G) → IsChordal (powerGraph G)
```

`Kourovka2124.isChordal_of_isCograph` in [`PowerGraph2124.lean`](PowerGraph2124.lean)

```lean
theorem isChordal_of_isCograph (G : Type*) [Group G] (h : IsCograph (powerGraph G)) :
    IsChordal (powerGraph G)
```

## Definitions used in the statement

From [`PowerGraph2124.lean`](PowerGraph2124.lean), line 33:

```lean
/-- A cograph: no induced subgraph isomorphic to the path with 4 vertices.
`H ↪g Γ` is the type of graph embeddings, which preserve both edges and non-edges, so its
members are exactly the isomorphisms of `H` with induced subgraphs of `Γ`. -/
def IsCograph {V : Type*} (Γ : SimpleGraph V) : Prop :=
  IsEmpty (SimpleGraph.pathGraph 4 ↪g Γ)
```

From [`PowerGraph2124.lean`](PowerGraph2124.lean), line 25:

```lean
/-- The power graph `P(G)`: distinct `x`, `y` are joined when `x ∈ ⟨y⟩` or `y ∈ ⟨x⟩`. -/
def powerGraph (G : Type*) [Group G] : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x ∈ zpowers y ∨ y ∈ zpowers x)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
```

From [`PowerGraph2124.lean`](PowerGraph2124.lean), line 37:

```lean
/-- A chordal graph: no induced cycle with `n` vertices, for every `n ≥ 4`. -/
def IsChordal {V : Type*} (Γ : SimpleGraph V) : Prop :=
  ∀ n : ℕ, 4 ≤ n → IsEmpty (SimpleGraph.cycleGraph n ↪g Γ)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build PowerGraph2124
python3 scripts/check.py PowerGraph2124
```
