# spanning-tree-leaves-grid

**Problem.** [P3692](https://theoremdb.org/statements/P3692)

**In short.** Expected number of leaves of a uniform spanning tree of the 12 × 12 grid

**Answer.** An exact fraction, about 41.8751.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`GridLeaves.expected_leaves` in [`GridLeaves/Grid.lean`](GridLeaves/Grid.lean)

```lean
theorem expected_leaves :
    (∑ T ∈ spanningTrees grid, (#{v | T.degree v = 1} : ℚ)) / #(spanningTrees grid)
      = 1746310293104059381794906204250678414199423 / 41702805208293647370942237242080662576000
```

## Definitions used in the statement

From [`GridLeaves/Basic.lean`](GridLeaves/Basic.lean), line 316:

```lean
/-- All spanning trees of `G`: the trees on the same vertices whose edges are edges of `G`. -/
noncomputable def spanningTrees : Finset (SimpleGraph V) := {T | T ≤ G ∧ T.IsTree}
```

From [`GridLeaves/Grid.lean`](GridLeaves/Grid.lean), line 22:

```lean
/-- The 12 x 12 grid graph: the box product of two paths with twelve vertices. -/
abbrev grid : SimpleGraph Vtx := pathGraph 12 □ pathGraph 12
```

From [`GridLeaves/Grid.lean`](GridLeaves/Grid.lean), line 19:

```lean
/-- Vertices of the 12 x 12 grid. -/
abbrev Vtx := Fin 12 × Fin 12
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build GridLeaves
python3 scripts/check.py GridLeaves
```
