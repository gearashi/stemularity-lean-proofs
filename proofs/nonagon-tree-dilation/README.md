# nonagon-tree-dilation

**Problem.** [P2502](https://theoremdb.org/statements/P2502)

**In short.** Least dilation of a spanning tree on the corners of a regular nonagon

**Answer.** 2 + 4 cos(π/9).

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`NonagonTree.nonagon_min_dilation` in [`NonagonTreeDilation.lean`](NonagonTreeDilation.lean)

```lean
theorem nonagon_min_dilation (c : Plane) {r : ℝ} (hr : 0 < r) (φ : ℝ) :
    IsLeast {d | ∃ (T : SimpleGraph (Fin 9)) (hT : T.IsTree), dilation (ngon 9 c r φ) T hT = d}
      (2 * sin (4 * π / 9) / sin (π / 9))
```

## Definitions used in the statement

From [`NonagonTreeDilation.lean`](NonagonTreeDilation.lean), line 33:

```lean
/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)
```

From [`NonagonTreeDilation.lean`](NonagonTreeDilation.lean), line 52:

```lean
/-- The dilation of the tree `T`: the maximum over all pairs `u ≠ v` of path length divided by
Euclidean distance. -/
noncomputable def dilation (P : V → Plane) (T : SimpleGraph V) (hT : T.IsTree) : ℝ :=
  ⨆ q : {q : V × V // q.1 ≠ q.2}, treeDist P T hT q.1.1 q.1.2 / dist (P q.1.1) (P q.1.2)
```

From [`NonagonTreeDilation.lean`](NonagonTreeDilation.lean), line 37:

```lean
/-- The vertices of the regular `n`-gon with centre `c`, circumradius `r` and rotation `φ`,
numbered counterclockwise. -/
noncomputable def ngon (n : ℕ) (c : Plane) (r φ : ℝ) (k : Fin n) : Plane :=
  !₂[c 0 + r * cos (φ + 2 * π * k / n), c 1 + r * sin (φ + 2 * π * k / n)]
```

From [`NonagonTreeDilation.lean`](NonagonTreeDilation.lean), line 47:

```lean
/-- `d_T(u,v)`: the Euclidean length of the unique path from `u` to `v` in the tree `T`. -/
noncomputable def treeDist (P : V → Plane) (T : SimpleGraph V) (hT : T.IsTree) (u v : V) : ℝ :=
  walkLength P (hT.existsUnique_path u v).choose
```

From [`NonagonTreeDilation.lean`](NonagonTreeDilation.lean), line 43:

```lean
/-- Euclidean length of a walk when vertex `v` sits at the point `P v`. -/
noncomputable def walkLength (P : V → Plane) {G : SimpleGraph V} {u v : V} (w : G.Walk u v) : ℝ :=
  (w.darts.map fun d => dist (P d.fst) (P d.snd)).sum
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build NonagonTreeDilation
python3 scripts/check.py NonagonTreeDilation
```
