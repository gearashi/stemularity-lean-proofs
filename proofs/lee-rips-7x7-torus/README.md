# lee-rips-7x7-torus

**Problem.** [P2510](https://theoremdb.org/statements/P2510)

**In short.** Is the clique complex of (Z/7)² at Lee distance ≤ 2 homotopy equivalent to the torus?

**Answer.** Yes, and for every n ≥ 7.

**Earlier and related work.** H. Adams, A. Adetowubo, H. Barriga-Acosta, Z. Feng and J. Sterling, Mediterr. J. Math. 22 (2025).

## Main theorems

`leeRips_seven` in [`LeeRips074.lean`](LeeRips074.lean)

```lean
theorem leeRips_seven :
    Nonempty (ContinuousMap.HomotopyEquiv
      (realization (cliqueComplex (leeGraph 7 2))).space (Circle × Circle))
```

`leeRips_homotopyEquiv_torus` in [`LeeRips074.lean`](LeeRips074.lean)

```lean
theorem leeRips_homotopyEquiv_torus (n : ℕ) [NeZero n] (hn : 7 ≤ n) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (realization (cliqueComplex (leeGraph n 2))).space (Circle × Circle))
```

## Definitions used in the statement

From [`LeeRips074.lean`](LeeRips074.lean), line 59:

```lean
/-- The geometric realization of a finite abstract simplicial complex, as a geometric simplicial
complex in `ℝ^W`: the vertex `w` is the standard basis vector `e_w`. -/
def realization {W : Type*} [Fintype W] [DecidableEq W] (K : AbstractSimplicialComplex W) :
    Geometry.SimplicialComplex ℝ (W → ℝ) :=
  Geometry.SimplicialComplex.ofAffineIndependent
    (K.toPreAbstractSimplicialComplex.map fun w => (Pi.single w 1 : W → ℝ)) (by
      have h : LinearIndependent ℝ fun w : W => (Pi.single w 1 : W → ℝ) :=
        Pi.linearIndependent_single_one W ℝ
      refine h.affineIndependent.range.mono fun x hx => ?_
      simp only [Set.mem_iUnion, Finset.mem_coe] at hx
      obtain ⟨_, ⟨_, _, rfl⟩, hx⟩ := hx
      grind)
```

From [`LeeRips074.lean`](LeeRips074.lean), line 51:

```lean
/-- The clique complex of a graph: its faces are the nonempty finite cliques. -/
def cliqueComplex {W : Type*} (G : SimpleGraph W) : AbstractSimplicialComplex W where
  faces := {s | s.Nonempty ∧ G.IsClique s}
  isRelLowerSet_faces := fun _ hs =>
    ⟨hs.1, fun _ hts ht => ⟨ht, hs.2.subset (Finset.coe_subset.2 hts)⟩⟩
  singleton_mem := fun v => ⟨Finset.singleton_nonempty v, by simp⟩
```

From [`LeeRips074.lean`](LeeRips074.lean), line 47:

```lean
/-- The graph on `(ℤ/n)²` joining two different points when their Lee distance is at most `k`. -/
def leeGraph (n k : ℕ) : SimpleGraph (ZMod n × ZMod n) :=
  SimpleGraph.fromRel fun u v => leeDist u v ≤ k
```

From [`LeeRips074.lean`](LeeRips074.lean), line 44:

```lean
/-- Lee distance on `(ℤ/n)²`: the sum of the two circular distances. -/
def leeDist {n : ℕ} (u v : ZMod n × ZMod n) : ℕ := circDist u.1 v.1 + circDist u.2 v.2
```

From [`LeeRips074.lean`](LeeRips074.lean), line 40:

```lean
/-- Circular distance of two residues `a`, `b` modulo `n`: `min(|a - b|, n - |a - b|)`,
computed with the representatives `0, ..., n - 1`. -/
def circDist {n : ℕ} (a b : ZMod n) : ℕ :=
  min ((a.val : ℤ) - b.val).natAbs (n - ((a.val : ℤ) - b.val).natAbs)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build LeeRips074
python3 scripts/check.py LeeRips074
```
