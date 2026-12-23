# kourovka-20-90

**Problem.** Kourovka Notebook 20.90 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Is there a finitely generated infinite profinite group, not prosoluble, whose centralizers are all pronilpotent?

**Answer.** Yes.

**Earlier and related work.** M. Kinyon and J. Urban, [Results on problems from the Kourovka Notebook](https://kourovkanotebookorg.wordpress.com/wp-content/uploads/2026/09/kourovka-mathematics.pdf). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof.

## Main theorem

`Kourovka2090.kourovka_20_90` in [`Kourovka2090.lean`](Kourovka2090.lean)

```lean
theorem kourovka_20_90 :
    ∃ G : ProfiniteGrp.{0},
      (∃ s : Finset G, (Subgroup.closure (s : Set G)).topologicalClosure = ⊤) ∧ Infinite G ∧
      IsCNGroup G ∧ ¬ IsProsoluble G
```

## Definitions used in the statement

From [`Kourovka2090.lean`](Kourovka2090.lean), line 40:

```lean
/-- A CN-group: the centralizer of every non-trivial element is pronilpotent (as a topological
group with the subspace topology). -/
def IsCNGroup (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ g : G, g ≠ 1 → IsPronilpotent (Subgroup.centralizer {g})
```

From [`Kourovka2090.lean`](Kourovka2090.lean), line 35:

```lean
/-- A topological group is prosoluble when all its quotients by open normal subgroups are
soluble. -/
def IsProsoluble (H : Type*) [Group H] [TopologicalSpace H] : Prop :=
  ∀ (N : Subgroup H) [N.Normal], IsOpen (N : Set H) → Group.IsSolvable (H ⧸ N)
```

From [`Kourovka2090.lean`](Kourovka2090.lean), line 30:

```lean
/-- A topological group is pronilpotent when all its quotients by open normal subgroups are
nilpotent. For profinite groups this is the usual notion (inverse limit of finite nilpotent
groups). -/
def IsPronilpotent (H : Type*) [Group H] [TopologicalSpace H] : Prop :=
  ∀ (N : Subgroup H) [N.Normal], IsOpen (N : Set H) → Group.IsNilpotent (H ⧸ N)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka2090
python3 scripts/check.py Kourovka2090
```
