# decision-tree-connectivity-6

**Problem.** [P2570](https://theoremdb.org/statements/P2570)

**In short.** Least number of leaves of a decision tree for connectivity of 6-vertex graphs

**Answer.** 1,693.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`Conn6.minimum_leaves_connectivity_six` in [`Conn6/Answer.lean`](Conn6/Answer.lean)

```lean
theorem minimum_leaves_connectivity_six :
    IsLeast {n | ∃ t : DTree (Fin 6), t.DecidesConnectivity ∧ t.leaves = n} 1693
```

## Definitions used in the statement

From [`Conn6/Statement.lean`](Conn6/Statement.lean), line 20:

```lean
/-- A deterministic decision tree whose queries are pairs of distinct vertices.
`query a b _ t₀ t₁` asks whether `ab` is an edge and continues with `t₀` if it is
absent and with `t₁` if it is present. -/
inductive DTree (V : Type) where
  | leaf (answer : Bool)
  | query (a b : V) (hab : a ≠ b) (absent present : DTree V)
```

From [`Conn6/Statement.lean`](Conn6/Statement.lean), line 40:

```lean
/-- The tree answers correctly on every graph. -/
def DecidesConnectivity (t : DTree V) : Prop :=
  ∀ G : SimpleGraph V, t.output G = true ↔ G.Connected
```

From [`Conn6/Statement.lean`](Conn6/Statement.lean), line 29:

```lean
/-- The number of leaves. -/
def leaves : DTree V → ℕ
  | leaf _ => 1
  | query _ _ _ t₀ t₁ => t₀.leaves + t₁.leaves
```

From [`Conn6/Statement.lean`](Conn6/Statement.lean), line 35:

```lean
/-- The answer of the tree on the graph `G`. -/
noncomputable def output : DTree V → SimpleGraph V → Bool
  | leaf b, _ => b
  | query a b _ t₀ t₁, G => if G.Adj a b then t₁.output G else t₀.output G
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Conn6
python3 scripts/check.py Conn6
```
