# sts15-pasch-switch-graph

**Problem.** Pasch switches on STS(15)

**In short.** What are the components and diameters of the Pasch-switch graph on the 80 Steiner triple systems of order 15?

**Answer.** Two components, 79 systems with diameter 11 and one alone.

**Earlier and related work.** [TheoremDB P2788](https://theoremdb.org/statements/P2788). Components: P. B. Gibbons (1976). Diameter: S. Nefedov, [SSRN](https://doi.org/10.2139/ssrn.7619659). The file also proves the classification into 80.

## Main theorem

`STS15.pasch_switch_graph_STS15` in [`STS15/Main.lean`](STS15/Main.lean)

```lean
theorem pasch_switch_graph_STS15 :
    Nat.card IsoClass = 80 ∧
    ∃ C₁ C₂ : switchGraph.ConnectedComponent, C₁ ≠ C₂ ∧ (∀ C, C = C₁ ∨ C = C₂) ∧
      C₁.supp.ncard = 79 ∧ C₁.toSimpleGraph.ediam = 11 ∧
      C₂.supp.ncard = 1 ∧ C₂.toSimpleGraph.ediam = 0 ∧
      ∀ S : STS, (⟦S⟧ : IsoClass) ∈ C₂.supp ↔ AntiPasch S
```

## Definitions used in the statement

From [`STS15/Basic.lean`](STS15/Basic.lean), line 68:

```lean
/-- The isomorphism classes of Steiner triple systems of order 15. -/
abbrev IsoClass : Type := Quotient isoSetoid
```

From [`STS15/Basic.lean`](STS15/Basic.lean), line 72:

```lean
/-- The Pasch-switch graph on the isomorphism classes: two different classes are joined when
some Pasch switch turns a member of one into a member of the other. -/
def switchGraph : SimpleGraph IsoClass :=
  SimpleGraph.fromRel fun p q => ∃ S S' : STS, ⟦S⟧ = p ∧ ⟦S'⟧ = q ∧ PaschSwitch S S'
```

From [`STS15/Basic.lean`](STS15/Basic.lean), line 17:

```lean
/-- A Steiner triple system on the 15 points `Fin 15`: a set of 3-element blocks such that
every two distinct points lie together in exactly one block. -/
@[ext] structure STS where
  blocks : Finset (Finset (Fin 15))
  card_three : ∀ B ∈ blocks, B.card = 3
  pair : ∀ x y : Fin 15, x ≠ y → ∃! B, B ∈ blocks ∧ x ∈ B ∧ y ∈ B
```

From [`STS15/Basic.lean`](STS15/Basic.lean), line 37:

```lean
/-- `S` contains no Pasch configuration. -/
def AntiPasch (S : STS) : Prop :=
  ¬ ∃ a b c d e f : Fin 15, [a, b, c, d, e, f].Nodup ∧
    {a, b, c} ∈ S.blocks ∧ {a, d, e} ∈ S.blocks ∧ {f, b, d} ∈ S.blocks ∧ {f, c, e} ∈ S.blocks
```

From [`STS15/Basic.lean`](STS15/Basic.lean), line 30:

```lean
/-- `S'` arises from `S` by one Pasch switch: `S` contains the Pasch configuration
`abc, ade, fbd, fce` on six distinct points, and `S'` is `S` with these four blocks replaced by
`abd, ace, fbc, fde`. -/
def PaschSwitch (S S' : STS) : Prop :=
  ∃ a b c d e f : Fin 15, [a, b, c, d, e, f].Nodup ∧
    {a, b, c} ∈ S.blocks ∧ {a, d, e} ∈ S.blocks ∧ {f, b, d} ∈ S.blocks ∧ {f, c, e} ∈ S.blocks ∧
    S'.blocks = (S.blocks \ {{a, b, c}, {a, d, e}, {f, b, d}, {f, c, e}}) ∪
      {{a, b, d}, {a, c, e}, {f, b, c}, {f, d, e}}
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build STS15
python3 scripts/check.py STS15
```
