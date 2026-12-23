# obdd-middle-bit-6

**Problem.** [P2572](https://theoremdb.org/statements/P2572)

**In short.** Least size of a binary decision diagram, over all variable orders, for the middle bit of 6-bit multiplication

**Answer.** 134 inner nodes.

**Earlier and related work.** Answered before at TheoremDB; the value 136 with sinks is in [OEIS A324585](https://oeis.org/A324585).

## Main theorem

`MiddleBitOBDD.minimum_reduced_obdd_middleBit` in [`MiddleBitOBDD/Main.lean`](MiddleBitOBDD/Main.lean)

```lean
theorem minimum_reduced_obdd_middleBit :
    IsLeast {m : ℕ | ∃ (ord : Var ≃ Fin 12) (B : OBDD ord m), B.Reduced ∧ B.Computes middleBit}
      134
```

## Definitions used in the statement

From [`MiddleBitOBDD/Main.lean`](MiddleBitOBDD/Main.lean), line 22:

```lean
/-- The twelve input variables: `Sum.inl i` is `x_i`, `Sum.inr i` is `y_i`. -/
abbrev Var : Type := Fin 6 ⊕ Fin 6
```

From [`MiddleBitOBDD/Basic.lean`](MiddleBitOBDD/Basic.lean), line 22:

```lean
/-- An ordered binary decision diagram with exactly `m` nonterminal nodes, numbered by `Fin m`.
`ord v` is the position of the variable `v` in the variable order.  An edge goes either to a
nonterminal node (`Sum.inl`) or to one of the two sinks (`Sum.inr`). -/
structure OBDD (ord : V ≃ Fin n) (m : ℕ) where
  /-- the variable tested at a node -/
  var : Fin m → V
  /-- where to go when the tested variable is `0` -/
  lo : Fin m → Fin m ⊕ Bool
  /-- where to go when the tested variable is `1` -/
  hi : Fin m → Fin m ⊕ Bool
  /-- the start node -/
  root : Fin m ⊕ Bool
  /-- along every edge the position of the tested variable strictly increases -/
  ordered : ∀ u w, lo u = Sum.inl w ∨ hi u = Sum.inl w → ord (var u) < ord (var w)
```

From [`MiddleBitOBDD/Basic.lean`](MiddleBitOBDD/Basic.lean), line 56:

```lean
/-- A diagram is reduced if no test is redundant, no two nodes are copies of each other, and
every node is reachable. -/
structure Reduced (B : OBDD ord m) : Prop where
  no_redundant : ∀ u, B.lo u ≠ B.hi u
  no_duplicate : ∀ u w, B.var u = B.var w → B.lo u = B.lo w → B.hi u = B.hi w → u = w
  reachable : ∀ u, B.Reach (Sum.inl u)
```

From [`MiddleBitOBDD/Basic.lean`](MiddleBitOBDD/Basic.lean), line 45:

```lean
/-- The diagram computes the Boolean function `f`. -/
def Computes (B : OBDD ord m) (f : (V → Bool) → Bool) : Prop :=
  ∀ a, B.Eval a B.root (f a)
```

From [`MiddleBitOBDD/Main.lean`](MiddleBitOBDD/Main.lean), line 28:

```lean
/-- The middle bit `⌊X * Y / 2 ^ 5⌋ mod 2` of the product of two 6-bit numbers `X` and `Y`. -/
def middleBit (a : Var → Bool) : Bool :=
  decide (value (fun i => a (Sum.inl i)) * value (fun i => a (Sum.inr i)) / 2 ^ 5 % 2 = 1)
```

From [`MiddleBitOBDD/Basic.lean`](MiddleBitOBDD/Basic.lean), line 49:

```lean
/-- `B.Reach t`: the node or sink `t` can be reached from the root along edges. -/
inductive Reach (B : OBDD ord m) : Fin m ⊕ Bool → Prop
  | root : Reach B B.root
  | lo (u : Fin m) : Reach B (Sum.inl u) → Reach B (B.lo u)
  | hi (u : Fin m) : Reach B (Sum.inl u) → Reach B (B.hi u)
```

From [`MiddleBitOBDD/Basic.lean`](MiddleBitOBDD/Basic.lean), line 39:

```lean
/-- `B.Eval a t b`: started at `t`, the input `a` is led to the sink `b`. -/
inductive Eval (B : OBDD ord m) (a : V → Bool) : Fin m ⊕ Bool → Bool → Prop
  | sink (b : Bool) : Eval B a (Sum.inr b) b
  | node (u : Fin m) (b : Bool) :
      Eval B a (if a (B.var u) then B.hi u else B.lo u) b → Eval B a (Sum.inl u) b
```

From [`MiddleBitOBDD/Main.lean`](MiddleBitOBDD/Main.lean), line 25:

```lean
/-- The number with binary digits `b 0, ..., b 5` (`b 0` is the lowest digit). -/
def value (b : Fin 6 → Bool) : ℕ := ∑ i : Fin 6, if b i then 2 ^ (i : ℕ) else 0
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build MiddleBitOBDD
python3 scripts/check.py MiddleBitOBDD
```
