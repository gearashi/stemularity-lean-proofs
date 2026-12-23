# knight-domination-3xn

**Problem.** [P2556](https://theoremdb.org/statements/P2556)

**In short.** Does the domination number of 3 × n knight graphs satisfy g(n+6) = g(n) + 4?

**Answer.** Yes, for every n ≥ 9.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`Knight073.knight_domination_period_six` in [`Knight073.lean`](Knight073.lean)

```lean
theorem knight_domination_period_six (n : ℕ) (hn : 9 ≤ n) :
    dominationNumber (knightGraph 3 (n + 6)) = dominationNumber (knightGraph 3 n) + 4
```

## Definitions used in the statement

From [`Knight073.lean`](Knight073.lean), line 53:

```lean
/-- The domination number: the least size of a dominating set. -/
noncomputable def dominationNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, IsDominating G D ∧ D.card = k}
```

From [`Knight073.lean`](Knight073.lean), line 24:

```lean
/-- The knight's graph on `m` rows and `n` columns. -/
def knightGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj p q :=
    ((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧
      (p.2.val + 2 = q.2.val ∨ q.2.val + 2 = p.2.val)) ∨
    ((p.1.val + 2 = q.1.val ∨ q.1.val + 2 = p.1.val) ∧
      (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val))
  symm := ⟨by intro p q h; omega⟩
  loopless := ⟨by intro p h; omega⟩
```

From [`Knight073.lean`](Knight073.lean), line 45:

```lean
/-- `D` is a dominating set of `G`: each vertex lies in `D` or has a neighbour in `D`. -/
def IsDominating {V : Type*} (G : SimpleGraph V) (D : Finset V) : Prop :=
  ∀ v, v ∈ D ∨ ∃ w ∈ D, G.Adj v w
```

From [`Knight073.lean`](Knight073.lean), line 253:

```lean
/-- Table entry of the window `(a, b, c, d)`. -/
def val (T a b c d : ℕ) : ℕ :=
  dig T (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul a 8) b) 8) c) 8) d)
```

From [`Knight073.lean`](Knight073.lean), line 111:

```lean
/-- Hexadecimal digit number `i` of `T`. -/
def dig (T i : ℕ) : ℕ := Nat.land (Nat.shiftRight T (Nat.mul 4 i)) 15
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Knight073
python3 scripts/check.py Knight073
```
