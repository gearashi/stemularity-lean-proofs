# threshold-3-of-6-circuits

**Problem.** [P2602](https://theoremdb.org/statements/P2602)

**In short.** Multiplicative complexity of "at least 3 of 6"

**Answer.** 4.

**Earlier and related work.** J. Boyar and R. Peralta, [Theoret. Comput. Sci. 396 (2008)](https://doi.org/10.1016/j.tcs.2008.01.030).

## Main theorem

`Threshold63.theoremdb_P2602` in [`Threshold63.lean`](Threshold63.lean)

```lean
theorem theoremdb_P2602 :
    IsLeast {k | ∃ c : Circuit, c.WellFormed ∧ c.Computes thr ∧ c.andCount = k} 4
```

## Definitions used in the statement

From [`Threshold63.lean`](Threshold63.lean), line 446:

```lean
structure Circuit where
  gates : List Gate
  out : ℕ
```

From [`Threshold63.lean`](Threshold63.lean), line 459:

```lean
def Circuit.WellFormed (c : Circuit) : Prop :=
  (∀ t (h : t < c.gates.length), (c.gates[t]'h).reads (6 + t)) ∧ c.out < 6 + c.gates.length
```

From [`Threshold63.lean`](Threshold63.lean), line 467:

```lean
/-- The circuit computes `f`: on every input x, the output wire carries f x. -/
def Circuit.Computes (c : Circuit) (f : Vec → F) : Prop :=
  ∀ x : Vec, (run (List.ofFn x) c.gates).getD c.out 0 = f x
```

From [`Threshold63.lean`](Threshold63.lean), line 286:

```lean
/-- The six-input threshold-at-least-three function. -/
def thr (x : Vec) : F := if 3 ≤ (Finset.univ.filter fun i => x i = 1).card then 1 else 0
```

From [`Threshold63.lean`](Threshold63.lean), line 464:

```lean
def Circuit.andCount (c : Circuit) : ℕ := c.gates.countP Gate.isAnd
```

From [`Threshold63.lean`](Threshold63.lean), line 425:

```lean
/-- A gate: the constant 1, or XOR / AND of two earlier wires (given by their indices). -/
inductive Gate where
  | one : Gate
  | xor (i j : ℕ) : Gate
  | and (i j : ℕ) : Gate
  deriving DecidableEq, Repr
```

From [`Threshold63.lean`](Threshold63.lean), line 451:

```lean
/-- Gate number t may only read wires 0 .. 6 + t - 1, and the output wire exists. -/
def Gate.reads (n : ℕ) : Gate → Prop
  | .one => True
  | .xor i j => i < n ∧ j < n
  | .and i j => i < n ∧ j < n
```

From [`Threshold63.lean`](Threshold63.lean), line 240:

```lean
abbrev Vec := Fin 6 → F
```

From [`Threshold63.lean`](Threshold63.lean), line 36:

```lean
abbrev F := ZMod 2
```

From [`Threshold63.lean`](Threshold63.lean), line 442:

```lean
/-- Run a program: append the value of each gate to the list of wire values. -/
def run {R : Type} [CommRing R] (ws : List R) : List Gate → List R
  | [] => ws
  | g :: p => run (ws ++ [g.eval ws]) p
```

From [`Threshold63.lean`](Threshold63.lean), line 431:

```lean
def Gate.isAnd : Gate → Bool
  | .and _ _ => true
  | _ => false
```

From [`Threshold63.lean`](Threshold63.lean), line 436:

```lean
/-- The value of a gate, given the values of the wires so far (a missing wire reads as 0). -/
def Gate.eval {R : Type} [CommRing R] (ws : List R) : Gate → R
  | .one => 1
  | .xor i j => ws.getD i 0 + ws.getD j 0
  | .and i j => ws.getD i 0 * ws.getD j 0
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Threshold63
python3 scripts/check.py Threshold63
```
