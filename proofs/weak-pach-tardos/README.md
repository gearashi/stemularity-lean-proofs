# weak-pach-tardos

**Problem.** Weak Pach–Tardos conjecture

**In short.** Is Ex(n, P) ≤ n^(1+o(1)) for every acyclic 0-1 pattern P?

**Answer.** Yes, even n·2^(C√log n).

**Earlier and related work.** L. Gishboliner and X. Li, [arXiv:2609.20726](https://arxiv.org/abs/2609.20726).

## Main theorems

`PachTardos.weak_pach_tardos` in [`WeakPachTardos.lean`](WeakPachTardos.lean)

```lean
theorem weak_pach_tardos {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool) (hP : IsAcyclicPattern P) :
    ∃ o : ℕ → ℝ, Filter.Tendsto o Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, 1 ≤ n → (Ex n P : ℝ) ≤ (n:ℝ) ^ (1 + o n)
```

`PachTardos.strong_pach_tardos` in [`WeakPachTardos.lean`](WeakPachTardos.lean)

```lean
theorem strong_pach_tardos {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool) (hP : IsAcyclicPattern P) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (Ex n P : ℝ) ≤ n * (2:ℝ) ^ (C * √(Real.logb 2 n))
```

## Definitions used in the statement

From [`WeakPachTardos.lean`](WeakPachTardos.lean), line 1121:

```lean
/-- a pattern is acyclic when its bipartite graph is a forest -/
def IsAcyclicPattern {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool) : Prop := (patternGraph P).IsAcyclic
```

From [`WeakPachTardos.lean`](WeakPachTardos.lean), line 1125:

```lean
/-- `Ex n P`: the largest number of ones in an `n × n` 0-1 matrix that does not contain `P` -/
noncomputable def Ex {s t : ℕ} (n : ℕ) (P : Matrix (Fin s) (Fin t) Bool) : ℕ :=
  (univ.filter fun A : Matrix (Fin n) (Fin n) Bool => ¬ Contains A P).sup weight
```

From [`WeakPachTardos.lean`](WeakPachTardos.lean), line 1112:

```lean
/-- the bipartite graph of a pattern: rows and columns are the vertices, ones are the edges -/
def patternGraph {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool) : SimpleGraph (Fin s ⊕ Fin t) where
  Adj x y := match x, y with
    | .inl i, .inr j => P i j = true
    | .inr j, .inl i => P i j = true
    | _, _ => False
  symm := ⟨by rintro (i | j) (i' | j') h <;> exact h⟩
  loopless := ⟨by rintro (i | j) h <;> exact h⟩
```

From [`WeakPachTardos.lean`](WeakPachTardos.lean), line 1103:

```lean
/-- `A` contains the pattern `P`: some rows `f 1 < f 2 < ...` and columns `g 1 < g 2 < ...` of `A`
have a one wherever `P` has a one. -/
def Contains {m n s t : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (P : Matrix (Fin s) (Fin t) Bool) : Prop :=
  ∃ (f : Fin s → Fin m) (g : Fin t → Fin n), StrictMono f ∧ StrictMono g ∧
    ∀ i j, P i j = true → A (f i) (g j) = true
```

From [`WeakPachTardos.lean`](WeakPachTardos.lean), line 1108:

```lean
/-- the number of ones of a 0-1 matrix -/
def weight {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) : ℕ :=
  (univ.filter fun p : Fin m × Fin n => A p.1 p.2 = true).card
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build WeakPachTardos
python3 scripts/check.py WeakPachTardos
```

## Statement file and comparison

[`WeakPachTardosChallenge.lean`](WeakPachTardosChallenge.lean) contains only the definitions and the statements, with `sorry` in place of the proofs. [`WeakPachTardosSolution.lean`](WeakPachTardosSolution.lean) gives the proved theorems under the same names. Sources, scope and AI use are described in [`formalization.yaml`](formalization.yaml). On Linux with bubblewrap, this command compares the two files and checks the proofs again:

```
lake comparator --config proofs/weak-pach-tardos/comparator.json
```
