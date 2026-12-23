# bilu-linial-signings

**Problem.** Bilu–Linial signing conjecture

**In short.** Does every d-regular graph have a signing with all eigenvalues in [−2√(d−1), 2√(d−1)]?

**Answer.** No, for every d ≥ 3.

**Earlier and related work.** Z. Xu, [arXiv:2609.15591](https://arxiv.org/abs/2609.15591) (d = 3), and J. Beiruty, [arXiv:2611.37383](https://arxiv.org/abs/2611.37383). S. Zhang has an earlier [Lean proof](https://github.com/shengtongz/bilu-linial-opus) that also gives explicit bounds.

## Main theorems

`BiluLinial.not_conjecture` in [`BiluLinial.lean`](BiluLinial.lean)

```lean
theorem not_conjecture : ¬ Conjecture
```

`BiluLinial.counterexample` in [`BiluLinial.lean`](BiluLinial.lean)

```lean
theorem counterexample (d : ℕ) (hd : 3 ≤ d) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.IsRegularOfDegree d ∧
        ∀ σ : Sym2 V → ℤˣ, ∃ μ : ℝ,
          Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ ∧
            2 * √((d : ℝ) - 1) < |μ|
```

## Definitions used in the statement

From [`BiluLinial.lean`](BiluLinial.lean), line 41:

```lean
/-- The Bilu–Linial signing conjecture. -/
def Conjecture : Prop := ∀ d : ℕ, 2 ≤ d → ConjectureInDegree d
```

From [`BiluLinial.lean`](BiluLinial.lean), line 27:

```lean
/-- The signed adjacency matrix of `G` for the signing `σ` of its edges. -/
def signedAdj {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Sym2 V → ℤˣ) :
    Matrix V V ℝ :=
  Matrix.of fun u v => if G.Adj u v then (((σ s(u, v) : ℤˣ) : ℤ) : ℝ) else 0
```

From [`BiluLinial.lean`](BiluLinial.lean), line 33:

```lean
/-- The Bilu–Linial conjecture in degree `d`: every finite simple `d`-regular graph has a signing
all of whose signed adjacency eigenvalues lie in `[-2√(d-1), 2√(d-1)]`. -/
def ConjectureInDegree (d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.IsRegularOfDegree d →
      ∃ σ : Sym2 V → ℤˣ, ∀ μ : ℝ,
        Module.End.HasEigenvalue (Matrix.toLin' (signedAdj G σ)) μ →
          |μ| ≤ 2 * √((d : ℝ) - 1)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build BiluLinial
python3 scripts/check.py BiluLinial
```
