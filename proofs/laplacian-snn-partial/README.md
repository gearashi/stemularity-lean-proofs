# laplacian-snn-partial

**Problem.** Laplacian S(n,n) conjecture

**In short.** No graph on n ≥ 2 vertices has Laplacian spectrum {0, 1, …, n−1}

**What is proved.** The statement for every n except 8, 9, 12, 16, 20, 21, 24, 25, 28.

**This is a partial result.** It does not settle the whole problem.

**Earlier and related work.** The full proof, with computer certificates for the missing orders, is N. Johnston's, [arXiv:2609.26895](https://arxiv.org/abs/2609.26895).

## Main theorem

`laplacian_Snn_except_nine` in [`LaplacianSnn/Main.lean`](LaplacianSnn/Main.lean)

```lean
theorem laplacian_Snn_except_nine (n : ℕ) (hn : 2 ≤ n)
    (h9 : n ∉ ({8, 9, 12, 16, 20, 21, 24, 25, 28} : Finset ℕ)) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    spectrum ℝ (G.lapMatrix ℝ) ≠ {t : ℝ | ∃ i : ℕ, i < n ∧ t = i}
```

The statement uses only Mathlib's own definitions.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build LaplacianSnn
python3 scripts/check.py LaplacianSnn
```
