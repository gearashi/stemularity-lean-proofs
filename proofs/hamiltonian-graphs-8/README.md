# hamiltonian-graphs-8

**Problem.** [P2584](https://theoremdb.org/statements/P2584)

**In short.** Number of labelled graphs on 8 vertices with a Hamiltonian cycle

**Answer.** 151,676,112.

**Earlier and related work.** Known value, [OEIS A326208](https://oeis.org/A326208).

## Main theorem

`HamEight.card_hamiltonian` in [`HamEight/Main.lean`](HamEight/Main.lean)

```lean
theorem card_hamiltonian :
    Nat.card {G : SimpleGraph (Fin 8) // G.IsHamiltonian} = 151676112
```

The statement uses only Mathlib's own definitions.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build HamEight
python3 scripts/check.py HamEight
```
