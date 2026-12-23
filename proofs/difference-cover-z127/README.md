# difference-cover-z127

**Problem.** [P2636](https://theoremdb.org/statements/P2636)

**In short.** Least size of A with A − A = Z/127Z

**Answer.** 13.

**Earlier and related work.** Known by computation: D. Wiedemann (1992), H. Haanpää (2004).

## Main theorem

`Z127.difference_size_Z127` in [`Z127/Main.lean`](Z127/Main.lean)

```lean
theorem difference_size_Z127 :
    IsLeast {n : ℕ | ∃ A : Finset (ZMod 127), A.card = n ∧ A - A = Finset.univ} 13
```

The statement uses only Mathlib's own definitions.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Z127
python3 scripts/check.py Z127
```
