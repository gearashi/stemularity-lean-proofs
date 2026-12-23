# spanning-trees-circulant-101

**Problem.** [P2676](https://theoremdb.org/statements/P2676)

**In short.** Most spanning trees of a 10-regular circulant graph on 101 vertices

**Answer.** A 97-digit number, reached by S = {1, 15, 18, 22, 27}.

**Earlier and related work.** Answered before at TheoremDB.

## Main theorem

`Circulant101.isGreatest_numSpanningTrees` in [`Circulant101/Main.lean`](Circulant101/Main.lean)

```lean
theorem isGreatest_numSpanningTrees :
    IsGreatest {t : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 50 ∧ S.card = 5 ∧
      t = Nat.card {T : SimpleGraph (ZMod 101) //
        T ≤ SimpleGraph.circulantGraph ((fun s : ℕ => (s : ZMod 101)) '' (S : Set ℕ)) ∧ T.IsTree}}
      2708274425686971438523646018073797918175286202944373217379948692092215150697249050994964490229261
```

The statement uses only Mathlib's own definitions.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Circulant101
python3 scripts/check.py Circulant101
```
