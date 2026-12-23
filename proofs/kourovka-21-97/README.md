# kourovka-21-97

**Problem.** Kourovka Notebook 21.97 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Is every positive rational number of the form |Aut G|/|G| for a finite group G?

**Answer.** Yes.

**Earlier and related work.** S. Sureaux (preprint, 2026). The groups used here are different.

## Main theorem

`Kourovka2197.kourovka_21_97` in [`Kourovka2197/Main.lean`](Kourovka2197/Main.lean)

```lean
theorem kourovka_21_97 (r : ℚ) (hr : 0 < r) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      (Nat.card (MulAut G) : ℚ) / (Nat.card G : ℚ) = r
```

The statement uses only Mathlib's own definitions.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka2197
python3 scripts/check.py Kourovka2197
```

## Statement file and comparison

[`Kourovka2197Challenge.lean`](Kourovka2197Challenge.lean) contains only the definitions and the statements, with `sorry` in place of the proofs. [`Kourovka2197Solution.lean`](Kourovka2197Solution.lean) gives the proved theorems under the same names. Sources, scope and AI use are described in [`formalization.yaml`](formalization.yaml). On Linux with bubblewrap, this command compares the two files and checks the proofs again:

```
lake comparator --config proofs/kourovka-21-97/comparator.json
```
