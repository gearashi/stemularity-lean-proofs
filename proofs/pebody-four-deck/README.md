# pebody-four-deck

**Problem.** Pebody's conjecture

**In short.** For even n > 10, is 4 the least k for which the k-deck determines every subset of Z/nZ up to translation?

**Answer.** Yes.

**Earlier and related work.** O. Babanskyy ([repository](https://github.com/aconsciousfractal), 2026). MatlabMonkey has a separate [Lean proof](https://github.com/MatlabMonkey/pebody-conjecture-lean).

## Main theorem

`Pebody.pebody_conjecture` in [`PebodyFourDeck.lean`](PebodyFourDeck.lean)

```lean
theorem pebody_conjecture (n : ℕ) [NeZero n] (hn : Even n) (h10 : 10 < n) :
    IsLeast {k | Reconstructs n k} 4
```

## Definitions used in the statement

From [`PebodyFourDeck.lean`](PebodyFourDeck.lean), line 1706:

```lean
/-- `k` element patterns determine every subset of `ZMod n` up to translation. -/
def Reconstructs (n : ℕ) [NeZero n] (k : ℕ) : Prop :=
  ∀ A B : Finset (ZMod n), (∀ T : Finset (ZMod n), #T ≤ k → copies A T = copies B T) →
    ∃ c : ZMod n, B = A.image (fun a => a + c)
```

From [`PebodyFourDeck.lean`](PebodyFourDeck.lean), line 1296:

```lean
/-- the number of different translates of `T` that are contained in `A` -/
def copies {n : ℕ} [NeZero n] (A T : Finset (ZMod n)) : ℕ :=
  #{C ∈ univ.image (fun x : ZMod n => T.image (fun t => x + t)) | C ⊆ A}
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build PebodyFourDeck
python3 scripts/check.py PebodyFourDeck
```
