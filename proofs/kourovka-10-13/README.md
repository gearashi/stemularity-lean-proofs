# kourovka-10-13

**Problem.** Kourovka Notebook 10.13 ([arXiv:1401.0300v51](https://arxiv.org/abs/1401.0300v51)).

**In short.** Is there a massive set of independent words in the free group of rank 2?

**Answer.** No; the growth is at most √3.

**Earlier and related work.** L. Koch-Hyde and É. Olive, [arXiv:2609.00382](https://arxiv.org/abs/2609.00382). [atlas-lean](https://github.com/facebookresearch/atlas-lean) has a separate Lean proof.

## Main theorem

`Kourovka1013.kourovka_10_13` in [`Kourovka1013.lean`](Kourovka1013.lean)

```lean
theorem kourovka_10_13 :
    ¬ ∃ E : Set F₂, (∀ w ∈ E, w ∉ Subgroup.normalClosure (E \ {w})) ∧
      limsup (fun n : ℕ => ({w ∈ E | w.toWord.length = n}.ncard : ℝ) ^ (1 / (n : ℝ))) atTop = 3
```

## Definitions used in the statement

From [`Kourovka1013.lean`](Kourovka1013.lean), line 34:

```lean
/-- The free group on two generators. -/
abbrev F₂ := FreeGroup (Fin 2)
```

Any other names in these texts are from Mathlib or are defined in the same folder.

## Check it

From the top folder of the repository:

```
lake exe cache get
lake build Kourovka1013
python3 scripts/check.py Kourovka1013
```
