module

public import Mathlib

@[expose] public section

/-!
# Kourovka Notebook 21.97: statement

This file only states the result. The proof is in the folder `Kourovka2197`.

M. Tărnăuceanu asked whether every positive rational number is `|Aut G| / |G|` for a finite group `G`
(Problem 21.97 in *The Kourovka Notebook*, no. 21, 2026, submitted by R. Molinier). S. Sureaux answered
yes (*Automorphism Ratios of Finite Groups*, preprint, 2026). For finite *abelian* groups the answer is
no: R. McCulloch (J. Algebra Appl., 2026) showed that the denominator of the ratio is then squarefree.

The statement uses only Mathlib's own definitions. `MulAut G` is the group of automorphisms of `G`, and
`Nat.card` is the number of elements. Both numbers are finite and positive here, because `G` is finite.
-/

namespace Kourovka2197

/-- **Kourovka Notebook 21.97.** For every positive rational number `r` there is a finite group `G`
with `|Aut G| / |G| = r`. -/
theorem kourovka_21_97 (r : ℚ) (hr : 0 < r) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      (Nat.card (MulAut G) : ℚ) / (Nat.card G : ℚ) = r := by
  sorry

end Kourovka2197
