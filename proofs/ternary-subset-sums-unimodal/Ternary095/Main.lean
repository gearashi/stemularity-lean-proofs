module

public import Ternary095.Analytic
public import Ternary095.Finite

@[expose] public section

/-!
# The theorem
-/

namespace Ternary095

open Polynomial

lemma good_of_ge {n : ℕ} (hn : 11 ≤ n) : Good n := by
  induction n, hn using Nat.le_induction with
  | base => exact good_11
  | succ n hn ih =>
    refine good_succ ih fun j hj => ?_
    rcases Nat.lt_or_ge (n + 1) 150 with h | h
    · exact central_small (by omega) h j hj
    · exact central_diff h hj

/-- For every `n ≥ 11` the coefficient sequence of `∏_{k=1}^n (1 + x^k + x^(2k))` is unimodal. -/
theorem unimodal_of_eleven_le (n : ℕ) (hn : 11 ≤ n) :
    UnimodalCoeffs (∏ k ∈ Finset.Icc 1 n, (1 + X ^ k + X ^ (2 * k))) :=
  unimodal_of_good (good_of_ge hn)

/-- The complete answer: the only exceptions are `n = 2, 4, 6, 8, 9, 10`. -/
theorem unimodal_iff (n : ℕ) :
    UnimodalCoeffs (∏ k ∈ Finset.Icc 1 n, (1 + X ^ k + X ^ (2 * k)))
      ↔ n ∉ ({2, 4, 6, 8, 9, 10} : Finset ℕ) := by
  change UnimodalCoeffs (P n) ↔ _
  rcases Nat.lt_or_ge n 11 with h | h
  · interval_cases n
    · exact iff_of_true (unimodal_of_good good_0) (by decide)
    · exact iff_of_true (unimodal_of_good good_1) (by decide)
    · exact iff_of_false not_2 (by decide)
    · exact iff_of_true (unimodal_of_good good_3) (by decide)
    · exact iff_of_false not_4 (by decide)
    · exact iff_of_true (unimodal_of_good good_5) (by decide)
    · exact iff_of_false not_6 (by decide)
    · exact iff_of_true (unimodal_of_good good_7) (by decide)
    · exact iff_of_false not_8 (by decide)
    · exact iff_of_false not_9 (by decide)
    · exact iff_of_false not_10 (by decide)
  · refine iff_of_true (unimodal_of_good (good_of_ge h)) ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    omega

end Ternary095
