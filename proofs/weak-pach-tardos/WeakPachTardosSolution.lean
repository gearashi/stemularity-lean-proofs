module

public import WeakPachTardos

@[expose] public section

/-!
# The weak Pach–Tardos conjecture: the theorems compared with `WeakPachTardosChallenge.lean`

`PachTardos.weak_pach_tardos` and all definitions come from `WeakPachTardos.lean`. The second theorem
is stated here under the name used in the Challenge file.
-/

namespace PachTardos

/-- **The bound of Gishboliner and Li.** For every acyclic pattern `P` there is a constant `C` such
that `Ex n P ≤ n · 2 ^ (C √(log₂ n))` for all `n ≥ 1`. -/
theorem ex_le_mul_two_rpow_sqrt_logb {s t : ℕ} (P : Matrix (Fin s) (Fin t) Bool)
    (hP : IsAcyclicPattern P) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n → (Ex n P : ℝ) ≤ n * (2:ℝ) ^ (C * √(Real.logb 2 n)) :=
  strong_pach_tardos P hP

end PachTardos
