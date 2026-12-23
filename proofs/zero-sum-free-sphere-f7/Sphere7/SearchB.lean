module

public import Sphere7.Basic

@[expose] public section

set_option Elab.async false

namespace Sphere7

/-! The search from `{e₁, e₂}`, cases with neither `e₃` nor `-e₃` chosen, split at `±(0,2,2)`. -/

theorem search_none_plus : chk (L0.drop 2) (Nat.lor s0 (trans ⟨0, 2, 2⟩ s0)) 11 = true := by
  decide +kernel

theorem search_none_minus : chk (L0.drop 2) (Nat.lor s0 (trans ⟨0, 5, 5⟩ s0)) 11 = true := by
  decide +kernel

theorem search_none_none : chk (L0.drop 2) s0 12 = true := by
  decide +kernel

end Sphere7
