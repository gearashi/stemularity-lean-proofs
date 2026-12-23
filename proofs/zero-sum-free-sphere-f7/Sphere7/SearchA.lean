module

public import Sphere7.Basic

@[expose] public section

set_option Elab.async false

namespace Sphere7

/-! The search from `{e₁, e₂}`, cases with `e₃` or `-e₃` chosen. -/

theorem search_plus : chk (L0.drop 1) (Nat.lor s0 (trans ⟨0, 0, 1⟩ s0)) 11 = true := by
  decide +kernel

theorem search_minus : chk (L0.drop 1) (Nat.lor s0 (trans ⟨0, 0, 6⟩ s0)) 11 = true := by
  decide +kernel

end Sphere7
