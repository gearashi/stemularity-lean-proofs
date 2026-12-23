module

public import Derangement875.Check

@[expose] public section

/-! Finite checks, carried out by the Lean kernel (part 1). -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace Derangement875

theorem maps_s : mapsO sN pi_s = true := by decide +kernel

theorem maps_y : mapsO yN pi_y = true := by decide +kernel

theorem maps_x : mapsO xN pi_x = true := by decide +kernel

theorem conj_ok : allBelow 6 52 conjOK = true := by decide +kernel


end Derangement875
