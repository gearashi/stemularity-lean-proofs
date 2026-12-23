module

public import Derangement875.Check

@[expose] public section

/-! Finite checks, carried out by the Lean kernel (part 2). -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace Derangement875

theorem gen_ok : walk genOK (t2N :: pcN) oneN 0 = true := by decide +kernel


end Derangement875
