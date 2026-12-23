module

public import Derangement875.Check

@[expose] public section

/-! Finite checks, carried out by the Lean kernel (part 4). -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace Derangement875

theorem searchS1 : search 0 0 0 (sForms 1 [(2, 1), (5, 1), (5, 0), (1, 0), (2, 2), (4, 1), (5, 2), (3, 0)]) v0
    (fun _ w => allowedS w) = true := by decide +kernel

theorem searchS2 : search 0 0 0 (sForms 2 [(5, 1), (2, 2), (5, 2), (1, 0), (4, 0), (1, 2)]) v0
    (fun _ _ => false) = true := by decide +kernel

theorem searchS4 : search 0 0 0 (sForms 4 [(5, 2), (2, 1), (5, 1), (2, 2), (2, 0), (6, 2)]) v0
    (fun _ _ => false) = true := by decide +kernel


end Derangement875
