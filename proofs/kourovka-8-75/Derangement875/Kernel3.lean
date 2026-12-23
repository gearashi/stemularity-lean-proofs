module

public import Derangement875.Check

@[expose] public section

/-! Finite checks, carried out by the Lean kernel (part 3). -/

set_option Elab.async false
set_option maxRecDepth 100000

namespace Derangement875

theorem orb_ok : walk orbOK (pcN ++ [zN, yN]) oneN 0 = true := by decide +kernel

theorem search1 : search 0 0 0 zForms v1 (fun k _ => Nat.ble k 8191) = true := by decide +kernel

theorem search2 : search fN fN 6 zForms v2 (fun _ w => allowed2 w) = true := by decide +kernel

theorem search2d : search fdN fN 6 zForms v2 (fun _ w => leaves2 vd w) = true := by decide +kernel

theorem search3 : search fN fN 12 zForms v3 (fun _ w => Nat.beq w v3) = true := by decide +kernel

theorem search4 : search fN fN 18 zForms v4 (fun _ w => Nat.beq w v4) = true := by decide +kernel


end Derangement875
