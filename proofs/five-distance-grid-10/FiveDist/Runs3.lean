module

public import FiveDist.Defs

@[expose] public section
namespace FiveDist
set_option Elab.async false
set_option maxRecDepth 100000
/-- Kernel run: first point `u` in [77, 116). -/
theorem run3 : rows 77 39 = true := by decide +kernel
/-- Kernel run: first point `u` in [116, 154). -/
theorem run4 : rows 116 38 = true := by decide +kernel
end FiveDist
