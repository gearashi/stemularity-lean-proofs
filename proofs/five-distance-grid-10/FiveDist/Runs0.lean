module

public import FiveDist.Defs

@[expose] public section
namespace FiveDist
set_option Elab.async false
set_option maxRecDepth 100000
/-- Kernel run: first point `u` in [0, 34). -/
theorem run0 : rows 0 34 = true := by decide +kernel
/-- Kernel run: first point `u` in [274, 370). -/
theorem run7 : rows 274 96 = true := by decide +kernel
end FiveDist
