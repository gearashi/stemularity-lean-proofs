module

public import FiveDist.Defs

@[expose] public section
namespace FiveDist
set_option Elab.async false
set_option maxRecDepth 100000
/-- Kernel run: first point `u` in [45, 77). -/
theorem run2 : rows 45 32 = true := by decide +kernel
/-- Kernel run: first point `u` in [154, 195). -/
theorem run5 : rows 154 41 = true := by decide +kernel
end FiveDist
