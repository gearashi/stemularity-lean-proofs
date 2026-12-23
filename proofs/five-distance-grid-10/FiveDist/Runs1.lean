module

public import FiveDist.Defs

@[expose] public section
namespace FiveDist
set_option Elab.async false
set_option maxRecDepth 100000
/-- Kernel run: first point `u` in [34, 45). -/
theorem run1 : rows 34 11 = true := by decide +kernel
/-- Kernel run: first point `u` in [195, 274). -/
theorem run6 : rows 195 79 = true := by decide +kernel
end FiveDist
