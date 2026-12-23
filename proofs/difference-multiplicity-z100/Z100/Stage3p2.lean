module

public import Z100.Tables

@[expose] public section

/-! # Stage 3, part 2, evaluated by the kernel -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Z100

theorem s3_12 : chunk12.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_13 : chunk13.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_14 : chunk14.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_15 : chunk15.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_16 : chunk16.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_17 : chunk17.all (ref tab0 tab1) = true := by decide +kernel

end Z100
