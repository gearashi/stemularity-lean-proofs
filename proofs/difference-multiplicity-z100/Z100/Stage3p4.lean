module

public import Z100.Tables

@[expose] public section

/-! # Stage 3, part 4, evaluated by the kernel -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Z100

theorem s3_24 : chunk24.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_25 : chunk25.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_26 : chunk26.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_27 : chunk27.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_28 : chunk28.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_29 : chunk29.all (ref tab0 tab1) = true := by decide +kernel

end Z100
