module

public import Z100.Tables

@[expose] public section

/-! # Stage 3, part 5, evaluated by the kernel -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Z100

theorem s3_30 : chunk30.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_31 : chunk31.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_32 : chunk32.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_33 : chunk33.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_34 : chunk34.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_35 : chunk35.all (ref tab0 tab1) = true := by decide +kernel

end Z100
