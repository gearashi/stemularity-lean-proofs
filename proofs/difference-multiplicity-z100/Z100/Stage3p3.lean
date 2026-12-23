module

public import Z100.Tables

@[expose] public section

/-! # Stage 3, part 3, evaluated by the kernel -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Z100

theorem s3_18 : chunk18.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_19 : chunk19.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_20 : chunk20.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_21 : chunk21.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_22 : chunk22.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_23 : chunk23.all (ref tab0 tab1) = true := by decide +kernel

end Z100
