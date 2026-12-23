module

public import Z100.Tables

@[expose] public section

/-! # Stage 3, part 6, evaluated by the kernel -/

set_option maxRecDepth 100000
set_option Elab.async false

namespace Z100

theorem s3_36 : chunk36.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_37 : chunk37.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_38 : chunk38.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_39 : chunk39.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_40 : chunk40.all (ref tab0 tab1) = true := by decide +kernel

theorem s3_41 : chunk41.all (ref tab0 tab1) = true := by decide +kernel

end Z100
