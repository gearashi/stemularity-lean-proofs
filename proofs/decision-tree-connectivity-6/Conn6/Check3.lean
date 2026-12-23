module

public import Conn6.Data

@[expose] public section

namespace Conn6

set_option maxRecDepth 100000 in
theorem check3 : rangeOK table 639 240 399 = true := by decide +kernel

end Conn6
