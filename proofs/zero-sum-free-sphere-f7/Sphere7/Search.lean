module

public import Sphere7.SearchA
public import Sphere7.SearchB

@[expose] public section

namespace Sphere7

/-- The complete search: starting from `e₁, e₂` one cannot choose 12 more points. -/
theorem search : chk L0 s0 12 = true :=
  chk_split ⟨0, 0, 1⟩ (L0.drop 1) s0 12 search_plus search_minus
    (chk_split ⟨0, 2, 2⟩ (L0.drop 2) s0 12 search_none_plus search_none_minus search_none_none)

end Sphere7
