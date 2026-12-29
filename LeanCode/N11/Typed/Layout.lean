import CAP.Wsos.Layout

/-!
# The layout for polynomials of degree 14
-/

namespace HE.N11.Ty

set_option maxRecDepth 1000000 in
theorem layoutInj_14 : CAP.Wsos.LayoutInj 14 106 120 := CAP.Wsos.layoutInj_of_ok (by decide +kernel)

end HE.N11.Ty
