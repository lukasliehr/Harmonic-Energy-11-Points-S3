import N11.Typed.Pr045

/-!
# The typed certificate Pr045: kernel tests
-/

namespace HE.N11.Ty.Pr045

theorem p10_ok : patOk cert 259 12 79 91 p10 = true := by decide +kernel
theorem p11_ok : patOk cert 259 12 79 91 p11 = true := by decide +kernel
theorem p12_ok : patOk cert 259 12 79 91 p12 = true := by decide +kernel

end HE.N11.Ty.Pr045
