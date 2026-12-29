import N11.Typed.Pr095

/-!
# The typed certificate Pr095: kernel tests
-/

namespace HE.N11.Ty.Pr095

theorem p10_ok : patOk cert 278 14 106 120 p10 = true := by decide +kernel
theorem p11_ok : patOk cert 278 14 106 120 p11 = true := by decide +kernel
theorem p12_ok : patOk cert 278 14 106 120 p12 = true := by decide +kernel

end HE.N11.Ty.Pr095
