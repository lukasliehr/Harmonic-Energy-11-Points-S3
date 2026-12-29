import N11.Typed.Pr095

/-!
# The typed certificate Pr095: kernel tests
-/

namespace HE.N11.Ty.Pr095

theorem p0_ok : patOk cert 278 14 106 120 p0 = true := by decide +kernel
theorem p1_ok : patOk cert 278 14 106 120 p1 = true := by decide +kernel
theorem p2_ok : patOk cert 278 14 106 120 p2 = true := by decide +kernel
theorem p3_ok : patOk cert 278 14 106 120 p3 = true := by decide +kernel
theorem p4_ok : patOk cert 278 14 106 120 p4 = true := by decide +kernel
theorem p5_ok : patOk cert 278 14 106 120 p5 = true := by decide +kernel
theorem p6_ok : patOk cert 278 14 106 120 p6 = true := by decide +kernel
theorem p7_ok : patOk cert 278 14 106 120 p7 = true := by decide +kernel
theorem p8_ok : patOk cert 278 14 106 120 p8 = true := by decide +kernel
theorem p9_ok : patOk cert 278 14 106 120 p9 = true := by decide +kernel

end HE.N11.Ty.Pr095
