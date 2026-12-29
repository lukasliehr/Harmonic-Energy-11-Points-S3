import N11.Typed.Dg5

/-!
# The typed certificate Dg5: kernel tests
-/

namespace HE.N11.Ty.Dg5

theorem p10_ok : patOk cert 248 12 79 91 p10 = true := by decide +kernel
theorem p11_ok : patOk cert 248 12 79 91 p11 = true := by decide +kernel
theorem p12_ok : patOk cert 248 12 79 91 p12 = true := by decide +kernel
theorem p13_ok : patOk cert 248 12 79 91 p13 = true := by decide +kernel
theorem p14_ok : patOk cert 248 12 79 91 p14 = true := by decide +kernel
theorem p15_ok : patOk cert 248 12 79 91 p15 = true := by decide +kernel
theorem p16_ok : patOk cert 248 12 79 91 p16 = true := by decide +kernel
theorem p17_ok : patOk cert 248 12 79 91 p17 = true := by decide +kernel
theorem p18_ok : patOk cert 248 12 79 91 p18 = true := by decide +kernel
theorem p19_ok : patOk cert 248 12 79 91 p19 = true := by decide +kernel

end HE.N11.Ty.Dg5
