import N11.Typed.Dg5

/-!
# The typed certificate Dg5: kernel tests
-/

namespace HE.N11.Ty.Dg5

theorem p30_ok : patOk cert 248 12 79 91 p30 = true := by decide +kernel
theorem p31_ok : patOk cert 248 12 79 91 p31 = true := by decide +kernel

end HE.N11.Ty.Dg5
