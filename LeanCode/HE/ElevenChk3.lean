module

public import HE.ElevenKernel

/-!
# The local lemma for eleven points: the kernel tests, part 3


-/

@[expose] public section

namespace HE.L11

set_option maxRecDepth 100000

theorem k2 : chk B2 10 5 = true := by decide +kernel
theorem k5 : chk B5 25 5 = true := by decide +kernel
theorem k8 : chk B8 40 5 = true := by decide +kernel
theorem k11 : chk B11 55 2 = true := by decide +kernel

end HE.L11
