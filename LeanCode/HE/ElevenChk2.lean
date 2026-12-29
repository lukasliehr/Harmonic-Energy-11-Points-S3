module

public import HE.ElevenKernel

/-!
# The local lemma for eleven points: the kernel tests, part 2


-/

@[expose] public section

namespace HE.L11

set_option maxRecDepth 100000

theorem k1 : chk B1 5 5 = true := by decide +kernel
theorem k4 : chk B4 20 5 = true := by decide +kernel
theorem k7 : chk B7 35 5 = true := by decide +kernel
theorem k10 : chk B10 50 5 = true := by decide +kernel

end HE.L11
