module

public import HE.ElevenKernel

/-!
# The local lemma for eleven points: the kernel tests, part 1


-/

@[expose] public section

namespace HE.L11

set_option maxRecDepth 100000

theorem k0 : chk B0 0 5 = true := by decide +kernel
theorem k3 : chk B3 15 5 = true := by decide +kernel
theorem k6 : chk B6 30 5 = true := by decide +kernel
theorem k9 : chk B9 45 5 = true := by decide +kernel

end HE.L11
