import N11.CoverSound
import N11.Split.Run0

/-! # Covering graph `Split`: the theorem. -/

namespace HE.N11.Dag.Split

open HE.N11.Cover

/-- **If the 368 sources are covered, then all 558 nodes are covered.** -/
theorem nodes {P : Conf → Prop} (hP : Inv P) (h : ∀ m < 368, CovW P (T.get m)) : ∀ m < 558, CovW P (T.get m) := by
  have hp : ∀ p ∈ ps, PermOk p := permOk_all (qs := qs) (by decide +kernel) (by decide +kernel)
  have h0 := h
  have h1 := run_sound hP hp r0 h0
  rw [show r0_code.length = 190 by decide +kernel] at h1
  exact h1

end HE.N11.Dag.Split
