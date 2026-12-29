import N11.CoverSound
import N11.First.Run0

/-! # Covering graph `First`: the theorem. -/

namespace HE.N11.Dag.First

open HE.N11.Cover

/-- **If the 2431 sources are covered, then all 2577 nodes are covered.** -/
theorem nodes {P : Conf → Prop} (hP : Inv P) (h : ∀ m < 2431, CovW P (T.get m)) : ∀ m < 2577, CovW P (T.get m) := by
  have hp : ∀ p ∈ ps, PermOk p := permOk_all (qs := qs) (by decide +kernel) (by decide +kernel)
  have h0 := h
  have h1 := run_sound hP hp r0 h0
  rw [show r0_code.length = 146 by decide +kernel] at h1
  exact h1

/-- **If the 2431 sources are covered, then the 2285 roots are covered.** -/
theorem roots {P : Conf → Prop} (hP : Inv P) (h : ∀ m < 2431, CovW P (T.get m)) : ∀ r ∈ rs, CovW P (rootW r) :=
  goals_roots (nodes hP h) (ns := ns) (by decide +kernel) (by decide +kernel)

end HE.N11.Dag.First
