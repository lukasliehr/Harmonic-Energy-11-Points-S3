import N11.CoverSound
import N11.Middle.Run0
import N11.Middle.Run1

/-! # Covering graph `Middle`: the theorem. -/

namespace HE.N11.Dag.Middle

open HE.N11.Cover

/-- **If the 2963 sources are covered, then all 6906 nodes are covered.** -/
theorem nodes {P : Conf → Prop} (hP : Inv P) (h : ∀ m < 2963, CovW P (T.get m)) : ∀ m < 6906, CovW P (T.get m) := by
  have hp : ∀ p ∈ ps, PermOk p := permOk_all (qs := qs) (by decide +kernel) (by decide +kernel)
  have h0 := h
  have h1 := run_sound hP hp r0 h0
  rw [show r0_code.length = 1100 by decide +kernel] at h1
  have h2 := run_sound hP hp r1 h1
  rw [show r1_code.length = 1100 by decide +kernel] at h2
  have h3 := run_sound hP hp r2 h2
  rw [show r2_code.length = 1100 by decide +kernel] at h3
  have h4 := run_sound hP hp r3 h3
  rw [show r3_code.length = 643 by decide +kernel] at h4
  exact h4

/-- **If the 2963 sources are covered, then the 206 roots are covered.** -/
theorem roots {P : Conf → Prop} (hP : Inv P) (h : ∀ m < 2963, CovW P (T.get m)) : ∀ r ∈ rs, CovW P (rootW r) :=
  goals_roots (nodes hP h) (ns := ns) (by decide +kernel) (by decide +kernel)

end HE.N11.Dag.Middle
