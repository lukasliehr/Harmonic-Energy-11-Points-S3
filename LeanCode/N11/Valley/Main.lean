import N11.CoverSound
import N11.Valley.Run0
import N11.Valley.Run1
import N11.Valley.Run2

/-! # Covering graph `Valley`: the theorem. -/

namespace HE.N11.Dag.Valley

open HE.N11.Cover

/-- **If the 11406 sources are covered, then the 80 roots are covered.** -/
theorem roots {P : Conf → Prop} (hP : Inv P) (h : ∀ m < 11406, CovW P (T.get m)) : ∀ r ∈ rs, CovW P (rootW r) := by
  have hp : ∀ p ∈ ps, PermOk p := permOk_all (qs := qs) (by decide +kernel) (by decide +kernel)
  have h0 := h
  have h1 := run_sound hP hp r0 h0
  rw [show r0_code.length = 4000 by decide +kernel] at h1
  have h2 := run_sound hP hp r1 h1
  rw [show r1_code.length = 4000 by decide +kernel] at h2
  have h3 := run_sound hP hp r2 h2
  rw [show r2_code.length = 4000 by decide +kernel] at h3
  have h4 := run_sound hP hp r3 h3
  rw [show r3_code.length = 4000 by decide +kernel] at h4
  have h5 := run_sound hP hp r4 h4
  rw [show r4_code.length = 4000 by decide +kernel] at h5
  have h6 := run_sound hP hp r5 h5
  rw [show r5_code.length = 4000 by decide +kernel] at h6
  have h7 := run_sound hP hp r6 h6
  rw [show r6_code.length = 4000 by decide +kernel] at h7
  have h8 := run_sound hP hp r7 h7
  rw [show r7_code.length = 4000 by decide +kernel] at h8
  have h9 := run_sound hP hp r8 h8
  rw [show r8_code.length = 4000 by decide +kernel] at h9
  have h10 := run_sound hP hp r9 h9
  rw [show r9_code.length = 4000 by decide +kernel] at h10
  have h11 := run_sound hP hp r10 h10
  rw [show r10_code.length = 4000 by decide +kernel] at h11
  have h12 := run_sound hP hp r11 h11
  rw [show r11_code.length = 4000 by decide +kernel] at h12
  have h13 := run_sound hP hp r12 h12
  rw [show r12_code.length = 509 by decide +kernel] at h13
  exact goals_roots h13 (ns := ns) (by decide +kernel) (by decide +kernel)

end HE.N11.Dag.Valley
