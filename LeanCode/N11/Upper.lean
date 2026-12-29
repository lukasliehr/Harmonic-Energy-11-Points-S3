import N11.FormCov
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# The energy of the minimizers of eleven points is below `28.20895651`

Eleven points with rational coordinates (stereographic projection of integer vectors divided by `2^20`).
-/

namespace HE.N11.Cover

open HE Finset

/-- the integer vectors -/
def upI : Fin 11 → Fin 3 → ℤ := ![![0, 0, 0], ![-498537, -691152, 0], ![1009930, 0, 0], ![127884, 733477, 0], ![-96833, -3164682, 0], ![-763854, 265736, 605864], ![-763854, 265736, -605864], ![250089, -392784, 694658], ![250089, -392784, -694658], ![528929, 1237363, 1786138], ![528929, 1237363, -1786138]]
/-- `1 + |u|^2` for the vector `u = upI k / 2^20` -/
def upN (k : Fin 11) : ℚ := 1 + ((upI k 0 : ℚ) / 1048576) ^ 2 + ((upI k 1 : ℚ) / 1048576) ^ 2 + ((upI k 2 : ℚ) / 1048576) ^ 2
/-- the points -/
def upQ (k : Fin 11) : Fin 4 → ℚ := ![2 / upN k - 1, 2 * ((upI k 0 : ℚ) / 1048576) / upN k, 2 * ((upI k 1 : ℚ) / 1048576) / upN k, 2 * ((upI k 2 : ℚ) / 1048576) / upN k]

theorem up_sphere : ∀ k, ∑ a, upQ k a ^ 2 = 1 := by decide +kernel
theorem up_inj : ∀ i j, i ≠ j → upQ i ≠ upQ j := by decide +kernel
theorem up_energy : ∑ i, ∑ j with i < j, 1 / ∑ k, (upQ i k - upQ j k) ^ 2 < 28.20895651 := by decide +kernel

/-- **The energy of every minimizer is below `28.20895651`.** -/
theorem ub : UB := by
  intro x hx
  have h1 : OnSphere fun k a => (upQ k a : ℝ) := fun k => by
    have := congrArg (fun q : ℚ => (q : ℝ)) (up_sphere k)
    push_cast at this; exact this
  have h2 : Function.Injective fun k a => (upQ k a : ℝ) := fun i j h => by
    by_contra hij
    exact up_inj i j hij (funext fun a => Rat.cast_injective (α := ℝ) (congrFun h a))
  refine (hx.2.2 _ h1 h2).trans_lt ?_
  have := (Rat.cast_lt (K := ℝ)).2 up_energy
  push_cast at this
  refine lt_of_lt_of_eq this ?_
  norm_num

end HE.N11.Cover
#print axioms HE.N11.Cover.ub
