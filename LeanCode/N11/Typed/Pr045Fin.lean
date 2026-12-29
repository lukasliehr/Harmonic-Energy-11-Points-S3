import N11.TypedTab
import N11.Typed.Layout
import N11.Typed.Pr045Run0
import N11.Typed.Pr045Run1

/-!
# The typed certificate Pr045: the finite tests and the result
-/

namespace HE.N11.Ty.Pr045

open HE HE.N11 HE.N11.Cover Finset

/-- the classes of the points -/
def cl : Fin 11 → ℕ := ![0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
/-- the types of two classes, below and above `-1/10` -/
def tab (a b : ℕ) : ℕ × ℕ := [(0, 0), (1, 3), (0, 0), (2, 4), (5, 6), (0, 0), (0, 0), (0, 0), (0, 0)].getD (3 * a + b) (0, 0)
/-- the least and the greatest inner product of two classes, times 1000 -/
def lo (a b : ℕ) : ℤ := [450, (-1000), 0, (-1000), (-1000), 0, 0, 0, 0].getD (3 * a + b) 0
def up (a b : ℕ) : ℤ := [608, 608, 0, 608, 608, 0, 0, 0, 0].getD (3 * a + b) 0
/-- the constants of the triples of classes -/
noncomputable def lam : List ℤ := [0, 0, 0, 0, 0, 0, .negSucc 0xf154a09112fde9688e7d9aa1c6971931080cb925e1, 0, 0, .ofNat 0x69649d29a00f942f6b940aee57b8827bc05fc8e9f3c, 0, 0, .negSucc 0x5681b27704d5471038da04575723bec21fd01b8b061, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def cls : List (ℕ × ℕ) := [(0, 0), (0, 1), (1, 0), (1, 1)]
def tr : List (ℕ × ℕ × ℕ) := [(0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]

theorem tests : Tests cert 60 cl tab Ps lam cls tr lo up 91 12 259 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem run : patsOk cert 259 12 79 91 Ps = true :=
  pats_cons p0_ok <| pats_cons p1_ok <| pats_cons p2_ok <| pats_cons p3_ok <| pats_cons p4_ok <| pats_cons p5_ok <| pats_cons p6_ok <| pats_cons p7_ok <| pats_cons p8_ok <| pats_cons p9_ok <| pats_cons p10_ok <| pats_cons p11_ok <| pats_cons p12_ok <| rfl

/-- **No minimizer has inner products in these ranges.** -/
theorem no {x : Conf} (hx : IsMinimizer x) (hI : ∀ i j, i ≠ j → (lo (cl i) (cl j) : ℝ) ≤ 1000 * dt (x i) (x j) ∧ 1000 * dt (x i) (x j) ≤ up (cl i) (cl j)) : False :=
  typed_tab tests CAP.Wsos.layoutInj_12 (by norm_num) (by norm_num) (patsOk_mem run) hx hI

end HE.N11.Ty.Pr045
