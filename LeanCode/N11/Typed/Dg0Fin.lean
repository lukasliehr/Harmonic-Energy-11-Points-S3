import N11.TypedTab
import N11.Typed.Layout
import N11.Typed.Dg0Run0

/-!
# The typed certificate Dg0: the finite tests and the result
-/

namespace HE.N11.Ty.Dg0

open HE HE.N11 HE.N11.Cover Finset

/-- the classes of the points -/
def cl : Fin 11 → ℕ := ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
/-- the types of two classes, below and above `-1/10` -/
def tab (a b : ℕ) : ℕ × ℕ := [(0, 0), (0, 2), (0, 0), (1, 3), (4, 5), (0, 0), (0, 0), (0, 0), (0, 0)].getD (3 * a + b) (0, 0)
/-- the least and the greatest inner product of two classes, times 1000 -/
def lo (a b : ℕ) : ℤ := [0, (-500), 0, (-500), (-1000), 0, 0, 0, 0].getD (3 * a + b) 0
def up (a b : ℕ) : ℤ := [0, 608, 0, 608, 608, 0, 0, 0, 0].getD (3 * a + b) 0
/-- the constants of the triples of classes -/
noncomputable def lam : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, .ofNat 0x14815929494c1ebaf093a616a7c594999953719e2c68a9ac3c2, 0, 0, .ofNat 0x14812f7fe585df1649221ef3cef1ba1055499c81a3d60602ff9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def cls : List (ℕ × ℕ) := [(0, 1), (1, 0), (1, 1)]
def tr : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (1, 0, 1), (1, 1, 0), (1, 1, 1)]

theorem tests : Tests cert 60 cl tab Ps lam cls tr lo up 153 16 285 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem run : patsOk cert 285 16 137 153 Ps = true :=
  pats_cons p0_ok <| pats_cons p1_ok <| pats_cons p2_ok <| pats_cons p3_ok <| pats_cons p4_ok <| pats_cons p5_ok <| pats_cons p6_ok <| pats_cons p7_ok <| pats_cons p8_ok <| pats_cons p9_ok <| rfl

/-- **No minimizer has inner products in these ranges.** -/
theorem no {x : Conf} (hx : IsMinimizer x) (hI : ∀ i j, i ≠ j → (lo (cl i) (cl j) : ℝ) ≤ 1000 * dt (x i) (x j) ∧ 1000 * dt (x i) (x j) ≤ up (cl i) (cl j)) : False :=
  typed_tab tests CAP.Wsos.layoutInj_16 (by norm_num) (by norm_num) (patsOk_mem run) hx hI

end HE.N11.Ty.Dg0
