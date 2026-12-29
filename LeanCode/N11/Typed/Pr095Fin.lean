import N11.TypedTab
import N11.Typed.Layout
import N11.Typed.Pr095Run0
import N11.Typed.Pr095Run1

/-!
# The typed certificate Pr095: the finite tests and the result
-/

namespace HE.N11.Ty.Pr095

open HE HE.N11 HE.N11.Cover Finset

/-- the classes of the points -/
def cl : Fin 11 → ℕ := ![0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]
/-- the types of two classes, below and above `-1/10` -/
def tab (a b : ℕ) : ℕ × ℕ := [(0, 0), (1, 3), (0, 0), (2, 4), (5, 6), (0, 0), (0, 0), (0, 0), (0, 0)].getD (3 * a + b) (0, 0)
/-- the least and the greatest inner product of two classes, times 1000 -/
def lo (a b : ℕ) : ℤ := [(-1000), (-1000), 0, (-1000), (-1000), 0, 0, 0, 0].getD (3 * a + b) 0
def up (a b : ℕ) : ℤ := [(-950), 608, 0, 608, 608, 0, 0, 0, 0].getD (3 * a + b) 0
/-- the constants of the triples of classes -/
noncomputable def lam : List ℤ := [0, 0, 0, 0, 0, 0, .ofNat 0x1c53c82673b90d37837dd962c43288e97e84eb7f2ac21dfe, 0, 0, .ofNat 0x10e38247db48d2fcf2418c3ab963b5fe57d96e0d0fd0dbb5, 0, 0, .negSucc 0x91267dee1e1c22921a7b38ef5b51600d41348f978179225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def cls : List (ℕ × ℕ) := [(0, 0), (0, 1), (1, 0), (1, 1)]
def tr : List (ℕ × ℕ × ℕ) := [(0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1), (1, 1, 0), (1, 1, 1)]

theorem tests : Tests cert 60 cl tab Ps lam cls tr lo up 120 14 278 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem run : patsOk cert 278 14 106 120 Ps = true :=
  pats_cons p0_ok <| pats_cons p1_ok <| pats_cons p2_ok <| pats_cons p3_ok <| pats_cons p4_ok <| pats_cons p5_ok <| pats_cons p6_ok <| pats_cons p7_ok <| pats_cons p8_ok <| pats_cons p9_ok <| pats_cons p10_ok <| pats_cons p11_ok <| pats_cons p12_ok <| rfl

/-- **No minimizer has inner products in these ranges.** -/
theorem no {x : Conf} (hx : IsMinimizer x) (hI : ∀ i j, i ≠ j → (lo (cl i) (cl j) : ℝ) ≤ 1000 * dt (x i) (x j) ∧ 1000 * dt (x i) (x j) ≤ up (cl i) (cl j)) : False :=
  typed_tab tests layoutInj_14 (by norm_num) (by norm_num) (patsOk_mem run) hx hI

end HE.N11.Ty.Pr095
