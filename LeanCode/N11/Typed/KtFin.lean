import N11.TypedTab
import N11.Typed.Layout
import N11.Typed.KtRun0
import N11.Typed.KtRun1
import N11.Typed.KtRun2
import N11.Typed.KtRun3

/-!
# The typed certificate Kt: the finite tests and the result
-/

namespace HE.N11.Ty.Kt

open HE HE.N11 HE.N11.Cover Finset

/-- the classes of the points -/
def cl : Fin 11 → ℕ := ![0, 0, 1, 1, 1, 2, 2, 2, 2, 2, 2]
/-- the types of two classes, below and above `-1/10` -/
def tab (a b : ℕ) : ℕ × ℕ := [(0, 1), (2, 2), (4, 6), (3, 3), (8, 9), (10, 12), (5, 7), (11, 13), (14, 15)].getD (3 * a + b) (0, 0)
/-- the least and the greatest inner product of two classes, times 1000 -/
def lo (a b : ℕ) : ℤ := [(-185), (-950), (-950), (-950), (-296), (-950), (-950), (-950), (-950)].getD (3 * a + b) 0
def up (a b : ℕ) : ℤ := [420, (-500), 420, (-500), 420, 420, 420, 420, 420].getD (3 * a + b) 0
/-- the constants of the triples of classes -/
noncomputable def lam : List ℤ := [0, 0, 0, 0, 0, 0, .ofNat 0x4973056b1b417a7ee97a85ed014c38297961753cf457829758, 0, 0, .negSucc 0x26d27781a6a833a5865201dc7e048fd6869e8ac30ba87d68a7b, 0, 0, .negSucc 0x15ade1f3d4d5210482d9309ff0630506d6d2567f396e63287e92, 0, 0, 0, 0, 0, .negSucc 0xadd58587f12ddcc0d1f674d2e63244626b674fb81add9895b4, 0, 0, .ofNat 0x17581dbfcc768b82da5b419263d33629193947db7693ddf15f6, 0, 0, .negSucc 0x5060335f323ad38c227f5bf313cfe23135b3a7dc0d6ecc4ada, 0, 0, 0, 0, 0, 0, 0, 0, .negSucc 0x1bb829f39926920133cee0166d6e95189ad9d3ee06b766256d, 0, 0, .ofNat 0x14e93c355409ad234e2edd882b5ec373b2931608fca44ced496, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, .negSucc 0x31a685ca43a9c7cd6ed84d88cb920aec0e1e7fdd1e1095d06c2]
def cls : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
def tr : List (ℕ × ℕ × ℕ) := [(0, 0, 1), (0, 0, 2), (0, 1, 0), (0, 1, 1), (0, 1, 2), (0, 2, 0), (0, 2, 1), (0, 2, 2), (1, 0, 0), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (2, 0, 0), (2, 0, 1), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2)]

theorem tests : Tests cert 60 cl tab Ps lam cls tr lo up 120 14 295 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem run : patsOk cert 295 14 106 120 Ps = true :=
  pats_cons p0_ok <| pats_cons p1_ok <| pats_cons p2_ok <| pats_cons p3_ok <| pats_cons p4_ok <| pats_cons p5_ok <| pats_cons p6_ok <| pats_cons p7_ok <| pats_cons p8_ok <| pats_cons p9_ok <| pats_cons p10_ok <| pats_cons p11_ok <| pats_cons p12_ok <| pats_cons p13_ok <| pats_cons p14_ok <| pats_cons p15_ok <| pats_cons p16_ok <| pats_cons p17_ok <| pats_cons p18_ok <| pats_cons p19_ok <| pats_cons p20_ok <| pats_cons p21_ok <| pats_cons p22_ok <| pats_cons p23_ok <| pats_cons p24_ok <| pats_cons p25_ok <| pats_cons p26_ok <| pats_cons p27_ok <| pats_cons p28_ok <| pats_cons p29_ok <| pats_cons p30_ok <| pats_cons p31_ok <| pats_cons p32_ok <| pats_cons p33_ok <| pats_cons p34_ok <| pats_cons p35_ok <| pats_cons p36_ok <| pats_cons p37_ok <| pats_cons p38_ok <| pats_cons p39_ok <| rfl

/-- **No minimizer has inner products in these ranges.** -/
theorem no {x : Conf} (hx : IsMinimizer x) (hI : ∀ i j, i ≠ j → (lo (cl i) (cl j) : ℝ) ≤ 1000 * dt (x i) (x j) ∧ 1000 * dt (x i) (x j) ≤ up (cl i) (cl j)) : False :=
  typed_tab tests layoutInj_14 (by norm_num) (by norm_num) (patsOk_mem run) hx hI

end HE.N11.Ty.Kt
