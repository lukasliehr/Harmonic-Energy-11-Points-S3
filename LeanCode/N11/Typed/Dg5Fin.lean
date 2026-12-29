import N11.TypedTab
import N11.Typed.Layout
import N11.Typed.Dg5Run0
import N11.Typed.Dg5Run1
import N11.Typed.Dg5Run2
import N11.Typed.Dg5Run3

/-!
# The typed certificate Dg5: the finite tests and the result
-/

namespace HE.N11.Ty.Dg5

open HE HE.N11 HE.N11.Cover Finset

/-- the classes of the points -/
def cl : Fin 11 → ℕ := ![0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2]
/-- the types of two classes, below and above `-1/10` -/
def tab (a b : ℕ) : ℕ × ℕ := [(0, 0), (0, 0), (2, 4), (1, 1), (6, 7), (8, 10), (3, 5), (9, 11), (12, 13)].getD (3 * a + b) (0, 0)
/-- the least and the greatest inner product of two classes, times 1000 -/
def lo (a b : ℕ) : ℤ := [0, (-1000), (-1000), (-1000), (-500), (-1000), (-1000), (-1000), (-1000)].getD (3 * a + b) 0
def up (a b : ℕ) : ℤ := [0, (-500), 608, (-500), 608, 608, 608, 608, 608].getD (3 * a + b) 0
/-- the constants of the triples of classes -/
noncomputable def lam : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, .ofNat 0x134588bd8e6ff01257a5ec0cef1ba96dac7a844b25, 0, 0, .negSucc 0x276dafcef0578f46335e695912a28877d134b7db890, 0, 0, 0, 0, 0, 0, 0, 0, .ofNat 0x6f2af39b7339e13bd1179348fce94dd851548ec7d8, 0, 0, .ofNat 0x5b3a97fd2bb0ce0b4fd5490333b8827bc05fc8e9f3, 0, 0, 0, 0, 0, 0, 0, 0, .negSucc 0x2a2221eae9cffbca62ceed5f334510efa2696fb712, 0, 0, .ofNat 0x5f0bc5c4853f168569824c5f3975de20bb2d2091db, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, .negSucc 0x22667bdcf0bfb09230815a051ba28877d134b7db890]
def cls : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)]
def tr : List (ℕ × ℕ × ℕ) := [(0, 1, 1), (0, 1, 2), (0, 2, 1), (0, 2, 2), (1, 0, 1), (1, 0, 2), (1, 1, 0), (1, 1, 1), (1, 1, 2), (1, 2, 0), (1, 2, 1), (1, 2, 2), (2, 0, 1), (2, 0, 2), (2, 1, 0), (2, 1, 1), (2, 1, 2), (2, 2, 0), (2, 2, 1), (2, 2, 2)]

theorem tests : Tests cert 60 cl tab Ps lam cls tr lo up 91 12 248 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
   by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem run : patsOk cert 248 12 79 91 Ps = true :=
  pats_cons p0_ok <| pats_cons p1_ok <| pats_cons p2_ok <| pats_cons p3_ok <| pats_cons p4_ok <| pats_cons p5_ok <| pats_cons p6_ok <| pats_cons p7_ok <| pats_cons p8_ok <| pats_cons p9_ok <| pats_cons p10_ok <| pats_cons p11_ok <| pats_cons p12_ok <| pats_cons p13_ok <| pats_cons p14_ok <| pats_cons p15_ok <| pats_cons p16_ok <| pats_cons p17_ok <| pats_cons p18_ok <| pats_cons p19_ok <| pats_cons p20_ok <| pats_cons p21_ok <| pats_cons p22_ok <| pats_cons p23_ok <| pats_cons p24_ok <| pats_cons p25_ok <| pats_cons p26_ok <| pats_cons p27_ok <| pats_cons p28_ok <| pats_cons p29_ok <| pats_cons p30_ok <| pats_cons p31_ok <| rfl

/-- **No minimizer has inner products in these ranges.** -/
theorem no {x : Conf} (hx : IsMinimizer x) (hI : ∀ i j, i ≠ j → (lo (cl i) (cl j) : ℝ) ≤ 1000 * dt (x i) (x j) ∧ 1000 * dt (x i) (x j) ≤ up (cl i) (cl j)) : False :=
  typed_tab tests CAP.Wsos.layoutInj_12 (by norm_num) (by norm_num) (patsOk_mem run) hx hI

end HE.N11.Ty.Dg5
