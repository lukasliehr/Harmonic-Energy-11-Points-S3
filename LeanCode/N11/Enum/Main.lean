import N11.RootSound
import N11.Enum.Run0
import N11.Enum.Run1
import N11.Enum.Run2

/-! # Every graph of a minimizer fits to a root. -/

namespace HE.N11.Dag.Enum

/-- **A graph on 11 points without triangles, without two points with three common neighbours, and with all degrees between 1 and 4 fits to one of the 2571 roots.** -/
theorem roots {A : Fin 11 → Fin 11 → Prop} (G : Gr A) : ∃ r ∈ rs, ∃ σ : Equiv.Perm (Fin 11), ∀ i j : Fin 11, i < j →
    (r.testBit (pn i j) = true → A (σ i) (σ j)) ∧ (A (σ i) (σ j) → r.testBit (pn i j) = true ∨ r.testBit (55 + pn i j) = true) := by
  have L1 : Lev A T1 1 1 := lev_one G (by decide +kernel)
  have h : ∀ k < 0, ∃ P, go (tgT T2 2) false (T1.get k) 1 P 0 0 0 4 = true := fun k h => absurd h (Nat.not_lt_zero k)
  replace h := lvl_add h (l := 1) (by decide +kernel) l1_0
  have L2 : Lev A T2 2 2 := lev_succ G (by norm_num) L1 h
  clear h L1
  have h : ∀ k < 0, ∃ P, go (tgT T3 3) false (T2.get k) 2 P 0 0 0 4 = true := fun k h => absurd h (Nat.not_lt_zero k)
  replace h := lvl_add h (l := 2) (by decide +kernel) l2_0
  have L3 : Lev A T3 3 3 := lev_succ G (by norm_num) L2 h
  clear h L2
  have h : ∀ k < 0, ∃ P, go (tgT T4 7) false (T3.get k) 3 P 0 0 0 4 = true := fun k h => absurd h (Nat.not_lt_zero k)
  replace h := lvl_add h (l := 3) (by decide +kernel) l3_0
  have L4 : Lev A T4 7 4 := lev_succ G (by norm_num) L3 h
  clear h L3
  have h : ∀ k < 0, ∃ P, go (tgT T5 13) false (T4.get k) 4 P 0 0 0 4 = true := fun k h => absurd h (Nat.not_lt_zero k)
  replace h := lvl_add h (l := 7) (by decide +kernel) l4_0
  have L5 : Lev A T5 13 5 := lev_succ G (by norm_num) L4 h
  clear h L4
  have h : ∀ k < 0, ∃ P, go (tgT T6 31) false (T5.get k) 5 P 0 0 0 4 = true := fun k h => absurd h (Nat.not_lt_zero k)
  replace h := lvl_add h (l := 13) (by decide +kernel) l5_0
  have L6 : Lev A T6 31 6 := lev_succ G (by norm_num) L5 h
  clear h L5
  have h : ∀ k < 0, ∃ P, go (tgT T7 75) false (T6.get k) 6 P 0 0 0 4 = true := fun k h => absurd h (Nat.not_lt_zero k)
  replace h := lvl_add h (l := 31) (by decide +kernel) l6_0
  have L7 : Lev A T7 75 7 := lev_succ G (by norm_num) L6 h
  clear h L6
  have h : ∀ k < 0, ∃ P, go (tgT T8 236) false (T7.get k) 7 P 0 0 0 4 = true := fun k h => absurd h (Nat.not_lt_zero k)
  replace h := lvl_add h (l := 75) (by decide +kernel) l7_0
  have L8 : Lev A T8 236 8 := lev_succ G (by norm_num) L7 h
  clear h L7
  have h : ∀ k < 0, ∃ P, go (tgT T9 829) false (T8.get k) 8 P 0 0 0 4 = true := fun k h => absurd h (Nat.not_lt_zero k)
  replace h := lvl_add h (l := 236) (by decide +kernel) l8_0
  have L9 : Lev A T9 829 9 := lev_succ G (by norm_num) L8 h
  clear h L8
  have h : ∀ k < 0, ∃ P, go (tgT T10 3799) false (T9.get k) 9 P 0 0 0 4 = true := fun k h => absurd h (Nat.not_lt_zero k)
  replace h := lvl_add h (l := 400) (by decide +kernel) l9_0
  replace h := lvl_add h (l := 400) (by decide +kernel) l9_400
  replace h := lvl_add h (l := 29) (by decide +kernel) l9_800
  have L10 : Lev A T10 3799 10 := lev_succ G (by norm_num) L9 h
  clear h L9
  have h : ∀ k < 0, ∃ P, go (tgR TR 2571) true (T10.get k) 10 P 0 0 0 4 = true := fun k h => absurd h (Nat.not_lt_zero k)
  replace h := lvl_add h (l := 400) (by decide +kernel) l10_0
  replace h := lvl_add h (l := 400) (by decide +kernel) l10_400
  replace h := lvl_add h (l := 400) (by decide +kernel) l10_800
  replace h := lvl_add h (l := 400) (by decide +kernel) l10_1200
  replace h := lvl_add h (l := 400) (by decide +kernel) l10_1600
  replace h := lvl_add h (l := 400) (by decide +kernel) l10_2000
  replace h := lvl_add h (l := 400) (by decide +kernel) l10_2400
  replace h := lvl_add h (l := 400) (by decide +kernel) l10_2800
  replace h := lvl_add h (l := 400) (by decide +kernel) l10_3200
  replace h := lvl_add h (l := 199) (by decide +kernel) l10_3600
  exact lev_roots G (by decide +kernel) L10 roots_ok h

end HE.N11.Dag.Enum
