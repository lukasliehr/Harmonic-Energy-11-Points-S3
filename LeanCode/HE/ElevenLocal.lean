module

public import HE.ElevenBlock
public import Mathlib.Data.Real.Sqrt

/-!
# The local lemma for eleven points: a solution near the centre is unique

`Crt` collects the finite facts about the centre `c`. If `t` solves the balance equations and `∑ (t - c)² ≤ (1/50)²`, then `t` is close to an explicit
point `c + z` (`Crt.near`), and two such solutions are equal (`Crt.unique`).
-/

@[expose] public section

namespace HE.L11

open Finset

/-- The balance equations. -/
def Bal (t : ℕ → ℕ → ℝ) : Prop :=
  ∀ i < 11, ∀ k < 11, k ≠ i → ∑ j ∈ (range 11).filter (· ≠ i), ((1 - t i j)⁻¹) ^ 2 * (t j k - t i j * t i k) = 0

/-- The intended linear part of the rows for the pairs: the projection along `S`. -/
noncomputable def Th (S : ℕ → ℕ → ℕ → ℝ) (o : ℕ × ℕ) (i j : ℕ) : ℝ := (if (i, j) = o then 1 else 0) - ∑ m ∈ range 2, S m o.1 o.2 * S m i j

/-- The finite facts. -/
structure Crt (c P : ℕ → ℕ → ℝ) (S : ℕ → ℕ → ℕ → ℝ) (κ : ℕ × ℕ → ℕ → ℕ → ℝ) (μ : ℕ → ℕ → ℕ → ℝ) : Prop where
  hc : Sym c
  hP : Sym P
  hS : ∀ m, Sym (S m)
  c1 : ∀ i < 11, c i i = 1
  Pc : ∀ i < 11, ∀ j < 11, i ≠ j → P i j * (1 - c i j) = 1
  P0 : ∀ i j, 0 ≤ P i j
  P2 : ∀ i j, P i j ≤ 5 / 3
  S1 : ∀ m i j, |S m i j| ≤ 1
  SS : ∀ y : ℕ → ℝ, SE 11 (fun i j => (∑ m ∈ range 2, y m * S m i j) ^ 2) ≤ ∑ m ∈ range 2, y m ^ 2
  hard : Bnd 11 (Ed 11) κ c P 2 S (Th S) (48 / 10 ^ 11) (1 / 10 ^ 9) 22 (33 / 4) (53 / 25) 56 (127 / 10)
  soft : Bnd 11 (range 2) μ c P 2 S S (1 / 10 ^ 12) (1 / 10 ^ 9) 310 178 (1 / 10 ^ 4) 930 545
  κ1 : ∀ o ∈ Ed 11, ∀ i k, |κ o i k| ≤ 64
  μ1 : ∀ m < 2, ∀ i k, |μ m i k| ≤ 64

/-- The explicit approximation of the solution. -/
noncomputable def zz (c P : ℕ → ℕ → ℝ) (S : ℕ → ℕ → ℕ → ℝ) (κ : ℕ × ℕ → ℕ → ℕ → ℝ) (μ : ℕ → ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  -SE 11 (gK 11 (κ (i, j)) c P) - ∑ m ∈ range 2, S m i j * SE 11 (gK 11 (μ m) c P)

theorem L2.point {α : Type} {O : Finset α} {z : α → ℝ} {B : ℝ} (h : L2 O z B) {o : α} (ho : o ∈ O) : |z o| ≤ B :=
  abs_le_of_sq_le_sq ((single_le_sum (f := fun o => z o ^ 2) (fun _ _ => sq_nonneg _) ho).trans h.le) h.nonneg

theorem mem_Ed {N i j : ℕ} (hi : i < N) (hj : j < N) (hij : i < j) : (i, j) ∈ Ed N :=
  mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hi, mem_range.2 hj⟩, hij⟩

/-- The contraction for large distances. -/
theorem scalar_far {r W Y : ℝ} (hr : 1 / 10 ^ 6 ≤ r) (hr2 : r ≤ 1 / 50) (hW : 0 ≤ W) (hY : 0 ≤ Y) (hWr : W ≤ r) (hYr : Y ≤ r) (h : r ≤ W + Y)
    (h1 : W ≤ 48 / 10 ^ 11 + (1 / 10 ^ 9 * r + (22 * W ^ 2 + (33 / 4 * W * Y + 33 / 4 * W * Y) + 53 / 25 * Y ^ 2 + r ^ 2 * (56 * W + 127 / 10 * Y))))
    (h2 : Y ≤ 1 / 10 ^ 12 + (1 / 10 ^ 9 * r + (310 * W ^ 2 + (178 * W * Y + 178 * W * Y) + 1 / 10 ^ 4 * Y ^ 2 + r ^ 2 * (930 * W + 545 * Y)))) : False := by
  have r0 : 0 < r := by linarith
  obtain ⟨a, rfl⟩ : ∃ a, W = a * r := ⟨W / r, by field_simp⟩
  obtain ⟨b, rfl⟩ : ∃ b, Y = b * r := ⟨Y / r, by field_simp⟩
  have a0 : 0 ≤ a := by by_contra c; push Not at c; nlinarith
  have b0 : 0 ≤ b := by by_contra c; push Not at c; nlinarith
  have a1 : a ≤ 1 := by by_contra c; push Not at c; nlinarith
  have b1 : b ≤ 1 := by by_contra c; push Not at c; nlinarith
  have hab : 1 ≤ a + b := by by_contra c; push Not at c; nlinarith
  have rr : r ^ 2 ≤ r / 50 := by nlinarith
  have rrr : r ^ 3 ≤ r / 2500 := by
    have : r ^ 3 = r * r ^ 2 := by ring
    rw [this]
    calc r * r ^ 2 ≤ r * (r / 50) := mul_le_mul_of_nonneg_left rr r0.le
      _ ≤ r * (1 / 2500) := mul_le_mul_of_nonneg_left (by linarith) r0.le
      _ = r / 2500 := by ring
  -- the first inequality, divided by r
  have g1 : a ≤ 1 / 1000 + (22 * a ^ 2 + 33 / 2 * a * b + 53 / 25 * b ^ 2) / 50 + (56 * a + 127 / 10 * b) / 2500 := by
    have k1 : 0 ≤ 22 * a ^ 2 + 33 / 2 * a * b + 53 / 25 * b ^ 2 := by positivity
    have k2 : 0 ≤ 56 * a + 127 / 10 * b := by positivity
    have e : a * r ≤ r * (1 / 1000 + (22 * a ^ 2 + 33 / 2 * a * b + 53 / 25 * b ^ 2) / 50 + (56 * a + 127 / 10 * b) / 2500) := by
      have t1 := mul_le_mul_of_nonneg_right rr k1
      have t2 := mul_le_mul_of_nonneg_right rrr k2
      have t3 : 48 / 10 ^ 11 + (1 / 10 ^ 9 * r + (22 * (a * r) ^ 2 + (33 / 4 * (a * r) * (b * r) + 33 / 4 * (a * r) * (b * r)) + 53 / 25 * (b * r) ^ 2 + r ^ 2 * (56 * (a * r) + 127 / 10 * (b * r))))
          = 48 / 10 ^ 11 + 1 / 10 ^ 9 * r + r ^ 2 * (22 * a ^ 2 + 33 / 2 * a * b + 53 / 25 * b ^ 2) + r ^ 3 * (56 * a + 127 / 10 * b) := by ring
      rw [t3] at h1
      generalize 22 * a ^ 2 + 33 / 2 * a * b + 53 / 25 * b ^ 2 = Q at *
      generalize 56 * a + 127 / 10 * b = C at *
      have t4 : r * (1 / 1000 + Q / 50 + C / 2500) = r / 1000 + r / 50 * Q + r / 2500 * C := by ring
      rw [t4]
      linarith
    exact le_of_mul_le_mul_left (by rw [mul_comm r a]; exact e) r0
  have g2 : b ≤ 1 / 1000 + (310 * a ^ 2 + 356 * a * b + 1 / 10 ^ 4 * b ^ 2) / 50 + (930 * a + 545 * b) / 2500 := by
    have k1 : 0 ≤ 310 * a ^ 2 + 356 * a * b + 1 / 10 ^ 4 * b ^ 2 := by positivity
    have k2 : 0 ≤ 930 * a + 545 * b := by positivity
    have e : b * r ≤ r * (1 / 1000 + (310 * a ^ 2 + 356 * a * b + 1 / 10 ^ 4 * b ^ 2) / 50 + (930 * a + 545 * b) / 2500) := by
      have t1 := mul_le_mul_of_nonneg_right rr k1
      have t2 := mul_le_mul_of_nonneg_right rrr k2
      have t3 : 1 / 10 ^ 12 + (1 / 10 ^ 9 * r + (310 * (a * r) ^ 2 + (178 * (a * r) * (b * r) + 178 * (a * r) * (b * r)) + 1 / 10 ^ 4 * (b * r) ^ 2 + r ^ 2 * (930 * (a * r) + 545 * (b * r))))
          = 1 / 10 ^ 12 + 1 / 10 ^ 9 * r + r ^ 2 * (310 * a ^ 2 + 356 * a * b + 1 / 10 ^ 4 * b ^ 2) + r ^ 3 * (930 * a + 545 * b) := by ring
      rw [t3] at h2
      generalize 310 * a ^ 2 + 356 * a * b + 1 / 10 ^ 4 * b ^ 2 = Q at *
      generalize 930 * a + 545 * b = C at *
      have t4 : r * (1 / 1000 + Q / 50 + C / 2500) = r / 1000 + r / 50 * Q + r / 2500 * C := by ring
      rw [t4]
      linarith
    exact le_of_mul_le_mul_left (by rw [mul_comm r b]; exact e) r0
  clear h1 h2 rr rrr
  have ab : a * b ≤ a := mul_le_of_le_one_right a0 b1
  have bb : b ^ 2 ≤ 1 := pow_le_one₀ b0 b1
  have h8 : a ≤ 2 / 25 := by
    by_contra c; push Not at c
    have q1 := mul_nonneg (sub_nonneg.2 c.le) (sub_nonneg.2 a1)
    have q2 : (a - 2 / 25) * (1 - a) = 27 / 25 * a - a ^ 2 - 2 / 25 := by ring
    have q3 : 33 / 2 * a * b = 33 / 2 * (a * b) := by ring
    rw [q2] at q1
    rw [q3] at g1
    linarith
  have aa : a ^ 2 ≤ 4 / 625 := (pow_le_pow_left₀ a0 h8 2).trans (by norm_num)
  have q4 : 356 * a * b = 356 * (a * b) := by ring
  rw [q4] at g2
  linarith

/-- Near the centre the distances are tiny. -/
theorem scalar_near {r W Y : ℝ} (hr2 : r < 1 / 10 ^ 6) (hW : 0 ≤ W) (hY : 0 ≤ Y) (hWr : W ≤ r) (hYr : Y ≤ r) (h : r ≤ W + Y)
    (h1 : W ≤ 48 / 10 ^ 11 + (1 / 10 ^ 9 * r + (22 * W ^ 2 + (33 / 4 * W * Y + 33 / 4 * W * Y) + 53 / 25 * Y ^ 2 + r ^ 2 * (56 * W + 127 / 10 * Y))))
    (h2 : Y ≤ 1 / 10 ^ 12 + (1 / 10 ^ 9 * r + (310 * W ^ 2 + (178 * W * Y + 178 * W * Y) + 1 / 10 ^ 4 * Y ^ 2 + r ^ 2 * (930 * W + 545 * Y)))) :
    r ≤ 49 / 10 ^ 11 := by
  have r0 : 0 ≤ r := hW.trans hWr
  have a1 : W ^ 2 ≤ r / 10 ^ 6 := by nlinarith
  have a2 : W * Y ≤ r / 10 ^ 6 := by nlinarith
  have a3 : Y ^ 2 ≤ r / 10 ^ 6 := by nlinarith
  have a4 : r ^ 2 ≤ r / 10 ^ 6 := by nlinarith
  have a5 : r ^ 2 * W ≤ r / 10 ^ 6 := by nlinarith [mul_nonneg (sq_nonneg r) hW]
  have a6 : r ^ 2 * Y ≤ r / 10 ^ 6 := by nlinarith [mul_nonneg (sq_nonneg r) hY]
  nlinarith

section

variable {c P : ℕ → ℕ → ℝ} {S : ℕ → ℕ → ℕ → ℝ} {κ : ℕ × ℕ → ℕ → ℕ → ℝ} {μ : ℕ → ℕ → ℕ → ℝ} (H : Crt c P S κ μ)

/-- The linear part of the rows for the pairs. -/
theorem SE_Th (x : ℕ → ℕ → ℝ) {i j : ℕ} (hi : i < 11) (hj : j < 11) (hij : i < j) :
    SE 11 (fun a b => x a b * Th S (i, j) a b) = x i j - ∑ m ∈ range 2, SE 11 (fun a b => x a b * S m a b) * S m i j := by
  have e1 : SE 11 (fun a b => x a b * Th S (i, j) a b) = SE 11 (fun a b => if (a, b) = (i, j) then x a b else 0)
      + -1 * SE 11 (fun a b => ∑ m ∈ range 2, S m i j * (x a b * S m a b)) := by
    rw [← SE_mul, ← SE_add]
    refine SE_congr fun a b _ _ _ => ?_
    unfold Th
    have : ∑ m ∈ range 2, S m i j * (x a b * S m a b) = x a b * ∑ m ∈ range 2, S m i j * S m a b := by
      rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    rw [this]
    split_ifs <;> ring
  have e2 : SE 11 (fun a b => if (a, b) = (i, j) then x a b else 0) = x i j := by
    unfold SE
    rw [sum_eq_single (i, j)]
    · simp
    · intro e _ he
      exact if_neg (by simpa using he)
    · intro h; exact absurd (mem_Ed hi hj hij) h
  rw [e1, e2, SE_sum]
  have : ∑ m ∈ range 2, SE 11 (fun a b => S m i j * (x a b * S m a b)) = ∑ m ∈ range 2, SE 11 (fun a b => x a b * S m a b) * S m i j :=
    sum_congr rfl fun m _ => by rw [SE_mul, mul_comm]
  rw [this]; ring

include H

/-- **A solution near the centre is close to the explicit point.** -/
theorem Crt.near {t : ℕ → ℕ → ℝ} (ht : Sym t) (h1 : ∀ i < 11, t i i = 1) (hb : Bal t) (hn : SE 11 (fun i j => (t i j - c i j) ^ 2) ≤ (1 / 50) ^ 2) :
    ∀ i < 11, ∀ j < 11, i < j → |t i j - c i j - zz c P S κ μ i j| ≤ 5 / 10 ^ 16 ∧ |t i j - c i j| ≤ 5 / 10 ^ 10 := by
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ → ℝ, x = fun i j => t i j - c i j := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, y = fun m => SE 11 fun a b => x a b * S m a b := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ → ℕ → ℝ, w = fun i j => x i j - ∑ m ∈ range 2, y m * S m i j := ⟨_, rfl⟩
  have hxs : Sym x := fun i j => by rw [hx]; dsimp only; rw [ht i j, H.hc i j]
  have hws : Sym w := fun i j => by rw [hw]; dsimp only; rw [hxs i j]; congr 1; exact sum_congr rfl fun m _ => by rw [H.hS m i j]
  have hxw : ∀ i j, x i j = w i j + ∑ m ∈ range 2, y m * S m i j := fun i j => by rw [hw]; ring
  have hx0 : ∀ i < 11, x i i = 0 := fun i hi => by rw [hx]; dsimp only; rw [h1 i hi, H.c1 i hi, sub_self]
  have hn : SE 11 (fun i j => x i j ^ 2) ≤ (1 / 50) ^ 2 := by rw [hx]; exact hn
  have nx : 0 ≤ SE 11 fun i j => x i j ^ 2 := SE_nonneg fun _ _ => sq_nonneg _
  have nw : 0 ≤ SE 11 fun i j => w i j ^ 2 := SE_nonneg fun _ _ => sq_nonneg _
  have ny : 0 ≤ ∑ m ∈ range 2, y m ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  -- Pythagoras
  have py : SE 11 (fun i j => w i j ^ 2) + ∑ m ∈ range 2, y m ^ 2 ≤ SE 11 fun i j => x i j ^ 2 := by
    have e1 : SE 11 (fun i j => w i j ^ 2) = SE 11 (fun i j => x i j ^ 2) + (-2 * SE 11 (fun i j => ∑ m ∈ range 2, y m * (x i j * S m i j))
        + SE 11 (fun i j => (∑ m ∈ range 2, y m * S m i j) ^ 2)) := by
      rw [← SE_mul, ← SE_add, ← SE_add]
      refine SE_congr fun i j _ _ _ => ?_
      have : ∑ m ∈ range 2, y m * (x i j * S m i j) = x i j * ∑ m ∈ range 2, y m * S m i j := by
        rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
      rw [this, hw]; ring
    have e2 : SE 11 (fun i j => ∑ m ∈ range 2, y m * (x i j * S m i j)) = ∑ m ∈ range 2, y m ^ 2 := by
      rw [SE_sum]
      refine sum_congr rfl fun m _ => ?_
      rw [SE_mul, sq]; congr 1; rw [hy]
    have := H.SS y
    rw [e1, e2]; linarith
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (SE 11 fun i j => x i j ^ 2) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = Real.sqrt (SE 11 fun i j => w i j ^ 2) := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Real.sqrt (∑ m ∈ range 2, y m ^ 2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := hr ▸ Real.sqrt_nonneg _
  have W0 : 0 ≤ W := hW ▸ Real.sqrt_nonneg _
  have Y0 : 0 ≤ Y := hY ▸ Real.sqrt_nonneg _
  have r2 : r ^ 2 = SE 11 fun i j => x i j ^ 2 := by rw [hr]; exact Real.sq_sqrt nx
  have W2 : W ^ 2 = SE 11 fun i j => w i j ^ 2 := by rw [hW]; exact Real.sq_sqrt nw
  have Y2 : Y ^ 2 = ∑ m ∈ range 2, y m ^ 2 := by rw [hY]; exact Real.sq_sqrt ny
  have hWr : W ≤ r := abs_le_of_sq_le_sq' (by rw [W2, r2]; linarith) r0 |>.2
  have hYr : Y ≤ r := abs_le_of_sq_le_sq' (by rw [Y2, r2]; linarith) r0 |>.2
  have hr50 : r ≤ 1 / 50 := abs_le_of_sq_le_sq' (by rw [r2]; exact hn) (by norm_num) |>.2
  have hrs : r ≤ W + Y := by
    have a : L2 (Ed 11) (fun e => w e.1 e.2 + ∑ m ∈ range 2, y m * S m e.1 e.2) (W + Y) :=
      L2.add ⟨W0, W2.symm.le⟩ ⟨Y0, by rw [Y2]; exact H.SS y⟩
    refine abs_le_of_sq_le_sq' ?_ a.nonneg |>.2
    rw [r2]
    refine le_trans (le_of_eq ?_) a.le
    exact sum_congr rfl fun e _ => by dsimp only; rw [hxw]
  have hpt : ∀ i < 11, ∀ j < 11, i ≠ j → |x i j| ≤ r := by
    have a : ∀ i < 11, ∀ j < 11, i < j → |x i j| ≤ r := fun i hi j hj hij =>
      L2.point (O := Ed 11) (z := fun e => x e.1 e.2) ⟨r0, r2.symm.le⟩ (mem_Ed hi hj hij)
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact a i hi j hj h
    · rw [hxs]; exact a j hj i hi h
  have hs : ∀ i < 11, ∀ j < 11, i ≠ j → |P i j * x i j| ≤ 1 / 30 := by
    intro i hi j hj hij
    rw [abs_mul, abs_of_nonneg (H.P0 i j)]
    calc P i j * |x i j| ≤ 5 / 3 * (1 / 50) := mul_le_mul (H.P2 i j) ((hpt i hi j hj hij).trans hr50) (abs_nonneg _) (by norm_num)
      _ = 1 / 30 := by norm_num
  have htx : ∀ i j, t i j = c i j + x i j := fun i j => by rw [hx]; ring
  have B1 := H.hard.le hxw H.hc H.hP H.P0 H.hS hws H.c1 hx0 H.Pc hs htx hb r0 W0 Y0 r2.symm.le W2.symm.le Y2.symm.le
  have B2 := H.soft.le hxw H.hc H.hP H.P0 H.hS hws H.c1 hx0 H.Pc hs htx hb r0 W0 Y0 r2.symm.le W2.symm.le Y2.symm.le
  have lh : ∀ o ∈ Ed 11, SE 11 (fun a b => x a b * Th S o a b) = w o.1 o.2 := by
    intro o ho
    rw [Ed, mem_filter, mem_product, mem_range, mem_range] at ho
    rw [SE_Th x ho.1.1 ho.1.2 ho.2, hw, hy]
  have G1 : L2 (Ed 11) (fun o => SE 11 (gK 11 (κ o) c P)) (48 / 10 ^ 11) := ⟨H.hard.pos.1, H.hard.con⟩
  have G2 : L2 (range 2) (fun o => SE 11 (gK 11 (μ o) c P)) (1 / 10 ^ 12) := ⟨H.soft.pos.1, H.soft.con⟩
  have i1 : W ≤ 48 / 10 ^ 11 + (1 / 10 ^ 9 * r + (22 * W ^ 2 + (33 / 4 * W * Y + 33 / 4 * W * Y) + 53 / 25 * Y ^ 2 + r ^ 2 * (56 * W + 127 / 10 * Y))) := by
    have a := (G1.neg.add B1).congr (z' := fun o => w o.1 o.2) fun o ho => by rw [lh o ho]; ring
    exact abs_le_of_sq_le_sq' (W2.trans_le a.le) a.nonneg |>.2
  have i2 : Y ≤ 1 / 10 ^ 12 + (1 / 10 ^ 9 * r + (310 * W ^ 2 + (178 * W * Y + 178 * W * Y) + 1 / 10 ^ 4 * Y ^ 2 + r ^ 2 * (930 * W + 545 * Y))) := by
    have a := (G2.neg.add B2).congr (z' := y) fun o ho => by rw [hy]; ring
    exact abs_le_of_sq_le_sq' (Y2.trans_le a.le) a.nonneg |>.2
  have r6 : r < 1 / 10 ^ 6 := by
    by_contra h; push Not at h
    exact scalar_far h hr50 W0 Y0 hWr hYr hrs i1 i2
  have r10 := scalar_near r6 W0 Y0 hWr hYr hrs i1 i2
  have s1 : W ^ 2 ≤ r ^ 2 := by rw [sq, sq]; exact mul_le_mul hWr hWr W0 r0
  have s2 : W * Y ≤ r ^ 2 := by rw [sq]; exact mul_le_mul hWr hYr Y0 r0
  have s3 : Y ^ 2 ≤ r ^ 2 := by rw [sq, sq]; exact mul_le_mul hYr hYr Y0 r0
  have s4 : r ^ 2 ≤ 241 / 10 ^ 21 := by nlinarith
  have s5 : r ^ 2 * W ≤ r ^ 2 / 10 ^ 9 := by nlinarith [sq_nonneg r]
  have s6 : r ^ 2 * Y ≤ r ^ 2 / 10 ^ 9 := by nlinarith [sq_nonneg r]
  intro i hi j hj hij
  have x0 := (hpt i hi j hj hij.ne).trans r10
  have ex : t i j - c i j = x i j := by rw [hx]
  rw [ex]
  refine ⟨?_, by linarith⟩
  have p1 := B1.point (mem_Ed hi hj hij)
  rw [lh _ (mem_Ed hi hj hij)] at p1
  have p2 := fun m (hm : m ∈ range 2) => B2.point hm
  have e : x i j - zz c P S κ μ i j = (w i j + SE 11 (gK 11 (κ (i, j)) c P)) + ∑ m ∈ range 2, (SE 11 (fun a b => x a b * S m a b) + SE 11 (gK 11 (μ m) c P)) * S m i j := by
    unfold zz
    rw [hxw i j, hy]
    simp only [add_mul, sum_add_distrib]
    have : ∑ m ∈ range 2, S m i j * SE 11 (gK 11 (μ m) c P) = ∑ m ∈ range 2, SE 11 (gK 11 (μ m) c P) * S m i j := sum_congr rfl fun m _ => mul_comm _ _
    rw [this]; ring
  rw [e]
  have p3 : |∑ m ∈ range 2, (SE 11 (fun a b => x a b * S m a b) + SE 11 (gK 11 (μ m) c P)) * S m i j|
      ≤ ∑ m ∈ range 2, (1 / 10 ^ 9 * r + (310 * W ^ 2 + (178 * W * Y + 178 * W * Y) + 1 / 10 ^ 4 * Y ^ 2 + r ^ 2 * (930 * W + 545 * Y))) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
    rw [abs_mul]
    calc _ ≤ _ * (1 : ℝ) := mul_le_mul (p2 m hm) (H.S1 m i j) (abs_nonneg _) B2.nonneg
      _ = _ := mul_one _
  refine (abs_add_le _ _).trans ?_
  dsimp only at p1
  rw [sum_const, card_range, nsmul_eq_mul] at p3
  push_cast at p3
  linarith

end

end HE.L11
