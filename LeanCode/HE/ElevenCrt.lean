module

public import HE.ElevenSound
public import HE.ElevenChk1
public import HE.ElevenChk2
public import HE.ElevenChk3

/-!
# The local lemma for eleven points: the finite facts

`crt`: the kernel tests `k0, …, k11` give the finite facts `Crt` about the centre.
-/

@[expose] public section

namespace HE.L11

open Finset

/-! ## From the tests to the sums over the rows -/

theorem allB_iff (f : ℕ → Bool) : ∀ n, allB f n = true → ∀ q < n, f q = true
  | 0, _, q, h => absurd h (Nat.not_lt_zero q)
  | n + 1, h, q, hq => by
    rw [allB] at h
    cases e : f n
    · rw [e] at h; exact absurd h (by simp)
    · rw [e] at h
      rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h1 | rfl
      · exact allB_iff f n h q h1
      · exact e

/-- The rounded bound. -/
noncomputable def rb (T q : ℕ) : ℕ := Nat.shiftLeft (dig 64 T q) (unit q)

theorem chk_le {T a n : ℕ} (h : chk T a n = true) {q : ℕ} (hq : q < 169) : sumR q a n ≤ rb T q := by
  have := allB_iff _ _ h q hq
  exact Nat.le_of_ble_eq_true this

theorem sumR_eq (q a : ℕ) : ∀ n, sumR q a n = ∑ k ∈ range n, val (a + k) q
  | 0 => rfl
  | n + 1 => by rw [sumR, sum_range_succ, sumR_eq q a n]; rfl

theorem sumR_add (q a m : ℕ) : ∀ n, sumR q a (m + n) = sumR q a m + sumR q (a + m) n
  | 0 => rfl
  | n + 1 => by
    rw [← Nat.add_assoc, sumR, sumR_add q a m n, sumR]
    simp only [Nat.add_eq, Nat.add_assoc]

/-- The sum of the rounded bounds. -/
noncomputable def totH (q : ℕ) : ℕ := rb B0 q + rb B1 q + rb B2 q + rb B3 q + rb B4 q + rb B5 q + rb B6 q + rb B7 q + rb B8 q + rb B9 q + rb B10 q

theorem hard_le {q : ℕ} (hq : q < 169) : ∑ o ∈ range 55, val o q ≤ totH q := by
  have e : ∑ o ∈ range 55, val o q = sumR q 0 55 := by rw [sumR_eq]; simp only [Nat.zero_add]
  have a1 : sumR q 0 10 = sumR q 0 5 + sumR q 5 5 := sumR_add q 0 5 5
  have a2 : sumR q 0 15 = sumR q 0 10 + sumR q 10 5 := sumR_add q 0 10 5
  have a3 : sumR q 0 20 = sumR q 0 15 + sumR q 15 5 := sumR_add q 0 15 5
  have a4 : sumR q 0 25 = sumR q 0 20 + sumR q 20 5 := sumR_add q 0 20 5
  have a5 : sumR q 0 30 = sumR q 0 25 + sumR q 25 5 := sumR_add q 0 25 5
  have a6 : sumR q 0 35 = sumR q 0 30 + sumR q 30 5 := sumR_add q 0 30 5
  have a7 : sumR q 0 40 = sumR q 0 35 + sumR q 35 5 := sumR_add q 0 35 5
  have a8 : sumR q 0 45 = sumR q 0 40 + sumR q 40 5 := sumR_add q 0 40 5
  have a9 : sumR q 0 50 = sumR q 0 45 + sumR q 45 5 := sumR_add q 0 45 5
  have a10 : sumR q 0 55 = sumR q 0 50 + sumR q 50 5 := sumR_add q 0 50 5
  have h0 := chk_le k0 hq
  have h1 := chk_le k1 hq
  have h2 := chk_le k2 hq
  have h3 := chk_le k3 hq
  have h4 := chk_le k4 hq
  have h5 := chk_le k5 hq
  have h6 := chk_le k6 hq
  have h7 := chk_le k7 hq
  have h8 := chk_le k8 hq
  have h9 := chk_le k9 hq
  have h10 := chk_le k10 hq
  rw [e, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
  unfold totH
  gcongr

theorem soft_le {q : ℕ} (hq : q < 169) : ∑ m ∈ range 2, val (55 + m) q ≤ rb B11 q := by
  rw [← sumR_eq]; exact chk_le k11 hq

/-- The sum over the pairs is the sum over their numbers. -/
theorem sum_tri (f : ℕ → ℝ) : ∑ p ∈ Ed 11, f (tri p.1 p.2) = ∑ o ∈ range 55, f o := by
  rw [Ed_eq, List.sum_toFinset _ pl_nodup, ← List.toFinset_range, List.sum_toFinset _ List.nodup_range, ← pl_tri, List.map_map]
  rfl

theorem scaled {α : Type} {s : Finset α} {f : α → ℝ} {g : α → ℕ} {u b : ℝ} {t : ℕ} (hu : 0 < u) (h1 : ∀ a ∈ s, (g a : ℝ) = u * f a) (h2 : ∑ a ∈ s, (g a : ℝ) ≤ t)
    (h3 : (t : ℝ) ≤ u * b) : ∑ a ∈ s, f a ≤ b := by
  rw [sum_congr rfl h1, ← mul_sum] at h2
  exact le_of_mul_le_mul_left (h2.trans h3) hu

theorem hardR {f : ℕ → ℝ} {u b : ℝ} {q : ℕ} (hq : q < 169) (hu : 0 < u) (h1 : ∀ o < 55, (val o q : ℝ) = u * f o) (h3 : (totH q : ℝ) ≤ u * b) :
    ∑ p ∈ Ed 11, f (tri p.1 p.2) ≤ b := by
  rw [sum_tri]
  exact scaled hu (fun a ha => h1 a (mem_range.1 ha)) (by exact_mod_cast hard_le hq) h3

theorem softR {f : ℕ → ℝ} {u b : ℝ} {q : ℕ} (hq : q < 169) (hu : 0 < u) (h1 : ∀ m < 2, (val (55 + m) q : ℝ) = u * f m) (h3 : (rb B11 q : ℝ) ≤ u * b) :
    ∑ m ∈ range 2, f m ≤ b :=
  scaled hu (fun a ha => h1 a (mem_range.1 ha)) (by exact_mod_cast soft_le hq) h3

/-! ## The parts of the rows -/

theorem pl_getD : ∀ i < 11, ∀ j < 11, i < j → tri i j < 55 ∧ pl.getD (tri i j) (0, 0) = (i, j) := by decide

section val

variable (o : ℕ)

theorem val0 : (val o 0 : ℝ) = R ^ 2 * D ^ 6 * SE 11 (gK 11 (kk o) cc PP) ^ 2 := by
  have h := di_eq (se_sub (gP o) (gN o) (fun i j => R * D ^ 3 * gK 11 (kk o) cc PP i j) fun i j hi hj hij => g_eq o hi hj hij.ne)
  show ((sq (di (se (gP o)) (se (gN o))) : ℕ) : ℝ) = _
  unfold sq
  rw [Nat.mul_eq]; push_cast
  rw [h, SE_mul, abs_mul_abs_self]; ring

theorem sq_di {p n : ℕ} {x : ℝ} (h : (p : ℝ) - n = x) : ((sq (di p n) : ℕ) : ℝ) = x ^ 2 := by
  unfold sq
  rw [Nat.mul_eq]; push_cast
  rw [di_eq h, abs_mul_abs_self]; ring

theorem val1 {T : ℕ → ℕ → ℝ} (hT : ∀ i j, i < 11 → j < 11 → i < j → (tP o i j : ℝ) - tN o i j = R ^ 2 * T i j) :
    (val o 1 : ℝ) = R ^ 4 * D ^ 8 * SE 11 (fun i j => (Op 11 (eL 11 (kk o) cc PP) (fun i j k => fL (kk o) PP i k j) (fun _ _ => 1) i j - T i j) ^ 2) := by
  show ((se fun i j => sq (di (linP o i j) (linN o i j)) : ℕ) : ℝ) = _
  rw [se_cast, ← SE_mul]
  refine SE_congr fun i j hi hj hij => ?_
  rw [sq_di (x := R ^ 2 * D ^ 4 * (Op 11 (eL 11 (kk o) cc PP) (fun i j k => fL (kk o) PP i k j) (fun _ _ => 1) i j - T i j))]
  · ring
  · have e : ((so i j fun k => Nat.add (fP o i k j) (fP o j k i) : ℕ) : ℝ) - (so i j fun k => Nat.add (fN o i k j) (fN o j k i) : ℕ)
        = R * D ^ 4 * ∑ k ∈ oth 11 i j, (fL (kk o) PP i k j * 1 + fL (kk o) PP j k i * 1) := by
      rw [mul_sum]
      refine so_sub i j _ _ _ fun k h1 h2 => ?_
      simp only [Nat.add_eq]; push_cast
      linear_combination f_eq o h1.symm j + f_eq o h2.symm i
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, d4⟩ := pw_eq hij.ne
    unfold linP linN Op
    simp only [Nat.add_eq, Nat.mul_eq] at e ⊢; push_cast
    rw [d4]
    linear_combination (R : ℝ) * l_eq o hi hj hij.ne + (R : ℝ) * e - (D : ℝ) ^ 4 * hT i j hi hj hij

theorem val2 : (val o 2 : ℝ) = 4 * R ^ 4 * D ^ 10 * ∑ m ∈ range 2, SE 11 (fun i j => Op 11 (eQ 11 (kk o) cc PP) (hQ (kk o) PP) (SS m) i j ^ 2) := by
  have h : ∀ m, ((se fun i j => sq (di (oP o m i j) (oN o m i j)) : ℕ) : ℝ) = 4 * R ^ 4 * D ^ 10 * SE 11 (fun i j => Op 11 (eQ 11 (kk o) cc PP) (hQ (kk o) PP) (SS m) i j ^ 2) := by
    intro m
    rw [se_cast, ← SE_mul]
    refine SE_congr fun i j hi hj hij => ?_
    rw [sq_di (o_eq o m hi hj hij.ne)]; ring
  show ((Nat.add (se fun i j => sq (di (oP o 0 i j) (oN o 0 i j))) (se fun i j => sq (di (oP o 1 i j) (oN o 1 i j))) : ℕ) : ℝ) = _
  rw [Nat.add_eq]; push_cast
  rw [h, h, sum_range_succ, sum_range_one]; ring

theorem val3 : (val o 3 : ℝ) = 4 * R ^ 6 * D ^ 10 * ∑ m ∈ range 2, ∑ l ∈ range 2, SE 11 (fun i j => SS m i j * Op 11 (eQ 11 (kk o) cc PP) (hQ (kk o) PP) (SS l) i j) ^ 2 := by
  have h : ∀ m l, ((sq (yy o m l) : ℕ) : ℝ) = 4 * R ^ 6 * D ^ 10 * SE 11 (fun i j => SS m i j * Op 11 (eQ 11 (kk o) cc PP) (hQ (kk o) PP) (SS l) i j) ^ 2 := by
    intro m l
    unfold sq
    rw [Nat.mul_eq]; push_cast
    rw [yy_eq, mul_mul_mul_comm, abs_mul_abs_self]; ring
  show ((Nat.add (Nat.add (sq (yy o 0 0)) (sq (yy o 0 1))) (Nat.add (sq (yy o 1 0)) (sq (yy o 1 1))) : ℕ) : ℝ) = _
  simp only [Nat.add_eq]; push_cast
  rw [h, h, h, h, sum_range_succ, sum_range_one, sum_range_succ, sum_range_one, sum_range_succ, sum_range_one]; ring

variable {i j : ℕ}

theorem val_w (hi : i < 11) (hj : j < 11) (hij : i < j) :
    (val o (tri i j + 4) : ℝ) = 4 * R ^ 2 * D ^ 10 * Op 11 (ab1 (eQ 11 (kk o) cc PP)) (ab2 (hQ (kk o) PP)) (Op 11 (ab1 (eQ 11 (kk o) cc PP)) (ab2 (hQ (kk o) PP)) (GG (fam o))) i j := by
  obtain ⟨h1, h2⟩ := pl_getD i hi j hj hij
  have e1 : Nat.blt (tri i j) 55 = true := by rw [Nat.blt_eq]; exact h1
  rw [← w2_eq o hi hj hij.ne]
  congr 1
  show (match Nat.blt (tri i j) 55, Nat.blt (tri i j) 110 with
    | true, _ => match pl.getD (tri i j) (0, 0) with | (i, j) => w2 o i j
    | false, true => match pl.getD (Nat.sub (tri i j) 55) (0, 0) with | (i, j) => fr o i j
    | false, false => match pl.getD (Nat.sub (tri i j) 110) (0, 0) with | (i, j) => Nat.add (sq (b3N o 0 i j)) (sq (b3N o 1 i j))) = _
  rw [e1, h2]

theorem val_c (hi : i < 11) (hj : j < 11) (hij : i < j) :
    (val o (tri i j + 55 + 4) : ℝ) = 10 ^ 4 * R ^ 2 * D ^ 12 * Fr 11 (e3 11 (kk o) cc PP) (f3 (kk o) PP) i j := by
  obtain ⟨h1, h2⟩ := pl_getD i hi j hj hij
  have e1 : Nat.blt (tri i j + 55) 55 = false := by rw [Bool.eq_false_iff]; intro e; rw [Nat.blt_eq] at e; omega
  have e2 : Nat.blt (tri i j + 55) 110 = true := by rw [Nat.blt_eq]; omega
  rw [← fr_eq o hi hj hij.ne]
  congr 1
  show (match Nat.blt (tri i j + 55) 55, Nat.blt (tri i j + 55) 110 with
    | true, _ => match pl.getD (tri i j + 55) (0, 0) with | (i, j) => w2 o i j
    | false, true => match pl.getD (Nat.sub (tri i j + 55) 55) (0, 0) with | (i, j) => fr o i j
    | false, false => match pl.getD (Nat.sub (tri i j + 55) 110) (0, 0) with | (i, j) => Nat.add (sq (b3N o 0 i j)) (sq (b3N o 1 i j))) = _
  rw [e1, e2]
  simp only [Nat.sub_eq, Nat.add_sub_cancel]
  rw [h2]

theorem val_y (hi : i < 11) (hj : j < 11) (hij : i < j) :
    (val o (tri i j + 110 + 4) : ℝ) = 10 ^ 4 * R ^ 4 * D ^ 12 * ∑ m ∈ range 2, b3 11 (kk o) cc PP (SS m) i j ^ 2 := by
  obtain ⟨h1, h2⟩ := pl_getD i hi j hj hij
  have e1 : Nat.blt (tri i j + 110) 55 = false := by rw [Bool.eq_false_iff]; intro e; rw [Nat.blt_eq] at e; omega
  have e2 : Nat.blt (tri i j + 110) 110 = false := by rw [Bool.eq_false_iff]; intro e; rw [Nat.blt_eq] at e; omega
  have : val o (tri i j + 110 + 4) = b3N o 0 i j * b3N o 0 i j + b3N o 1 i j * b3N o 1 i j := by
    show (match Nat.blt (tri i j + 110) 55, Nat.blt (tri i j + 110) 110 with
      | true, _ => match pl.getD (tri i j + 110) (0, 0) with | (i, j) => w2 o i j
      | false, true => match pl.getD (Nat.sub (tri i j + 110) 55) (0, 0) with | (i, j) => fr o i j
      | false, false => match pl.getD (Nat.sub (tri i j + 110) 110) (0, 0) with | (i, j) => Nat.add (sq (b3N o 0 i j)) (sq (b3N o 1 i j))) = _
    rw [e1, e2]
    simp only [Nat.sub_eq, Nat.add_sub_cancel]
    rw [h2]; rfl
  rw [this]; push_cast
  rw [b3_eq o 0 hi hj hij.ne, b3_eq o 1 hi hj hij.ne, sum_range_succ, sum_range_one]; ring

end val

/-! ## The final comparison -/

theorem finH : 10 ^ 22 * totH 0 ≤ 48 ^ 2 * (R ^ 2 * D ^ 6) ∧ 10 ^ 18 * totH 1 ≤ R ^ 4 * D ^ 8 ∧ 16 * totH 2 ≤ 33 ^ 2 * (4 * R ^ 4 * D ^ 10) ∧
    25 ^ 2 * totH 3 ≤ 53 ^ 2 * (4 * R ^ 6 * D ^ 10) := by decide +kernel
theorem finHp : ∀ i < 11, ∀ j < 11, i < j → totH (tri i j + 4) ≤ 22 ^ 2 * (4 * R ^ 2 * D ^ 10) * gG 0 i j ∧
    totH (tri i j + 55 + 4) ≤ 56 ^ 2 * (10 ^ 4 * R ^ 2 * D ^ 12) ∧ 100 * totH (tri i j + 110 + 4) ≤ 127 ^ 2 * (10 ^ 4 * R ^ 4 * D ^ 12) := by decide +kernel
theorem finS : 10 ^ 24 * rb B11 0 ≤ R ^ 2 * D ^ 6 ∧ 10 ^ 18 * rb B11 1 ≤ R ^ 4 * D ^ 8 ∧ rb B11 2 ≤ 178 ^ 2 * (4 * R ^ 4 * D ^ 10) ∧
    10 ^ 8 * rb B11 3 ≤ 4 * R ^ 6 * D ^ 10 := by decide +kernel
theorem finSp : ∀ i < 11, ∀ j < 11, i < j → rb B11 (tri i j + 4) ≤ 310 ^ 2 * (4 * R ^ 2 * D ^ 10) * gG 1 i j ∧
    rb B11 (tri i j + 55 + 4) ≤ 930 ^ 2 * (10 ^ 4 * R ^ 2 * D ^ 12) ∧ rb B11 (tri i j + 110 + 4) ≤ 545 ^ 2 * (10 ^ 4 * R ^ 4 * D ^ 12) := by decide +kernel

/-- The intended linear parts. -/
theorem t_hard {p : ℕ × ℕ} (hp : p ∈ Ed 11) (i j : ℕ) (hi : i < 11) (hj : j < 11) (hij : i < j) :
    (tP (tri p.1 p.2) i j : ℝ) - tN (tri p.1 p.2) i j = R ^ 2 * Th SS p i j := by
  obtain ⟨a, b⟩ := p
  rw [Ed, mem_filter, mem_product, mem_range, mem_range] at hp
  obtain ⟨⟨ha, hb⟩, hab⟩ := hp
  simp only at ha hb hab ⊢
  obtain ⟨h1, h2⟩ := pl_getD a ha b hb hab
  obtain ⟨h3, h4⟩ := pl_getD i hi j hj hij
  have e1 : Nat.blt (tri a b) 55 = true := by rw [Nat.blt_eq]; exact h1
  unfold tP tN Th
  rw [e1, h2, sum_range_succ, sum_range_one]
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [gS_eq, gS_eq, gS_eq, gS_eq]
  have sR : ((sq R : ℕ) : ℝ) = R ^ 2 := by unfold sq; rw [Nat.mul_eq]; push_cast; ring
  by_cases h : tri a b = tri i j
  · have e : (i, j) = (a, b) := by rw [← h4, ← h2, h]
    have e2 : Nat.beq (tri a b) (tri i j) = true := by rw [h]; exact Nat.beq_refl _
    rw [e2, if_pos e]
    simp only
    rw [sR]; ring
  · have e : (i, j) ≠ (a, b) := fun e => h (by rw [Prod.mk.injEq] at e; rw [e.1, e.2])
    have e2 : Nat.beq (tri a b) (tri i j) = false := by rw [Bool.eq_false_iff]; exact fun e => h (Nat.eq_of_beq_eq_true e)
    rw [e2, if_neg e]
    simp only
    rw [sR]; push_cast; ring

theorem t_soft {m : ℕ} (i j : ℕ) : (tP (55 + m) i j : ℝ) - tN (55 + m) i j = R ^ 2 * SS m i j := by
  have e1 : Nat.blt (55 + m) 55 = false := by rw [Bool.eq_false_iff]; intro e; rw [Nat.blt_eq] at e; omega
  unfold tP tN
  rw [e1]
  simp only [Nat.mul_eq, Nat.sub_eq, Nat.add_sub_cancel_left, sq]; push_cast
  rw [gS_eq]; ring

theorem fam_hard {o : ℕ} (h : o < 55) : fam o = 0 := by
  unfold fam; rw [show Nat.blt o 55 = true by rw [Nat.blt_eq]; exact h]
theorem fam_soft (m : ℕ) : fam (55 + m) = 1 := by
  unfold fam; rw [show Nat.blt (55 + m) 55 = false by rw [Bool.eq_false_iff]; intro e; rw [Nat.blt_eq] at e; omega]

/-- The rows for the pairs. -/
noncomputable def KK (p : ℕ × ℕ) : ℕ → ℕ → ℝ := kk (tri p.1 p.2)
/-- The rows for the two directions. -/
noncomputable def MM (m : ℕ) : ℕ → ℕ → ℝ := kk (55 + m)

theorem hard : Bnd 11 (Ed 11) KK cc PP 2 SS (Th SS) (48 / 10 ^ 11) (1 / 10 ^ 9) 22 (33 / 4) (53 / 25) 56 (127 / 10) := by
  have d := D_pos; have r := R_pos
  obtain ⟨n0, n1, n2, n3⟩ := finH
  have m0 := (Nat.cast_le (α := ℝ)).2 n0
  have m1 := (Nat.cast_le (α := ℝ)).2 n1
  have m2 := (Nat.cast_le (α := ℝ)).2 n2
  have m3 := (Nat.cast_le (α := ℝ)).2 n3
  push_cast at m0 m1 m2 m3
  have np : ∀ i j, i < 11 → j < 11 → i < j → (totH (tri i j + 4) : ℝ) ≤ 4 * R ^ 2 * D ^ 10 * (22 ^ 2 * GG 0 i j) ∧
      (totH (tri i j + 55 + 4) : ℝ) ≤ 10 ^ 4 * R ^ 2 * D ^ 12 * 56 ^ 2 ∧ (totH (tri i j + 110 + 4) : ℝ) ≤ 10 ^ 4 * R ^ 4 * D ^ 12 * (127 / 10) ^ 2 := by
    intro i j hi hj hij
    obtain ⟨a, b, c⟩ := finHp i hi j hj hij
    have a' := (Nat.cast_le (α := ℝ)).2 a
    have b' := (Nat.cast_le (α := ℝ)).2 b
    have c' := (Nat.cast_le (α := ℝ)).2 c
    push_cast at a' b' c'
    unfold GG
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨by norm_num, ?_, ?_, ⟨GG 0, GG_pos 0, GG_symm 0, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact hardR (q := 0) (f := fun o => SE 11 (gK 11 (kk o) cc PP) ^ 2) (by norm_num) (by positivity) (fun o _ => val0 o) (by linarith)
  · have : ∀ a ∈ Ed 11, ((val (tri a.1 a.2) 1 : ℕ) : ℝ) = R ^ 4 * D ^ 8 *
        SE 11 (fun i j => (Op 11 (eL 11 (KK a) cc PP) (fun i j k => fL (KK a) PP i k j) (fun _ _ => 1) i j - Th SS a i j) ^ 2) :=
      fun a ha => val1 _ (t_hard ha)
    refine scaled (by positivity) this (t := totH 1) ?_ (by linarith)
    rw [sum_tri fun o => (val o 1 : ℝ)]
    exact_mod_cast hard_le (by norm_num)
  · intro i j hi hj hij
    have t := (pl_getD i hi j hj hij).1
    refine hardR (q := tri i j + 4) (f := fun o => Op 11 (ab1 (eQ 11 (kk o) cc PP)) (ab2 (hQ (kk o) PP)) (Op 11 (ab1 (eQ 11 (kk o) cc PP)) (ab2 (hQ (kk o) PP)) (GG 0)) i j)
      (by omega) (by positivity) (fun o ho => ?_) (np i j hi hj hij).1
    rw [val_w o hi hj hij, fam_hard ho]
  · exact hardR (q := 2) (f := fun o => ∑ m ∈ range 2, SE 11 (fun i j => Op 11 (eQ 11 (kk o) cc PP) (hQ (kk o) PP) (SS m) i j ^ 2)) (by norm_num) (by positivity)
      (fun o _ => val2 o) (by linarith)
  · exact hardR (q := 3) (f := fun o => ∑ m ∈ range 2, ∑ l ∈ range 2, SE 11 (fun i j => SS m i j * Op 11 (eQ 11 (kk o) cc PP) (hQ (kk o) PP) (SS l) i j) ^ 2) (by norm_num)
      (by positivity) (fun o _ => val3 o) (by linarith)
  · intro i j hi hj hij
    have t := (pl_getD i hi j hj hij).1
    exact hardR (q := tri i j + 55 + 4) (f := fun o => Fr 11 (e3 11 (kk o) cc PP) (f3 (kk o) PP) i j) (by omega) (by positivity) (fun o _ => val_c o hi hj hij) (np i j hi hj hij).2.1
  · intro i j hi hj hij
    have t := (pl_getD i hi j hj hij).1
    exact hardR (q := tri i j + 110 + 4) (f := fun o => ∑ m ∈ range 2, b3 11 (kk o) cc PP (SS m) i j ^ 2) (by omega) (by positivity) (fun o _ => val_y o hi hj hij)
      (np i j hi hj hij).2.2

theorem soft : Bnd 11 (range 2) MM cc PP 2 SS SS (1 / 10 ^ 12) (1 / 10 ^ 9) 310 178 (1 / 10 ^ 4) 930 545 := by
  have d := D_pos; have r := R_pos
  obtain ⟨n0, n1, n2, n3⟩ := finS
  have m0 := (Nat.cast_le (α := ℝ)).2 n0
  have m1 := (Nat.cast_le (α := ℝ)).2 n1
  have m2 := (Nat.cast_le (α := ℝ)).2 n2
  have m3 := (Nat.cast_le (α := ℝ)).2 n3
  push_cast at m0 m1 m2 m3
  have np : ∀ i j, i < 11 → j < 11 → i < j → (rb B11 (tri i j + 4) : ℝ) ≤ 4 * R ^ 2 * D ^ 10 * (310 ^ 2 * GG 1 i j) ∧
      (rb B11 (tri i j + 55 + 4) : ℝ) ≤ 10 ^ 4 * R ^ 2 * D ^ 12 * 930 ^ 2 ∧ (rb B11 (tri i j + 110 + 4) : ℝ) ≤ 10 ^ 4 * R ^ 4 * D ^ 12 * 545 ^ 2 := by
    intro i j hi hj hij
    obtain ⟨a, b, c⟩ := finSp i hi j hj hij
    have a' := (Nat.cast_le (α := ℝ)).2 a
    have b' := (Nat.cast_le (α := ℝ)).2 b
    have c' := (Nat.cast_le (α := ℝ)).2 c
    push_cast at a' b' c'
    unfold GG
    exact ⟨by linarith, by linarith, by linarith⟩
  refine ⟨by norm_num, ?_, ?_, ⟨GG 1, GG_pos 1, GG_symm 1, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact softR (q := 0) (by norm_num) (by positivity) (fun m _ => val0 (55 + m)) (by linarith)
  · exact softR (q := 1) (by norm_num) (by positivity) (fun m _ => val1 (55 + m) fun i j _ _ _ => t_soft i j) (by linarith)
  · intro i j hi hj hij
    have t := (pl_getD i hi j hj hij).1
    refine softR (q := tri i j + 4) (by omega) (by positivity) (fun m _ => ?_) (np i j hi hj hij).1
    rw [val_w (55 + m) hi hj hij, fam_soft]; rfl
  · exact softR (q := 2) (by norm_num) (by positivity) (fun m _ => val2 (55 + m)) (by linarith)
  · exact softR (q := 3) (by norm_num) (by positivity) (fun m _ => val3 (55 + m)) (by linarith)
  · intro i j hi hj hij
    have t := (pl_getD i hi j hj hij).1
    exact softR (q := tri i j + 55 + 4) (by omega) (by positivity) (fun m _ => val_c (55 + m) hi hj hij) (np i j hi hj hij).2.1
  · intro i j hi hj hij
    have t := (pl_getD i hi j hj hij).1
    exact softR (q := tri i j + 110 + 4) (by omega) (by positivity) (fun m _ => val_y (55 + m) hi hj hij) (np i j hi hj hij).2.2

/-! ## The centre -/

theorem Q_inv : ∀ i < 11, ∀ j < 11, i ≠ j → gQ i j * (2 * D) = D * D + gQ i j * gC i j := by decide +kernel
theorem Q_le0 : (∀ k < 55, 3 * dig 128 QT k ≤ 5 * D) ∧ QT < 2 ^ (128 * 55) := by decide +kernel

theorem Q_le (i j : ℕ) : 3 * gQ i j ≤ 5 * D := by
  unfold gQ
  generalize tri i j = k
  rcases lt_or_ge k 55 with h | h
  · exact Q_le0.1 k h
  · have : dig 128 QT k = 0 := by
      unfold dig
      have : Nat.shiftRight QT (Nat.mul 128 k) = 0 := by
        show QT >>> (128 * k) = 0
        rw [Nat.shiftRight_eq_div_pow]
        exact Nat.div_eq_of_lt (Q_le0.2.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 128 h)))
      rw [this]
    rw [this]; exact Nat.zero_le _

theorem S_gram : se (fun i j => sq (di (gS 0 i j) R)) + di (se fun i j => gS 0 i j * gS 1 i j + R * R) (se fun i j => R * (gS 0 i j + gS 1 i j)) ≤ R * R ∧
    se (fun i j => sq (di (gS 1 i j) R)) + di (se fun i j => gS 0 i j * gS 1 i j + R * R) (se fun i j => R * (gS 0 i j + gS 1 i j)) ≤ R * R := by decide +kernel

theorem SS_contr (y : ℕ → ℝ) : SE 11 (fun i j => (∑ m ∈ range 2, y m * SS m i j) ^ 2) ≤ ∑ m ∈ range 2, y m ^ 2 := by
  have r := R_pos
  have hA : ∀ m, ((se fun i j => sq (di (gS m i j) R) : ℕ) : ℝ) = R ^ 2 * SE 11 fun i j => SS m i j ^ 2 := by
    intro m
    rw [se_cast, ← SE_mul]
    refine SE_congr fun i j _ _ _ => ?_
    rw [sq_di (x := R * SS m i j) (by rw [gS_eq]; ring)]; ring
  have hB : ((di (se fun i j => gS 0 i j * gS 1 i j + R * R) (se fun i j => R * (gS 0 i j + gS 1 i j)) : ℕ) : ℝ) = R ^ 2 * |SE 11 fun i j => SS 0 i j * SS 1 i j| := by
    rw [di_eq (se_sub _ _ (fun i j => R ^ 2 * (SS 0 i j * SS 1 i j)) fun i j _ _ _ => ?_), SE_mul, abs_mul, abs_of_pos (by positivity)]
    push_cast
    rw [gS_eq, gS_eq]; ring
  obtain ⟨h0, h1⟩ := S_gram
  have h0' := (Nat.cast_le (α := ℝ)).2 h0
  have h1' := (Nat.cast_le (α := ℝ)).2 h1
  push_cast at h0' h1'
  rw [hA, hB] at h0' h1'
  have e : SE 11 (fun i j => (∑ m ∈ range 2, y m * SS m i j) ^ 2) = y 0 ^ 2 * SE 11 (fun i j => SS 0 i j ^ 2) + 2 * (y 0 * y 1) * SE 11 (fun i j => SS 0 i j * SS 1 i j)
      + y 1 ^ 2 * SE 11 (fun i j => SS 1 i j ^ 2) := by
    rw [← SE_mul, ← SE_mul, ← SE_mul, ← SE_add, ← SE_add]
    refine SE_congr fun i j _ _ _ => ?_
    rw [sum_range_succ, sum_range_one]; ring
  rw [e, sum_range_succ, sum_range_one]
  generalize SE 11 (fun i j => SS 0 i j ^ 2) = A at *
  generalize SE 11 (fun i j => SS 1 i j ^ 2) = C at *
  generalize SE 11 (fun i j => SS 0 i j * SS 1 i j) = E at *
  have r2 : (0 : ℝ) < R ^ 2 := by positivity
  have a1 : A + |E| ≤ 1 := le_of_mul_le_mul_left (by linarith) r2
  have a2 : C + |E| ≤ 1 := le_of_mul_le_mul_left (by linarith) r2
  have k1 : 2 * (y 0 * y 1) * E ≤ (y 0 ^ 2 + y 1 ^ 2) * |E| := by
    have : 2 * (y 0 * y 1) * E ≤ |2 * (y 0 * y 1)| * |E| := (le_abs_self _).trans (abs_mul _ _).le
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (y 0 - y 1)]
  have k2 := mul_le_mul_of_nonneg_left a1 (sq_nonneg (y 0))
  have k3 := mul_le_mul_of_nonneg_left a2 (sq_nonneg (y 1))
  linarith

/-- All finite facts. -/
theorem crt : Crt cc PP SS KK MM where
  hc := cc_symm
  hP := PP_symm
  hS := SS_symm
  c1 := fun i _ => by unfold cc; rw [if_pos rfl]
  Pc := fun i hi j hj hij => by
    have h := congrArg (Nat.cast (R := ℝ)) (Q_inv i hi j hj hij)
    push_cast at h
    rw [gQ_eq hij, gC_eq hij] at h
    have d := D_pos
    have : (D : ℝ) ^ 2 * (PP i j * (1 - cc i j)) = D ^ 2 * 1 := by linear_combination h
    exact mul_left_cancel₀ (by positivity) this
  P0 := fun i j => by
    have d := D_pos
    unfold PP; split_ifs
    · exact le_rfl
    · positivity
  P2 := fun i j => by
    have d := D_pos
    unfold PP; split_ifs
    · norm_num
    · rw [div_le_iff₀ d]
      have := (Nat.cast_le (α := ℝ)).2 (Q_le i j)
      push_cast at this; linarith
  S1 := SS_le
  SS := SS_contr
  hard := hard
  soft := soft
  κ1 := fun o _ i k => kk_le _ i k
  μ1 := fun m _ i k => kk_le _ i k

end HE.L11
