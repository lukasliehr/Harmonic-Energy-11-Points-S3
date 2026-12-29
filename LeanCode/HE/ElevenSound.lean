module

public import HE.ElevenLocal
public import HE.ElevenKernel

/-!
# The local lemma for eleven points: the meaning of the kernel program

Every number of `HE.ElevenKernel` is the corresponding real number of `HE.ElevenBlock` times its unit.
-/

@[expose] public section

namespace HE.L11

open Finset

/-! ## The real matrices -/

/-- The centre. -/
noncomputable def cc (i j : ℕ) : ℝ := if i = j then 1 else (gC i j : ℝ) / D - 1
/-- `1 / (1 - c)` -/
noncomputable def PP (i j : ℕ) : ℝ := if i = j then 0 else (gQ i j : ℝ) / D
/-- The two directions. -/
noncomputable def SS (m i j : ℕ) : ℝ := (gS m i j : ℝ) / R - 1
/-- The rows of multipliers. -/
noncomputable def kk (o i j : ℕ) : ℝ := (kap o i j : ℝ) / R - 64
noncomputable def GG (f i j : ℕ) : ℝ := gG f i j

theorem D_pos : (0 : ℝ) < D := by unfold D; norm_num
theorem R_pos : (0 : ℝ) < R := by unfold R; exact_mod_cast Nat.pos_of_ne_zero (by decide)
theorem B_eq : ((B : ℕ) : ℝ) = 64 * R := by
  have : B = 64 * R := by decide
  rw [this]; push_cast; ring

theorem gC_eq {i j : ℕ} (h : i ≠ j) : (gC i j : ℝ) = D * (cc i j + 1) := by
  unfold cc; rw [if_neg h]; have := D_pos.ne'; field_simp; ring
theorem gQ_eq {i j : ℕ} (h : i ≠ j) : (gQ i j : ℝ) = D * PP i j := by
  unfold PP; rw [if_neg h]; have := D_pos.ne'; field_simp
theorem gS_eq (m i j : ℕ) : (gS m i j : ℝ) = R * (SS m i j + 1) := by
  unfold SS; have := R_pos.ne'; field_simp; ring
theorem kap_eq (o i j : ℕ) : (kap o i j : ℝ) = R * (kk o i j + 64) := by
  unfold kk; have := R_pos.ne'; field_simp; ring

theorem tri_comm (i j : ℕ) : tri i j = tri j i := by
  unfold tri
  rcases lt_trichotomy i j with h | h | h
  · have e1 : Nat.blt i j = true := by simpa using h
    have e2 : Nat.blt j i = false := by rw [Bool.eq_false_iff]; intro e; rw [Nat.blt_eq] at e; omega
    rw [e1, e2]
  · rw [h]
  · have e1 : Nat.blt j i = true := by simpa using h
    have e2 : Nat.blt i j = false := by rw [Bool.eq_false_iff]; intro e; rw [Nat.blt_eq] at e; omega
    rw [e1, e2]

theorem cc_symm : Sym cc := fun i j => by unfold cc gC; rw [tri_comm i j]; simp only [eq_comm]
theorem PP_symm : Sym PP := fun i j => by unfold PP gQ; rw [tri_comm i j]; simp only [eq_comm]
theorem SS_symm (m : ℕ) : Sym (SS m) := fun i j => by unfold SS gS; rw [tri_comm i j]
theorem GG_symm (f : ℕ) : Sym (GG f) := fun i j => by unfold GG gG; rw [tri_comm i j]
theorem GG_pos (f i j : ℕ) : 0 < GG f i j := by unfold GG gG; exact_mod_cast Nat.succ_pos _

theorem dig_lt (w N k : ℕ) : dig w N k < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)

theorem SS_le (m i j : ℕ) : |SS m i j| ≤ 1 := by
  have h : (gS m i j : ℝ) ≤ 2 * R := by
    have : gS m i j ≤ 2 * R := (dig_lt 57 _ _).le.trans (by decide)
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ gS m i j := Nat.cast_nonneg _
  rw [gS_eq] at h h0
  have := R_pos
  rw [abs_le]; constructor <;> nlinarith

theorem kk_le (o i j : ℕ) : |kk o i j| ≤ 64 := by
  have h : (kap o i j : ℝ) ≤ 128 * R := by
    have : kap o i j ≤ 128 * R := (dig_lt 63 _ _).le.trans (by decide)
    exact_mod_cast this
  have h0 : (0 : ℝ) ≤ kap o i j := Nat.cast_nonneg _
  rw [kap_eq] at h h0
  have := R_pos
  rw [abs_le]; constructor <;> nlinarith

/-! ## Sums -/

theorem soN_eq (i j : ℕ) (f : ℕ → ℕ) : ∀ n, soN i j f n = ∑ k ∈ (range n).filter (fun k => k ≠ i ∧ k ≠ j), f k
  | 0 => by simp [soN]
  | n + 1 => by
    rw [soN, range_add_one, filter_insert]
    by_cases h : n = i ∨ n = j
    · have e : (Nat.beq n i || Nat.beq n j) = true := by simpa using h
      rw [e, if_neg (by tauto), soN_eq i j f n]
    · have e : (Nat.beq n i || Nat.beq n j) = false := by
        have h1 : n ≠ i := fun e => h (Or.inl e)
        have h2 : n ≠ j := fun e => h (Or.inr e)
        rw [Bool.or_eq_false_iff]; constructor <;> rw [Bool.eq_false_iff] <;> intro e
        · exact h1 (Nat.eq_of_beq_eq_true e)
        · exact h2 (Nat.eq_of_beq_eq_true e)
      rw [e, if_pos (by tauto), sum_insert (by simp), Nat.add_eq, soN_eq i j f n, add_comm]

theorem so_cast (i j : ℕ) (f : ℕ → ℕ) : ((so i j f : ℕ) : ℝ) = ∑ k ∈ oth 11 i j, (f k : ℝ) := by
  unfold so oth; rw [soN_eq]; push_cast; rfl

theorem so_sub (i j : ℕ) (f g : ℕ → ℕ) (h : ℕ → ℝ) (H : ∀ k, k ≠ i → k ≠ j → (f k : ℝ) - g k = h k) :
    ((so i j f : ℕ) : ℝ) - so i j g = ∑ k ∈ oth 11 i j, h k := by
  rw [so_cast, so_cast, ← sum_sub_distrib]
  exact sum_congr rfl fun k hk => H k (mem_filter.1 hk).2.1 (mem_filter.1 hk).2.2

theorem card_oth : ∀ i < 11, ∀ j < 11, i ≠ j → (oth 11 i j).card = 9 := by decide

theorem pl_nodup : pl.Nodup := by decide
theorem Ed_eq : Ed 11 = pl.toFinset := by decide
theorem pl_tri : pl.map (fun e => tri e.1 e.2) = List.range 55 := by decide

theorem sumP_eq (g : ℕ → ℕ → ℕ) : ∀ l : List (ℕ × ℕ), sumP g l = (l.map fun e => g e.1 e.2).sum
  | [] => rfl
  | (i, j) :: l => by rw [sumP, Nat.add_eq, sumP_eq g l]; rfl

theorem se_cast (g : ℕ → ℕ → ℕ) : ((se g : ℕ) : ℝ) = SE 11 fun i j => (g i j : ℝ) := by
  unfold se SE
  rw [sumP_eq, Ed_eq, List.sum_toFinset _ pl_nodup]
  push_cast
  rw [List.map_map]; rfl

theorem se_sub (f g : ℕ → ℕ → ℕ) (h : ℕ → ℕ → ℝ) (H : ∀ i j, i < 11 → j < 11 → i < j → (f i j : ℝ) - g i j = h i j) :
    ((se f : ℕ) : ℝ) - se g = SE 11 h := by
  rw [se_cast, se_cast]
  have : ∀ a b : ℝ, a - b = a + -1 * b := fun a b => by ring
  rw [this, ← SE_mul, ← SE_add]
  exact SE_congr fun i j hi hj hij => by rw [← H i j hi hj hij]; ring

theorem di_cast (p n : ℕ) : ((di p n : ℕ) : ℝ) = |(p : ℝ) - n| := by
  unfold di
  rw [Nat.add_eq, Nat.sub_eq, Nat.sub_eq]
  rcases le_total p n with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by simpa using h)]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by simpa using h)]

theorem di_eq {p n : ℕ} {x : ℝ} (h : (p : ℝ) - n = x) : ((di p n : ℕ) : ℝ) = |x| := by rw [di_cast, h]

/-! ## The numbers of a row -/

section rows

variable (o : ℕ) {i j : ℕ}

theorem s_eq (i j : ℕ) : (sP o i j : ℝ) - (sN : ℕ) = R * sK (kk o) i j := by
  unfold sP sN sK
  rw [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [B_eq, kap_eq, kap_eq]; ring

theorem u_eq (i j : ℕ) : (uP o i j : ℝ) - uN o i j = R * D * UK 11 (kk o) cc i j := by
  unfold uP uN UK
  rw [so_sub i j _ _ (fun k => R * D * ((kk o i k - kk o j k) * (cc j k - cc i k))), mul_sum]
  intro k h1 h2
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [kap_eq, kap_eq, gC_eq h1.symm, gC_eq h2.symm]; ring

theorem v_eq (hi : i < 11) (hj : j < 11) (hij : i ≠ j) : (vP o i j : ℝ) - vN o i j = R * D * VK 11 (kk o) cc i j := by
  have e : (uN o i j : ℝ) - vN o i j = ∑ k ∈ oth 11 i j, (R * D * (kk o i k * cc i k + kk o j k * cc j k) - 2 * (B * D)) := by
    unfold uN vN
    refine so_sub i j _ _ _ fun k h1 h2 => ?_
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast
    rw [B_eq, kap_eq, kap_eq, gC_eq h1.symm, gC_eq h2.symm]; ring
  rw [sum_sub_distrib, sum_const, card_oth i hi j hj hij, ← mul_sum] at e
  unfold vP BD VK
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [nsmul_eq_mul] at e; push_cast at e
  linear_combination e

theorem us_eq (m i j : ℕ) : (usP o m i j : ℝ) - usN o m i j = R * R * UK 11 (kk o) (SS m) i j := by
  unfold usP usN UK
  rw [so_sub i j _ _ (fun k => R * R * ((kk o i k - kk o j k) * (SS m j k - SS m i k))), mul_sum]
  intro k h1 h2
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [kap_eq, kap_eq, gS_eq, gS_eq]; ring

theorem vs_eq (m : ℕ) (hi : i < 11) (hj : j < 11) (hij : i ≠ j) : (vsP o m i j : ℝ) - vsN o m i j = R * R * VK 11 (kk o) (SS m) i j := by
  have e : (usN o m i j : ℝ) - vsN o m i j = ∑ k ∈ oth 11 i j, (R * R * (kk o i k * SS m i k + kk o j k * SS m j k) - 2 * (B * R)) := by
    unfold usN vsN
    refine so_sub i j _ _ _ fun k h1 h2 => ?_
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast
    rw [B_eq, kap_eq, kap_eq, gS_eq, gS_eq]; ring
  rw [sum_sub_distrib, sum_const, card_oth i hi j hj hij, ← mul_sum] at e
  unfold vsP BR VK
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [nsmul_eq_mul] at e; push_cast at e
  linear_combination e

/-- The powers. -/
theorem pw_eq (hij : i ≠ j) : (a1 i j : ℝ) = 2 * D ^ 3 * PP i j ∧ (a2 i j : ℝ) = D ^ 4 * PP i j ^ 2 ∧ (a3 i j : ℝ) = 2 * D ^ 5 * PP i j ^ 3 ∧
    (a4 i j : ℝ) = D ^ 4 * PP i j ∧ (a5 i j : ℝ) = D ^ 5 * PP i j ^ 2 ∧ (a6 i j : ℝ) = 322 * (D ^ 6 * PP i j ^ 4) ∧ (a7 i j : ℝ) = 104 * (D ^ 6 * PP i j ^ 3) ∧
    (q2 i j : ℝ) = D ^ 2 * PP i j ^ 2 ∧ (q3 i j : ℝ) = D ^ 3 * PP i j ^ 3 ∧ (q4 i j : ℝ) = D ^ 4 * PP i j ^ 4 ∧ (q5 i j : ℝ) = D ^ 5 * PP i j ^ 5 ∧
    (D3 : ℝ) = D ^ 3 ∧ (D4 : ℝ) = D ^ 4 := by
  unfold a1 a2 a3 a4 a5 a6 a7 q5 q4 q3 q2 D4 D3 D2 sq
  simp only [Nat.mul_eq]; push_cast
  rw [gQ_eq hij]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

theorem g_eq (hi : i < 11) (hj : j < 11) (hij : i ≠ j) : (gP o i j : ℝ) - gN o i j = R * D ^ 3 * gK 11 (kk o) cc PP i j := by
  obtain ⟨p1, -, -, -, -, -, -, p2, -, -, -, p3, -⟩ := pw_eq hij
  unfold gP gN gK
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [p1, p2, p3, gQ_eq hij]
  linear_combination (2 * D ^ 3 * PP i j - (D : ℝ) ^ 3) * s_eq o i j + (D : ℝ) ^ 2 * PP i j ^ 2 * u_eq o i j + (D : ℝ) * (D * PP i j) * v_eq o hi hj hij

theorem l_eq (hi : i < 11) (hj : j < 11) (hij : i ≠ j) : (lP o i j : ℝ) - lN o i j = R * D ^ 4 * eL 11 (kk o) cc PP i j := by
  obtain ⟨-, p1, -, -, -, -, -, p2, p3, -, -, -, -⟩ := pw_eq hij
  unfold lP lN eL
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [p1, p2, p3]
  linear_combination (2 * D ^ 4 * PP i j ^ 2 : ℝ) * s_eq o i j + (2 * D ^ 3 * PP i j ^ 3 : ℝ) * u_eq o i j + (D : ℝ) * (D ^ 2 * PP i j ^ 2) * v_eq o hi hj hij

theorem f_eq (hij : i ≠ j) (k : ℕ) : (fP o i j k : ℝ) - fN o i j k = R * D ^ 4 * fL (kk o) PP i j k := by
  obtain ⟨-, p1, -, p2, -, -, -, -, -, -, -, -, -⟩ := pw_eq hij
  unfold fP fN fL
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [p1, p2, B_eq, kap_eq, kap_eq]; ring

theorem e_eq (hi : i < 11) (hj : j < 11) (hij : i ≠ j) : (eP o i j : ℝ) - eN o i j = 2 * R * D ^ 5 * eQ 11 (kk o) cc PP i j := by
  obtain ⟨-, -, p1, -, -, -, -, -, p2, p3, -, -, -⟩ := pw_eq hij
  unfold eP eN eQ
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [p1, p2, p3]
  linear_combination (4 * D ^ 5 * PP i j ^ 3 : ℝ) * s_eq o i j + (6 * D ^ 4 * PP i j ^ 4 : ℝ) * u_eq o i j + (2 * D * (D ^ 3 * PP i j ^ 3) : ℝ) * v_eq o hi hj hij

theorem c_eq (hij : i ≠ j) (k : ℕ) : (cP o i j k : ℝ) - cN o i j k = R * D ^ 5 * fQ (kk o) PP i j k := by
  obtain ⟨-, -, p1, -, p2, -, -, -, -, -, -, -, -⟩ := pw_eq hij
  unfold cP cN fQ
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [p1, p2, B_eq, kap_eq, kap_eq]; ring

theorem h_eq {k : ℕ} (hij : i ≠ j) (hik : i ≠ k) : (hP o i j k : ℝ) - hN o i j k = 2 * R * D ^ 5 * hQ (kk o) PP i j k := by
  unfold hP hN hQ
  simp only [Nat.add_eq]; push_cast
  linear_combination c_eq o hij k + c_eq o hik j

theorem e3_eq (hi : i < 11) (hj : j < 11) (hij : i ≠ j) : (e3N o i j : ℝ) = 100 * R * D ^ 6 * e3 11 (kk o) cc PP i j := by
  obtain ⟨-, -, -, -, -, -, -, -, -, p1, p2, -, -⟩ := pw_eq hij
  have d := D_pos; have r := R_pos
  have x1 : ((di (Nat.add (Nat.mul (Nat.mul 2 D) (sP o i j)) (vP o i j)) (Nat.add (Nat.mul (Nat.mul 2 D) sN) (vN o i j)) : ℕ) : ℝ)
      = R * D * |2 * sK (kk o) i j + VK 11 (kk o) cc i j| := by
    rw [di_eq (x := R * D * (2 * sK (kk o) i j + VK 11 (kk o) cc i j)), abs_mul, abs_of_pos (mul_pos r d)]
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast
    linear_combination 2 * (D : ℝ) * s_eq o i j + v_eq o hi hj hij
  have x2 : ((di (uP o i j) (uN o i j) : ℕ) : ℝ) = R * D * |UK 11 (kk o) cc i j| := by
    rw [di_eq (u_eq o i j), abs_mul, abs_of_pos (mul_pos r d)]
  unfold e3N e3
  simp only [Nat.add_eq, Nat.mul_eq] at x1 ⊢; push_cast
  rw [x1, x2, p1, p2]; ring

theorem f3_eq (hij : i ≠ j) (k : ℕ) : (f3N o i j k : ℝ) = 100 * R * D ^ 6 * f3 (kk o) PP i j k := by
  obtain ⟨-, -, -, -, -, p1, p2, -, -, -, -, -, -⟩ := pw_eq hij
  have r := R_pos
  have x1 : ((di (kap o j k) (kap o i k) : ℕ) : ℝ) = R * |kk o j k - kk o i k| := by
    rw [di_eq (x := R * (kk o j k - kk o i k)) (by rw [kap_eq, kap_eq]; ring), abs_mul, abs_of_pos r]
  have x2 : ((di (kap o i k) B : ℕ) : ℝ) = R * |kk o i k| := by
    rw [di_eq (x := R * kk o i k) (by rw [kap_eq, B_eq]; ring), abs_mul, abs_of_pos r]
  unfold f3N f3
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [x1, x2, p1, p2]; ring

theorem b3_eq (m : ℕ) (hi : i < 11) (hj : j < 11) (hij : i ≠ j) : (b3N o m i j : ℝ) = 100 * R ^ 2 * D ^ 6 * b3 11 (kk o) cc PP (SS m) i j := by
  obtain ⟨-, -, -, -, -, p1, p2, -, -, -, -, -, -⟩ := pw_eq hij
  have r := R_pos
  have x1 : ((di (usP o m i j) (usN o m i j) : ℕ) : ℝ) = R * R * |UK 11 (kk o) (SS m) i j| := by
    rw [di_eq (us_eq o m i j), abs_mul, abs_of_pos (mul_pos r r)]
  have x2 : ((di (vsP o m i j) (vsN o m i j) : ℕ) : ℝ) = R * R * |VK 11 (kk o) (SS m) i j| := by
    rw [di_eq (vs_eq o m hi hj hij), abs_mul, abs_of_pos (mul_pos r r)]
  have x3 : ((di (gS m i j) R : ℕ) : ℝ) = R * |SS m i j| := by
    rw [di_eq (x := R * SS m i j) (by rw [gS_eq]; ring), abs_mul, abs_of_pos r]
  unfold b3N b3
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [x1, x2, x3, p1, p2, e3_eq o hi hj hij]; ring

theorem o_eq (m : ℕ) (hi : i < 11) (hj : j < 11) (hij : i ≠ j) :
    (oP o m i j : ℝ) - oN o m i j = 2 * R ^ 2 * D ^ 5 * Op 11 (eQ 11 (kk o) cc PP) (hQ (kk o) PP) (SS m) i j := by
  unfold oP oN Op
  rw [mul_add, mul_sum, ← so_sub i j (fun k => Nat.add (Nat.add (Nat.mul (hP o i j k) (gS m i k)) (Nat.mul (hP o j i k) (gS m j k))) (Nat.mul R (Nat.add (hN o i j k) (hN o j i k))))
    (fun k => Nat.add (Nat.add (Nat.mul (hN o i j k) (gS m i k)) (Nat.mul (hN o j i k) (gS m j k))) (Nat.mul R (Nat.add (hP o i j k) (hP o j i k))))]
  · simp only [Nat.add_eq, Nat.mul_eq]; push_cast
    rw [gS_eq]
    linear_combination (R : ℝ) * SS m i j * e_eq o hi hj hij
  · intro k h1 h2
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast
    rw [gS_eq, gS_eq]
    linear_combination (R : ℝ) * SS m i k * h_eq o hij h1.symm + (R : ℝ) * SS m j k * h_eq o hij.symm h2.symm

theorem yy_eq (m l : ℕ) : (yy o m l : ℝ) = 2 * R ^ 3 * D ^ 5 * |SE 11 fun i j => SS m i j * Op 11 (eQ 11 (kk o) cc PP) (hQ (kk o) PP) (SS l) i j| := by
  have d := D_pos; have r := R_pos
  unfold yy
  rw [di_eq (se_sub _ _ (fun i j => 2 * R ^ 3 * D ^ 5 * (SS m i j * Op 11 (eQ 11 (kk o) cc PP) (hQ (kk o) PP) (SS l) i j)) fun i j hi hj hij => ?_), SE_mul, abs_mul,
    abs_of_pos (by positivity)]
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [gS_eq]
  linear_combination (R : ℝ) * SS m i j * o_eq o l hi hj hij.ne

theorem hA_eq {k : ℕ} (hij : i ≠ j) (hik : i ≠ k) : (hA o i j k : ℝ) = 2 * R * D ^ 5 * ab2 (hQ (kk o) PP) i j k := by
  have d := D_pos; have r := R_pos
  unfold hA ab2
  rw [di_eq (h_eq o hij hik), abs_mul, abs_of_pos (by positivity)]

theorem eA_eq (hi : i < 11) (hj : j < 11) (hij : i ≠ j) : (eA o i j : ℝ) = 2 * R * D ^ 5 * ab1 (eQ 11 (kk o) cc PP) i j := by
  have d := D_pos; have r := R_pos
  unfold eA ab1
  rw [di_eq (e_eq o hi hj hij), abs_mul, abs_of_pos (by positivity)]

theorem w1_eq (hi : i < 11) (hj : j < 11) (hij : i ≠ j) :
    (w1 o i j : ℝ) = 2 * R * D ^ 5 * Op 11 (ab1 (eQ 11 (kk o) cc PP)) (ab2 (hQ (kk o) PP)) (GG (fam o)) i j := by
  unfold w1 Op
  rw [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [so_cast, eA_eq o hi hj hij, mul_add, mul_sum]
  congr 1
  · unfold GG; ring
  · refine sum_congr rfl fun k hk => ?_
    rw [oth, mem_filter] at hk
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast
    rw [hA_eq o hij hk.2.1.symm, hA_eq o hij.symm hk.2.2.symm]; unfold GG; ring

theorem w2_eq (hi : i < 11) (hj : j < 11) (hij : i ≠ j) :
    (w2 o i j : ℝ) = 4 * R ^ 2 * D ^ 10 * Op 11 (ab1 (eQ 11 (kk o) cc PP)) (ab2 (hQ (kk o) PP)) (Op 11 (ab1 (eQ 11 (kk o) cc PP)) (ab2 (hQ (kk o) PP)) (GG (fam o))) i j := by
  unfold w2
  rw [Op, Nat.add_eq, Nat.mul_eq]; push_cast
  rw [so_cast, eA_eq o hi hj hij, w1_eq o hi hj hij, mul_add, mul_sum]
  congr 1
  · ring
  · refine sum_congr rfl fun k hk => ?_
    rw [oth, mem_filter, mem_range] at hk
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast
    rw [hA_eq o hij hk.2.1.symm, hA_eq o hij.symm hk.2.2.symm, w1_eq o hi hk.1 hk.2.1.symm, w1_eq o hj hk.1 hk.2.2.symm]; ring

theorem fr_eq (hi : i < 11) (hj : j < 11) (hij : i ≠ j) :
    (fr o i j : ℝ) = 10 ^ 4 * R ^ 2 * D ^ 12 * Fr 11 (e3 11 (kk o) cc PP) (f3 (kk o) PP) i j := by
  unfold fr Fr sq
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [so_cast, e3_eq o hi hj hij, mul_add, mul_sum]
  congr 1
  · ring
  · refine sum_congr rfl fun k hk => ?_
    push_cast
    rw [f3_eq o hij, f3_eq o hij.symm]; ring

end rows

end HE.L11
