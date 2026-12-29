import N11.FormCov
import N11.Cert.Central
import HE.ElevenSound

/-! The minimizers in the central box are close to its centre: the sum of the squared differences of the inner products is at most `4.84e-5`. -/
namespace HE.N11.Cert
open HE HE.N11.Cover HE.N11.Box Finset

/-- the bound of the central certificate is at least `28.208955 * 2^142` -/
theorem central_tgt : ∃ tgt, check1 central_0_f central_0 tgt = true ∧ Nat.ble (Nat.mul 28208955 (Nat.shiftLeft 1 142)) (Nat.mul tgt 1000000) = true :=
  ⟨_, central_0_ok, Eq.refl true⟩
theorem central_pn : central_0_f.pn = Nat.shiftLeft 1 91 := Eq.refl _

theorem central_near (hU : UB) {x : Conf} (hx : IsMinimizer x) (hb : InF (bLo central_0.bx) (bHi central_0.bx) x) :
    ∑ i : Fin 11, ∑ j : Fin 11 with i < j, (dt (x i) (x j) - (((cc central_0 i j : ℕ) : ℝ) / 2 ^ 23 - 1)) ^ 2 ≤ 484 / 10 ^ 7 := by
  obtain ⟨tgt, h1, h2⟩ := central_tgt
  have h := central hU h1 hx hb
  have h3 : 28208955 * Nat.shiftLeft 1 142 ≤ tgt * 1000000 := Nat.le_of_ble_eq_true h2
  rw [show Nat.shiftLeft 1 142 = 2 ^ 142 from Nat.one_shiftLeft _] at h3
  have h4 : ((28208955 * 2 ^ 142 : ℕ) : ℝ) ≤ ((tgt * 1000000 : ℕ) : ℝ) := Nat.cast_le.mpr h3
  push_cast at h4
  have h5 : ((central_0_f.pn : ℕ) : ℝ) = 2 ^ 91 := by
    rw [central_pn, show Nat.shiftLeft 1 91 = 2 ^ 91 from Nat.one_shiftLeft _]; norm_num
  have h6 : ∑ i : Fin 11, ∑ j : Fin 11 with i < j, (2 ^ 23 * (1 + dt (x i) (x j)) - ((cc central_0 i j : ℕ) : ℝ)) ^ 2
      = 2 ^ 46 * ∑ i : Fin 11, ∑ j : Fin 11 with i < j, (dt (x i) (x j) - (((cc central_0 i j : ℕ) : ℝ) / 2 ^ 23 - 1)) ^ 2 := by
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [h5, h6] at h
  norm_num at h h4
  linarith

/-- The centre of the box is the centre of the local lemma up to `10^-6`, with the same labelling. -/
theorem central_cc : ∀ i < 11, ∀ j < 11, i < j →
    10 ^ 6 * 2 ^ 23 * HE.L11.gC i j ≤ (10 ^ 6 * cc central_0 i j + 2 ^ 23) * HE.L11.D ∧ 10 ^ 6 * cc central_0 i j * HE.L11.D ≤ 10 ^ 6 * 2 ^ 23 * HE.L11.gC i j + 2 ^ 23 * HE.L11.D := by
  decide +kernel

/-- **A minimizer in the central box is in the ball of the local lemma**, with the labelling of the box. -/
theorem central_ball (hU : UB) {x : Conf} (hx : IsMinimizer x) (hb : InF (bLo central_0.bx) (bHi central_0.bx) x) :
    ∑ i : Fin 11, ∑ j : Fin 11 with i < j, (dt (x i) (x j) - HE.L11.cc i j) ^ 2 ≤ (1 / 50) ^ 2 := by
  have h := central_near hU hx hb
  have h1 : ∀ i j : Fin 11, i < j → (dt (x i) (x j) - HE.L11.cc i j) ^ 2 ≤ 2 * (dt (x i) (x j) - (((cc central_0 i j : ℕ) : ℝ) / 2 ^ 23 - 1)) ^ 2 + 2 / 10 ^ 12 := by
    intro i j hij
    obtain ⟨a, b⟩ := central_cc i i.2 j j.2 hij
    have a := (Nat.cast_le (α := ℝ)).2 a
    have b := (Nat.cast_le (α := ℝ)).2 b
    push_cast at a b
    rw [HE.L11.gC_eq (Fin.val_ne_of_ne hij.ne)] at a b
    have hD := HE.L11.D_pos
    have a1 : 10 ^ 6 * 2 ^ 23 * (HE.L11.cc i j + 1) ≤ 10 ^ 6 * ((cc central_0 i j : ℕ) : ℝ) + 2 ^ 23 := le_of_mul_le_mul_left (by linarith) hD
    have b1 : 10 ^ 6 * ((cc central_0 i j : ℕ) : ℝ) ≤ 10 ^ 6 * 2 ^ 23 * (HE.L11.cc i j + 1) + 2 ^ 23 := le_of_mul_le_mul_left (by linarith) hD
    generalize ((cc central_0 i j : ℕ) : ℝ) = c at *
    generalize HE.L11.cc i j = d at *
    generalize dt (x i) (x j) = t at *
    have e : |c / 2 ^ 23 - 1 - d| ≤ 1 / 10 ^ 6 := by
      rw [abs_le]; constructor <;> norm_num at a1 b1 ⊢ <;> linarith
    have e2 := sq_le_sq' (abs_le.1 e).1 (abs_le.1 e).2
    nlinarith [sq_nonneg (t - (c / 2 ^ 23 - 1) - (c / 2 ^ 23 - 1 - d))]
  calc _ ≤ ∑ i : Fin 11, ∑ j : Fin 11 with i < j, (2 * (dt (x i) (x j) - (((cc central_0 i j : ℕ) : ℝ) / 2 ^ 23 - 1)) ^ 2 + 2 / 10 ^ 12) :=
        sum_le_sum fun i _ => sum_le_sum fun j hj => h1 i j (mem_filter.1 hj).2
    _ = 2 * (∑ i : Fin 11, ∑ j : Fin 11 with i < j, (dt (x i) (x j) - (((cc central_0 i j : ℕ) : ℝ) / 2 ^ 23 - 1)) ^ 2) + ∑ i : Fin 11, ∑ j : Fin 11 with i < j, (2 / 10 ^ 12 : ℝ) := by
        simp only [mul_sum, sum_add_distrib]
    _ ≤ 2 * (484 / 10 ^ 7) + ∑ i : Fin 11, ∑ j : Fin 11, (2 / 10 ^ 12 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) (sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
    _ ≤ _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

#print axioms central_ball
end HE.N11.Cert
