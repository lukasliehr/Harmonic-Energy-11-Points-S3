import N11.Rooted

/-!
# Typed three-point bounds: the sum over all triples

`typed_sum`: let `S i j k` be numbers for which the sums over `j, k ≠ i` are nonnegative, `sh i j k` numbers with sum 0 over `k`, and `m i j` any numbers. If the function
`Gf` of the bound is at least `Λ i j k` for all triples of different points of a minimizer, then `∑ Λ ≤ 108 a / D * energy`.
-/

namespace HE.N11.Ty

open HE HE.N11 Finset

/-- the sum over all ordered triples of different points -/
def Tr3 (F : Fin 11 → Fin 11 → Fin 11 → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, if i ≠ j ∧ i ≠ k ∧ j ≠ k then F i j k else 0

theorem Tr3_add (F F' : Fin 11 → Fin 11 → Fin 11 → ℝ) : Tr3 (fun i j k => F i j k + F' i j k) = Tr3 F + Tr3 F' := by
  unfold Tr3
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
theorem Tr3_mul (c : ℝ) (F : Fin 11 → Fin 11 → Fin 11 → ℝ) : Tr3 (fun i j k => c * F i j k) = c * Tr3 F := by
  unfold Tr3
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split_ifs <;> simp
theorem Tr3_congr {F F' : Fin 11 → Fin 11 → Fin 11 → ℝ} (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → F i j k = F' i j k) : Tr3 F = Tr3 F' :=
  sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by
    split_ifs with g
    · exact h i j k g.1 g.2.1 g.2.2
    · rfl
theorem Tr3_mono {F F' : Fin 11 → Fin 11 → Fin 11 → ℝ} (h : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → F i j k ≤ F' i j k) : Tr3 F ≤ Tr3 F' :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => by
    split_ifs with g
    · exact h i j k g.1 g.2.1 g.2.2
    · exact le_rfl
/-- exchange of the last two points -/
theorem Tr3_23 (F : Fin 11 → Fin 11 → Fin 11 → ℝ) : Tr3 (fun i j k => F i k j) = Tr3 F := by
  unfold Tr3
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => if_congr ?_ rfl rfl
  tauto
/-- exchange of the first two points -/
theorem Tr3_12 (F : Fin 11 → Fin 11 → Fin 11 → ℝ) : Tr3 (fun i j k => F j i k) = Tr3 F := by
  unfold Tr3
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => sum_congr rfl fun k _ => if_congr ?_ rfl rfl
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a.symm, c, b⟩

theorem card9 : ∀ i j : Fin 11, i ≠ j → (univ.filter fun k => i ≠ k ∧ j ≠ k).card = 9 := by decide +kernel

/-- a function of the first two points -/
theorem Tr3_pair (P : Fin 11 → Fin 11 → ℝ) : Tr3 (fun i j _ => P i j) = 9 * ∑ i, ∑ j with j ≠ i, P i j := by
  unfold Tr3
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · rw [if_pos (Ne.symm h)]
    have : ∀ k, (if i ≠ j ∧ i ≠ k ∧ j ≠ k then P i j else 0) = if i ≠ k ∧ j ≠ k then P i j else 0 := fun k => if_congr (and_iff_right h) rfl rfl
    simp only [this]
    rw [← sum_filter, sum_const, card9 i j h, nsmul_eq_mul]; norm_num
/-- the sum over the third point first -/
theorem Tr3_third (F : Fin 11 → Fin 11 → Fin 11 → ℝ) : Tr3 F = ∑ i, ∑ j with j ≠ i, ∑ k with k ≠ i ∧ k ≠ j, F i j k := by
  unfold Tr3
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · rw [if_pos (Ne.symm h), sum_filter]
    refine sum_congr rfl fun k _ => if_congr ?_ rfl rfl
    exact ⟨fun g => ⟨g.2.1.symm, g.2.2.symm⟩, fun g => ⟨h, g.1.symm, g.2.symm⟩⟩

theorem swap2 (P : Fin 11 → Fin 11 → ℝ) : ∑ i, ∑ j with j ≠ i, P j i = ∑ i, ∑ j with j ≠ i, P i j := by
  simp only [sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => if_congr ⟨Ne.symm, Ne.symm⟩ rfl rfl

section

variable (D a b c1 : ℝ) (T s m : Fin 11 → Fin 11 → ℝ) (S sh : Fin 11 → Fin 11 → Fin 11 → ℝ)

/-- the balance term -/
noncomputable def Bf (i j k : Fin 11) : ℝ := (D * T j k - T i j * T i k) * m i j * s i j ^ 2 / s i k ^ 2
/-- the terms of a pair with a third point -/
noncomputable def Pf (i j k : Fin 11) : ℝ := c1 * (D ^ 2 - T i j ^ 2) * (m i j + m j i) - b * (S i j j + S j i i) + sh i j k
/-- the function of a triple -/
noncomputable def Gf (i j k : Fin 11) : ℝ :=
  Pf D b c1 T m S sh i j k + Pf D b c1 T m S sh i k j + Pf D b c1 T m S sh j k i - 18 * b * (S i j k + S j i k + S k i j)
    + 9 * c1 * (Bf D T s m i j k + Bf D T s m i k j + (Bf D T s m j i k + Bf D T s m j k i) + (Bf D T s m k i j + Bf D T s m k j i))
    + a * (1 / s i j + 1 / s i k + 1 / s j k)

end

variable {x : Fin 11 → Fin 4 → ℝ}

/-- the balance equation for the projection of `x j` -/
theorem Bf_sum (hx : IsMinimizer x) {D : ℝ} (hD : 0 < D) (m : Fin 11 → Fin 11 → ℝ) (i j : Fin 11) (hij : j ≠ i) :
    ∑ k with k ≠ i ∧ k ≠ j, Bf D (fun i j => D * dt (x i) (x j)) (fun i j => D - D * dt (x i) (x j)) m i j k = -((D ^ 2 - (D * dt (x i) (x j)) ^ 2) * m i j) := by
  have h := balance hx i j
  have pos : ∀ k, k ≠ i → 0 < 1 - dt (x i) (x k) := fun k hk => by have := dt_lt_one hx.1 hx.2.1 (Ne.symm hk); linarith
  have e : ∀ k ∈ univ.filter (fun k => k ≠ i), Bf D (fun i j => D * dt (x i) (x j)) (fun i j => D - D * dt (x i) (x j)) m i j k
      = (m i j * (D - D * dt (x i) (x j)) ^ 2) * ((1 / (1 - dt (x i) (x k))) ^ 2 * (dt (x k) (x j) - dt (x i) (x k) * dt (x i) (x j))) := fun k hk => by
    have p := pos k (mem_filter.1 hk).2
    unfold Bf
    have q : D - D * dt (x i) (x k) ≠ 0 := by have := mul_pos hD p; nlinarith
    dsimp only
    rw [dt_comm (x j) (x k)]
    field_simp
  have h1 : ∑ k with k ≠ i, Bf D (fun i j => D * dt (x i) (x j)) (fun i j => D - D * dt (x i) (x j)) m i j k = 0 := by
    rw [sum_congr rfl e, ← mul_sum, h, mul_zero]
  have h2 : univ.filter (fun k => k ≠ i) = insert j (univ.filter fun k => k ≠ i ∧ k ≠ j) := by
    ext k; simp only [mem_filter, mem_univ, true_and, mem_insert]
    by_cases g : k = j
    · subst g; simp [hij]
    · simp [g]
  rw [h2, sum_insert (by simp)] at h1
  have h3 : Bf D (fun i j => D * dt (x i) (x j)) (fun i j => D - D * dt (x i) (x j)) m i j j = (D ^ 2 - (D * dt (x i) (x j)) ^ 2) * m i j := by
    unfold Bf
    have q : D - D * dt (x i) (x j) ≠ 0 := by have := mul_pos hD (pos j hij); nlinarith
    dsimp only
    rw [dt_self hx.1 j, mul_div_assoc, div_self (pow_ne_zero 2 q)]
    ring
  linarith

theorem typed_sum (hx : IsMinimizer x) {D a b c1 : ℝ} (hD : 0 < D) (hb : 0 ≤ b) (m : Fin 11 → Fin 11 → ℝ) (S sh Λ : Fin 11 → Fin 11 → Fin 11 → ℝ)
    (hS : ∀ i, 0 ≤ ∑ j with j ≠ i, ∑ l with l ≠ i, S i j l) (hsh : ∀ i j, j ≠ i → ∑ k with k ≠ i ∧ k ≠ j, sh i j k = 0)
    (hG : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Λ i j k ≤ Gf D a b c1 (fun i j => D * dt (x i) (x j)) (fun i j => D - D * dt (x i) (x j)) m S sh i j k) :
    Tr3 Λ ≤ 108 * a / D * energy x := by
  refine (Tr3_mono hG).trans ?_
  obtain ⟨T, hT⟩ : ∃ T : Fin 11 → Fin 11 → ℝ, T = fun i j => D * dt (x i) (x j) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : Fin 11 → Fin 11 → ℝ, s = fun i j => D - D * dt (x i) (x j) := ⟨_, rfl⟩
  have hB := Bf_sum hx hD m
  rw [← hT, ← hs]
  rw [← hT, ← hs] at hB
  -- the parts
  have p1 : Tr3 (Pf D b c1 T m S sh) = 18 * c1 * ∑ i, ∑ j with j ≠ i, (D ^ 2 - T i j ^ 2) * m i j - 18 * b * ∑ i, ∑ j with j ≠ i, S i j j := by
    have e : Tr3 (Pf D b c1 T m S sh) = Tr3 (fun i j _ => c1 * (D ^ 2 - T i j ^ 2) * (m i j + m j i) - b * (S i j j + S j i i)) + Tr3 sh := by
      rw [← Tr3_add]; rfl
    have e2 : Tr3 sh = 0 := by
      rw [Tr3_third]
      exact sum_eq_zero fun i _ => sum_eq_zero fun j hj => hsh i j (mem_filter.1 hj).2
    have hTs : ∀ i j, T i j = T j i := fun i j => by rw [hT]; dsimp only; rw [dt_comm]
    have e3 : ∑ i, ∑ j with j ≠ i, (c1 * (D ^ 2 - T i j ^ 2) * (m i j + m j i) - b * (S i j j + S j i i))
        = c1 * (∑ i, ∑ j with j ≠ i, (D ^ 2 - T i j ^ 2) * m i j + ∑ i, ∑ j with j ≠ i, (D ^ 2 - T j i ^ 2) * m j i)
          - b * (∑ i, ∑ j with j ≠ i, S i j j + ∑ i, ∑ j with j ≠ i, S j i i) := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [hTs j i]; ring
    rw [e, e2, Tr3_pair, e3, swap2 fun i j => (D ^ 2 - T i j ^ 2) * m i j, swap2 fun i j => S i j j]
    ring
  have p2 : Tr3 (Bf D T s m) = -∑ i, ∑ j with j ≠ i, (D ^ 2 - T i j ^ 2) * m i j := by
    rw [Tr3_third, ← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [hB i j (mem_filter.1 hj).2, hT]
  have p3 : ∑ i, ∑ j with j ≠ i, S i j j + Tr3 S = ∑ i, ∑ j with j ≠ i, ∑ l with l ≠ i, S i j l := by
    rw [Tr3_third, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have h2 : univ.filter (fun k => k ≠ i) = insert j (univ.filter fun k => k ≠ i ∧ k ≠ j) := by
      ext k; simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases g : k = j
      · subst g; simp [(mem_filter.1 hj).2]
      · simp [g]
    rw [h2, sum_insert (by simp)]
  have p4 : Tr3 (fun i j _ => 1 / s i j) = 36 / D * energy x := by
    rw [Tr3_pair, energy_eq_pp hx.1]
    have e : ∑ i, ∑ j with j ≠ i, 1 / s i j = 1 / D * ∑ i, ∑ j with j ≠ i, pp x i j := by
      simp only [mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
      have := dt_lt_one hx.1 hx.2.1 (Ne.symm (mem_filter.1 hj).2)
      have q : 1 - dt (x i) (x j) ≠ 0 := by linarith
      rw [hs]; unfold pp; dsimp only
      rw [show D - D * dt (x i) (x j) = D * (1 - dt (x i) (x j)) by ring]
      field_simp
    rw [e, ← two_mul_sum_lt (fun i j => pp x i j) (pp_comm x)]
    have e3 : ∑ i, ∑ j with i < j, pp x i j / 2 = (∑ i, ∑ j with i < j, pp x i j) / 2 := by
      simp only [div_eq_mul_inv, sum_mul]
    rw [e3]
    field_simp
    ring
  have e : Tr3 (Gf D a b c1 T s m S sh) = 3 * Tr3 (Pf D b c1 T m S sh) - 54 * b * Tr3 S + 54 * c1 * Tr3 (Bf D T s m) + 3 * a * Tr3 (fun i j _ => 1 / s i j) := by
    have g : Gf D a b c1 T s m S sh = fun i j k => (Pf D b c1 T m S sh i j k + (Pf D b c1 T m S sh i k j + Pf D b c1 T m S sh j k i))
        + (-(18 * b) * (S i j k + (S j i k + S k i j)) + (9 * c1 * (Bf D T s m i j k + (Bf D T s m i k j + (Bf D T s m j i k + (Bf D T s m j k i + (Bf D T s m k i j + Bf D T s m k j i)))))
          + a * (1 / s i j + (1 / s i k + 1 / s j k)))) := by
      funext i j k; unfold Gf; ring
    have c231 : ∀ F : Fin 11 → Fin 11 → Fin 11 → ℝ, Tr3 (fun i j k => F j k i) = Tr3 F := fun F => by
      rw [Tr3_12 fun i j k => F i k j, Tr3_23]
    have c312 : ∀ F : Fin 11 → Fin 11 → Fin 11 → ℝ, Tr3 (fun i j k => F k i j) = Tr3 F := fun F => by
      rw [Tr3_23 fun i j k => F j i k, Tr3_12]
    have c321 : ∀ F : Fin 11 → Fin 11 → Fin 11 → ℝ, Tr3 (fun i j k => F k j i) = Tr3 F := fun F => by
      rw [Tr3_23 fun i j k => F j k i, c231]
    rw [g]
    simp only [Tr3_add, Tr3_mul]
    rw [Tr3_23 (Pf D b c1 T m S sh), c231 (Pf D b c1 T m S sh), Tr3_12 S, c312 S, Tr3_23 (Bf D T s m), Tr3_12 (Bf D T s m), c231 (Bf D T s m), c312 (Bf D T s m), c321 (Bf D T s m),
      Tr3_23 (fun i j _ => 1 / s i j), c231 (fun i j _ => 1 / s i j)]
    ring
  have q : 0 ≤ ∑ i, ∑ j with j ≠ i, ∑ l with l ≠ i, S i j l := sum_nonneg fun i _ => hS i
  rw [← p3] at q
  have q2 := mul_nonneg hb q
  rw [e, p1, p2, p4]
  have : 3 * a * (36 / D * energy x) = 108 * a / D * energy x := by ring
  rw [this]
  linarith

end HE.N11.Ty
