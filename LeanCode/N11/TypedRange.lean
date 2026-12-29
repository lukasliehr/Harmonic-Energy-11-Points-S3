import N11.Upper
import N11.TypedSum

/-!
# All inner products of a minimizer are below `.608`

The linear programming bound: `g(t) = (1686 + 874 (2 t) + 342 (4 t^2 - 1) + 81 (8 t^3 - 4 t)) / 2704` is at most `1 / (2 - 2 t)`, and the sums of the four terms over all pairs of points
of the sphere are nonnegative. For `t ≥ .608` there is a gap `5 / 23`, and this gap is too large for a minimizer.
-/

namespace HE.N11.Ty

open HE HE.N11 HE.N11.Cover Finset

/-- a kernel that is a sum of products gives a nonnegative double sum -/
theorem psd {N M : ℕ} (x : Fin N → Fin 4 → ℝ) (c : Fin M → ℝ) (hc : ∀ m, 0 ≤ c m) (f : Fin M → (Fin 4 → ℝ) → ℝ) (K : ℝ → ℝ)
    (h : ∀ i j, K (dt (x i) (x j)) = ∑ m, c m * (f m (x i) * f m (x j))) : 0 ≤ ∑ i, ∑ j, K (dt (x i) (x j)) := by
  have e : ∑ i, ∑ j, K (dt (x i) (x j)) = ∑ m, c m * (∑ i, f m (x i)) ^ 2 := by
    simp only [h]
    rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
  rw [e]
  exact sum_nonneg fun m _ => mul_nonneg (hc m) (sq_nonneg _)

theorem psd1 {N : ℕ} (x : Fin N → Fin 4 → ℝ) : 0 ≤ ∑ i, ∑ j, dt (x i) (x j) :=
  psd x (fun _ : Fin 4 => 1) (fun _ => zero_le_one) (fun m u => u m) (fun t => t) fun i j => by
    unfold dt; exact sum_congr rfl fun k _ => (one_mul _).symm

theorem psd2 {N : ℕ} {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) : 0 ≤ ∑ i, ∑ j, (dt (x i) (x j) ^ 2 - 1 / 4) :=
  psd x (![1, 1, 1, 1, 2, 2, 2, 2, 2, 2] : Fin 10 → ℝ) (fun m => by fin_cases m <;> norm_num)
    (![fun u => u 0 ^ 2 - 1 / 4, fun u => u 1 ^ 2 - 1 / 4, fun u => u 2 ^ 2 - 1 / 4, fun u => u 3 ^ 2 - 1 / 4, fun u => u 0 * u 1, fun u => u 0 * u 2, fun u => u 0 * u 3, fun u => u 1 * u 2,
      fun u => u 1 * u 3, fun u => u 2 * u 3]) (fun t => t ^ 2 - 1 / 4) fun i j => by
    have h1 := hx i; have h2 := hx j
    rw [Fin.sum_univ_four] at h1 h2
    unfold dt
    simp only [Fin.sum_univ_four]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    linear_combination (1 / 4) * h1 + (1 / 4) * h2

theorem psd3 {N : ℕ} {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) : 0 ≤ ∑ i, ∑ j, (dt (x i) (x j) ^ 3 - dt (x i) (x j) / 2) :=
  psd x (![1, 1, 1, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 6, 6, 6, 6] : Fin 20 → ℝ) (fun m => by fin_cases m <;> norm_num)
    (![fun u => u 0 ^ 3 - u 0 / 2, fun u => u 1 ^ 3 - u 1 / 2, fun u => u 2 ^ 3 - u 2 / 2, fun u => u 3 ^ 3 - u 3 / 2,
      fun u => u 0 ^ 2 * u 1 - u 1 / 6, fun u => u 0 ^ 2 * u 2 - u 2 / 6, fun u => u 0 ^ 2 * u 3 - u 3 / 6,
      fun u => u 1 ^ 2 * u 0 - u 0 / 6, fun u => u 1 ^ 2 * u 2 - u 2 / 6, fun u => u 1 ^ 2 * u 3 - u 3 / 6,
      fun u => u 2 ^ 2 * u 0 - u 0 / 6, fun u => u 2 ^ 2 * u 1 - u 1 / 6, fun u => u 2 ^ 2 * u 3 - u 3 / 6,
      fun u => u 3 ^ 2 * u 0 - u 0 / 6, fun u => u 3 ^ 2 * u 1 - u 1 / 6, fun u => u 3 ^ 2 * u 2 - u 2 / 6,
      fun u => u 0 * u 1 * u 2, fun u => u 0 * u 1 * u 3, fun u => u 0 * u 2 * u 3, fun u => u 1 * u 2 * u 3]) (fun t => t ^ 3 - t / 2) fun i j => by
    have h1 := hx i; have h2 := hx j
    rw [Fin.sum_univ_four] at h1 h2
    unfold dt
    simp only [Fin.sum_univ_four]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
    linear_combination (1 / 2) * (x i 0 * x j 0 + x i 1 * x j 1 + x i 2 * x j 2 + x i 3 * x j 3) * (h1 + h2)

/-- the polynomial of the bound: `1 - (2 - 2 t) g(t) = (9 t^2 + 5 t - 1)^2 / 169` -/
noncomputable def gl (t : ℝ) : ℝ := (1686 + 874 * (2 * t) + 342 * (4 * t ^ 2 - 1) + 81 * (8 * t ^ 3 - 4 * t)) / 2704

theorem gl_eq (t : ℝ) : 1 - (2 - 2 * t) * gl t = (9 * t ^ 2 + 5 * t - 1) ^ 2 / 169 := by unfold gl; ring

theorem gl_le {t : ℝ} (h : t < 1) : gl t ≤ 1 / (2 - 2 * t) := by
  rw [le_div_iff₀ (by linarith)]
  have := gl_eq t
  have : 0 ≤ (9 * t ^ 2 + 5 * t - 1) ^ 2 / 169 := by positivity
  linarith

theorem gl_gap {t : ℝ} (h : t < 1) (h1 : 608 / 1000 ≤ t) : gl t + 5 / 23 ≤ 1 / (2 - 2 * t) := by
  rw [le_div_iff₀ (by linarith)]
  have h2 := gl_eq t
  have h3 : 5366976 / 1000000 ≤ 9 * t ^ 2 + 5 * t - 1 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)]
  have h4 : (5366976 / 1000000) ^ 2 ≤ (9 * t ^ 2 + 5 * t - 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h3 2
  have h5 : (2 - 2 * t) * (5 / 23) ≤ (5366976 / 1000000) ^ 2 / 169 := by norm_num; linarith
  linarith

/-- **Range.** All inner products of different points of a minimizer are below `.608`. -/
theorem range_lt {x : Conf} (hx : IsMinimizer x) {i j : Fin 11} (hij : i ≠ j) : dt (x i) (x j) < 608 / 1000 := by
  by_contra h
  have h := not_lt.1 h
  have lt1 : ∀ a b, a ≠ b → dt (x a) (x b) < 1 := fun a b hab => dt_lt_one hx.1 hx.2.1 hab
  obtain ⟨e, he⟩ : ∃ e : Fin 11 → Fin 11 → ℝ, e = fun a b => 1 / (2 - 2 * dt (x a) (x b)) - gl (dt (x a) (x b)) := ⟨_, rfl⟩
  have e0 : ∀ a b, a ≠ b → 0 ≤ e a b := fun a b hab => by rw [he]; exact sub_nonneg.2 (gl_le (lt1 a b hab))
  have e1 : 5 / 23 ≤ e i j := by rw [he]; have := gl_gap (lt1 i j hij) h; dsimp only; linarith
  have e2 : 5 / 23 ≤ e j i := by rw [he]; have := gl_gap (lt1 j i hij.symm) (by rw [dt_comm]; exact h); dsimp only; linarith
  have s0 : ∀ a ∈ (univ : Finset (Fin 11)), 0 ≤ ∑ b with b ≠ a, e a b := fun a _ => sum_nonneg fun b hb => e0 a b (Ne.symm (mem_filter.1 hb).2)
  have s1 : e i j ≤ ∑ b with b ≠ i, e i b := single_le_sum (f := fun b => e i b) (fun b hb => e0 i b (Ne.symm (mem_filter.1 hb).2)) (mem_filter.2 ⟨mem_univ _, hij.symm⟩)
  have s2 : e j i ≤ ∑ b with b ≠ j, e j b := single_le_sum (f := fun b => e j b) (fun b hb => e0 j b (Ne.symm (mem_filter.1 hb).2)) (mem_filter.2 ⟨mem_univ _, hij⟩)
  have s3 : (∑ b with b ≠ i, e i b) + ∑ b with b ≠ j, e j b ≤ ∑ a, ∑ b with b ≠ a, e a b := add_le_sum s0 (mem_univ i) (mem_univ j) hij
  have t1 : ∑ a, ∑ b with b ≠ a, e a b = 2 * energy x - ∑ a, ∑ b with b ≠ a, gl (dt (x a) (x b)) := by
    rw [energy_eq_pp hx.1, two_mul_sum_lt (fun i j => pp x i j / 2) fun a b => by rw [pp_comm]]
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => ?_
    have := lt1 a b (Ne.symm (mem_filter.1 hb).2)
    rw [he]; unfold pp
    dsimp only
    rw [show 2 - 2 * dt (x a) (x b) = (1 - dt (x a) (x b)) * 2 by ring, ← div_div]
  have t2 : ∑ a, ∑ b, gl (dt (x a) (x b)) = ∑ a, ∑ b with b ≠ a, gl (dt (x a) (x b)) + 11 * gl 1 := by
    have : ∀ a, ∑ b, gl (dt (x a) (x b)) = ∑ b with b ≠ a, gl (dt (x a) (x b)) + gl 1 := fun a => by
      rw [← sum_erase_add univ _ (mem_univ a), dt_self hx.1, filter_ne']
    rw [sum_congr rfl fun a _ => this a, sum_add_distrib]
    simp
  have t3 : ∑ a, ∑ b, gl (dt (x a) (x b)) = 121 * (1686 / 2704) + 2 * (874 / 2704) * ∑ a, ∑ b, dt (x a) (x b)
      + 4 * (342 / 2704) * ∑ a, ∑ b, (dt (x a) (x b) ^ 2 - 1 / 4) + 8 * (81 / 2704) * ∑ a, ∑ b, (dt (x a) (x b) ^ 3 - dt (x a) (x b) / 2) := by
    have : ∑ a : Fin 11, ∑ b : Fin 11, gl (dt (x a) (x b)) = ∑ a : Fin 11, ∑ b : Fin 11, (1686 / 2704 + 2 * (874 / 2704) * dt (x a) (x b)
        + 4 * (342 / 2704) * (dt (x a) (x b) ^ 2 - 1 / 4) + 8 * (81 / 2704) * (dt (x a) (x b) ^ 3 - dt (x a) (x b) / 2)) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
      unfold gl; ring
    rw [this]
    simp only [sum_add_distrib, ← mul_sum]
    simp
    norm_num
  have q1 := psd1 x
  have q2 := psd2 hx.1
  have q3 := psd3 hx.1
  have hu := ub x hx
  have hg : gl 1 = 4784 / 2704 := by unfold gl; norm_num
  rw [hg] at t2
  norm_num at hu
  linarith

end HE.N11.Ty
