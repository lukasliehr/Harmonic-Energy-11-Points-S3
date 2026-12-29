module

public import HE.ElevenBound

/-!
# The local lemma for eleven points: the estimate for a block of rows

`Bnd` collects the finite inequalities for a family of rows of multipliers. `Bnd.le` is the estimate of the linear part of the balance equations for
a vector `x = w + ∑ y_m S_m`.
-/

@[expose] public section

namespace HE.L11

open Finset

variable {N : ℕ} {α : Type}

/-! ## Linearity -/

theorem UK_mix (κ : ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℝ) (S : ℕ → ℕ → ℕ → ℝ) (y : ℕ → ℝ) (n i j : ℕ) :
    UK N κ (fun i j => w i j + ∑ m ∈ range n, y m * S m i j) i j = UK N κ w i j + ∑ m ∈ range n, y m * UK N κ (S m) i j := by
  unfold UK
  simp only [mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have : ∑ m ∈ range n, y m * ((κ i k - κ j k) * (S m j k - S m i k)) = (κ i k - κ j k) * (∑ m ∈ range n, y m * S m j k - ∑ m ∈ range n, y m * S m i k) := by
    rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun m _ => by ring
  rw [this]; ring

theorem VK_mix (κ : ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℝ) (S : ℕ → ℕ → ℕ → ℝ) (y : ℕ → ℝ) (n i j : ℕ) :
    VK N κ (fun i j => w i j + ∑ m ∈ range n, y m * S m i j) i j = VK N κ w i j + ∑ m ∈ range n, y m * VK N κ (S m) i j := by
  unfold VK
  simp only [mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have : ∑ m ∈ range n, y m * (κ i k * S m i k + κ j k * S m j k) = κ i k * ∑ m ∈ range n, y m * S m i k + κ j k * ∑ m ∈ range n, y m * S m j k := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun m _ => by ring
  rw [this]; ring

theorem Op_mix (e : ℕ → ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) (w : ℕ → ℕ → ℝ) (S : ℕ → ℕ → ℕ → ℝ) (y : ℕ → ℝ) (n i j : ℕ) :
    Op N e f (fun i j => w i j + ∑ m ∈ range n, y m * S m i j) i j = Op N e f w i j + ∑ m ∈ range n, y m * Op N e f (S m) i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : (fun i j => w i j + ∑ m ∈ range (n + 1), y m * S m i j) = fun i j => (fun i j => w i j + ∑ m ∈ range n, y m * S m i j) i j + (fun i j => y n * S n i j) i j := by
      funext i j; dsimp only; rw [sum_range_succ]; ring
    rw [e1, Op_add, ih, Op_mul, sum_range_succ]; ring

/-- A quadratic form on `w + ∑ y_m S_m`. -/
theorem quad_mix {e : ℕ → ℕ → ℝ} {h : ℕ → ℕ → ℕ → ℝ} (hh : ∀ i j k, h i j k = h i k j) {w : ℕ → ℕ → ℝ} (hw : Sym w)
    {S : ℕ → ℕ → ℕ → ℝ} (hS : ∀ m, Sym (S m)) (y : ℕ → ℝ) (n : ℕ) :
    SE N (fun i j => (w i j + ∑ m ∈ range n, y m * S m i j) * Op N e h (fun i j => w i j + ∑ m ∈ range n, y m * S m i j) i j)
      = SE N (fun i j => w i j * Op N e h w i j) + (∑ m ∈ range n, y m * SE N (fun i j => w i j * Op N e h (S m) i j)
        + ∑ m ∈ range n, y m * SE N (fun i j => w i j * Op N e h (S m) i j))
        + ∑ m ∈ range n, y m * ∑ l ∈ range n, y l * SE N fun i j => S m i j * Op N e h (S l) i j := by
  have hs : ∀ m, SE N (fun i j => S m i j * Op N e h w i j) = SE N fun i j => w i j * Op N e h (S m) i j := by
    intro m
    rw [SE_op hw (hS m)]
    have : (fun i j k => h i k j) = h := by funext i j k; exact (hh i j k).symm
    rw [this]
  have e1 : ∀ i j, (w i j + ∑ m ∈ range n, y m * S m i j) * Op N e h (fun i j => w i j + ∑ m ∈ range n, y m * S m i j) i j
      = w i j * Op N e h w i j + (∑ m ∈ range n, y m * (w i j * Op N e h (S m) i j) + ∑ m ∈ range n, y m * (S m i j * Op N e h w i j))
        + ∑ m ∈ range n, ∑ l ∈ range n, y m * (y l * (S m i j * Op N e h (S l) i j)) := by
    intro i j
    rw [Op_mix]
    have a : ∑ m ∈ range n, ∑ l ∈ range n, y m * (y l * (S m i j * Op N e h (S l) i j))
        = (∑ m ∈ range n, y m * S m i j) * ∑ l ∈ range n, y l * Op N e h (S l) i j := by
      rw [sum_mul_sum]; exact sum_congr rfl fun m _ => sum_congr rfl fun l _ => by ring
    have b : ∑ m ∈ range n, y m * (w i j * Op N e h (S m) i j) = w i j * ∑ m ∈ range n, y m * Op N e h (S m) i j := by
      rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    have c : ∑ m ∈ range n, y m * (S m i j * Op N e h w i j) = (∑ m ∈ range n, y m * S m i j) * Op N e h w i j := by
      rw [sum_mul]; exact sum_congr rfl fun m _ => by ring
    rw [a, b, c]; ring
  have e2 : (fun i j => (w i j + ∑ m ∈ range n, y m * S m i j) * Op N e h (fun i j => w i j + ∑ m ∈ range n, y m * S m i j) i j) = _ := funext fun i => funext fun j => e1 i j
  rw [e2, SE_add, SE_add, SE_add, SE_sum, SE_sum, SE_sum]
  congr 1
  · congr 1
    congr 1
    · exact sum_congr rfl fun m _ => SE_mul _ _
    · exact sum_congr rfl fun m _ => by rw [SE_mul, hs]
  · refine sum_congr rfl fun m _ => ?_
    rw [SE_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [SE_mul, SE_mul]

/-! ## The cubic remainder -/

/-- The coefficients that bound the cubic remainder. -/
noncomputable def e3 (N : ℕ) (κ c P : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  26 / 25 * (P i j ^ 4 * |2 * sK κ i j + VK N κ c i j|) + 43 / 10 * (P i j ^ 5 * |UK N κ c i j|)
noncomputable def f3 (κ P : ℕ → ℕ → ℝ) (i j k : ℕ) : ℝ := 161 / 50 * (P i j ^ 4 * |κ j k - κ i k|) + 26 / 25 * (P i j ^ 3 * |κ i k|)
noncomputable def b3 (N : ℕ) (κ c P S : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  e3 N κ c P i j * |S i j| + 161 / 50 * (P i j ^ 4 * |UK N κ S i j|) + 26 / 25 * (P i j ^ 3 * |VK N κ S i j|)

theorem frac_bounds {v : ℝ} (h : |v| ≤ 1 / 30) : |1 / (1 - v)| ≤ 26 / 25 ∧ |(4 - 3 * v) / (1 - v) ^ 2| ≤ 43 / 10 ∧ |(3 - 2 * v) / (1 - v) ^ 2| ≤ 161 / 50 := by
  have h1 := abs_le.1 h
  have p : 0 < 1 - v := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_pos (by positivity), div_le_iff₀ p]; linarith
  · rw [abs_of_pos (div_pos (by linarith) (by positivity)), div_le_iff₀ (by positivity)]; nlinarith
  · rw [abs_of_pos (div_pos (by linarith) (by positivity)), div_le_iff₀ (by positivity)]; nlinarith

theorem cK_le {κ c P w : ℕ → ℕ → ℝ} {S : ℕ → ℕ → ℕ → ℝ} {y : ℕ → ℝ} {n : ℕ} (hP0 : ∀ i j, 0 ≤ P i j) (hPs : Sym P) {i j : ℕ}
    (hv : |P i j * (w i j + ∑ m ∈ range n, y m * S m i j)| ≤ 1 / 30) :
    |cK N κ c P (fun i j => w i j + ∑ m ∈ range n, y m * S m i j) i j|
      ≤ Op N (e3 N κ c P) (f3 κ P) (fun i j => |w i j|) i j + ∑ m ∈ range n, |y m| * b3 N κ c P (S m) i j := by
  obtain ⟨p1, p2, p3⟩ := frac_bounds hv
  have q := hP0 i j
  unfold cK
  dsimp only
  rw [UK_mix, VK_mix]
  generalize hx : w i j + ∑ m ∈ range n, y m * S m i j = x at p1 p2 p3 ⊢
  generalize 1 / (1 - P i j * x) = a1 at p1 ⊢
  generalize (4 - 3 * (P i j * x)) / (1 - P i j * x) ^ 2 = a2 at p2 ⊢
  generalize (3 - 2 * (P i j * x)) / (1 - P i j * x) ^ 2 = a3 at p3 ⊢
  -- the form for one vector
  have one : ∀ X U V : ℝ, |(a1 * (P i j ^ 4 * (2 * sK κ i j + VK N κ c i j)) + a2 * (P i j ^ 5 * UK N κ c i j)) * X + a3 * (P i j ^ 4 * U) + a1 * (P i j ^ 3 * V)|
      ≤ e3 N κ c P i j * |X| + 161 / 50 * (P i j ^ 4 * |U|) + 26 / 25 * (P i j ^ 3 * |V|) := by
    intro X U V
    have t1 : |a1 * (P i j ^ 4 * (2 * sK κ i j + VK N κ c i j)) + a2 * (P i j ^ 5 * UK N κ c i j)| ≤ e3 N κ c P i j := by
      unfold e3
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg q 4)]; exact mul_le_mul_of_nonneg_right p1 (by positivity)
      · rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg q 5)]; exact mul_le_mul_of_nonneg_right p2 (by positivity)
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right t1 (abs_nonneg _)
    · rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg q 4)]; exact mul_le_mul_of_nonneg_right p3 (by positivity)
    · rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg q 3)]; exact mul_le_mul_of_nonneg_right p1 (by positivity)
  have split : (a1 * (P i j ^ 4 * (2 * sK κ i j + VK N κ c i j)) + a2 * (P i j ^ 5 * UK N κ c i j)) * x
        + a3 * (P i j ^ 4 * (UK N κ w i j + ∑ m ∈ range n, y m * UK N κ (S m) i j)) + a1 * (P i j ^ 3 * (VK N κ w i j + ∑ m ∈ range n, y m * VK N κ (S m) i j))
      = ((a1 * (P i j ^ 4 * (2 * sK κ i j + VK N κ c i j)) + a2 * (P i j ^ 5 * UK N κ c i j)) * w i j + a3 * (P i j ^ 4 * UK N κ w i j) + a1 * (P i j ^ 3 * VK N κ w i j))
        + ∑ m ∈ range n, y m * ((a1 * (P i j ^ 4 * (2 * sK κ i j + VK N κ c i j)) + a2 * (P i j ^ 5 * UK N κ c i j)) * S m i j + a3 * (P i j ^ 4 * UK N κ (S m) i j)
          + a1 * (P i j ^ 3 * VK N κ (S m) i j)) := by
    generalize a1 * (P i j ^ 4 * (2 * sK κ i j + VK N κ c i j)) + a2 * (P i j ^ 5 * UK N κ c i j) = E
    have : ∑ m ∈ range n, y m * (E * S m i j + a3 * (P i j ^ 4 * UK N κ (S m) i j) + a1 * (P i j ^ 3 * VK N κ (S m) i j))
        = E * ∑ m ∈ range n, y m * S m i j + a3 * (P i j ^ 4 * ∑ m ∈ range n, y m * UK N κ (S m) i j) + a1 * (P i j ^ 3 * ∑ m ∈ range n, y m * VK N κ (S m) i j) := by
      simp only [mul_sum]
      rw [← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun m _ => by ring
    rw [this, ← hx]; ring
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add ((one _ _ _).trans ?_) ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)))
  · have u : |UK N κ w i j| ≤ ∑ k ∈ oth N i j, (|κ j k - κ i k| * |w i k| + |κ i k - κ j k| * |w j k|) := by
      unfold UK
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_sub_comm (κ j k), ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [add_comm]; exact abs_sub _ _
    have v : |VK N κ w i j| ≤ ∑ k ∈ oth N i j, (|κ i k| * |w i k| + |κ j k| * |w j k|) := by
      unfold VK
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    unfold Op f3
    have w1 : ∑ k ∈ oth N i j, ((161 / 50 * (P i j ^ 4 * |κ j k - κ i k|) + 26 / 25 * (P i j ^ 3 * |κ i k|)) * |w i k|
          + (161 / 50 * (P j i ^ 4 * |κ i k - κ j k|) + 26 / 25 * (P j i ^ 3 * |κ j k|)) * |w j k|)
        = 161 / 50 * (P i j ^ 4 * ∑ k ∈ oth N i j, (|κ j k - κ i k| * |w i k| + |κ i k - κ j k| * |w j k|))
          + 26 / 25 * (P i j ^ 3 * ∑ k ∈ oth N i j, (|κ i k| * |w i k| + |κ j k| * |w j k|)) := by
      simp only [mul_sum]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun k _ => by rw [hPs j i]; ring
    rw [w1, add_assoc]
    gcongr
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (one _ _ _) (abs_nonneg _)

/-! ## The estimate -/

/-- The finite inequalities for a family of rows `κ o`; `T o` is the intended linear part. -/
structure Bnd (N : ℕ) (O : Finset α) (κ : α → ℕ → ℕ → ℝ) (c P : ℕ → ℕ → ℝ) (n : ℕ) (S : ℕ → ℕ → ℕ → ℝ) (T : α → ℕ → ℕ → ℝ) (γ ε q₁ q₂ q₃ c₁ c₂ : ℝ) : Prop where
  pos : 0 ≤ γ ∧ 0 ≤ ε ∧ 0 ≤ q₁ ∧ 0 ≤ q₂ ∧ 0 ≤ q₃ ∧ 0 ≤ c₁ ∧ 0 ≤ c₂
  con : ∑ o ∈ O, SE N (gK N (κ o) c P) ^ 2 ≤ γ ^ 2
  lin : ∑ o ∈ O, SE N (fun i j => (Op N (eL N (κ o) c P) (fun i j k => fL (κ o) P i k j) (fun _ _ => 1) i j - T o i j) ^ 2) ≤ ε ^ 2
  ww : ∃ G : ℕ → ℕ → ℝ, (∀ i j, 0 < G i j) ∧ Sym G ∧ ∀ i j, i < N → j < N → i < j →
    ∑ o ∈ O, Op N (ab1 (eQ N (κ o) c P)) (ab2 (hQ (κ o) P)) (Op N (ab1 (eQ N (κ o) c P)) (ab2 (hQ (κ o) P)) G) i j ≤ q₁ ^ 2 * G i j
  wy : ∑ o ∈ O, ∑ m ∈ range n, SE N (fun i j => Op N (eQ N (κ o) c P) (hQ (κ o) P) (S m) i j ^ 2) ≤ q₂ ^ 2
  yy : ∑ o ∈ O, ∑ m ∈ range n, ∑ l ∈ range n, SE N (fun i j => S m i j * Op N (eQ N (κ o) c P) (hQ (κ o) P) (S l) i j) ^ 2 ≤ q₃ ^ 2
  cw : ∀ i j, i < N → j < N → i < j → ∑ o ∈ O, Fr N (e3 N (κ o) c P) (f3 (κ o) P) i j ≤ c₁ ^ 2
  cy : ∀ i j, i < N → j < N → i < j → ∑ o ∈ O, ∑ m ∈ range n, b3 N (κ o) c P (S m) i j ^ 2 ≤ c₂ ^ 2

theorem e_symm {κ c P : ℕ → ℕ → ℝ} (hP : Sym P) : Sym (eQ N κ c P) := by
  intro i j
  have u : UK N κ c i j = UK N κ c j i := by unfold UK; rw [oth_comm]; exact sum_congr rfl fun k _ => by ring
  have v : VK N κ c i j = VK N κ c j i := by unfold VK; rw [oth_comm]; exact sum_congr rfl fun k _ => by ring
  unfold eQ
  rw [u, v, hP i j, show sK κ i j = sK κ j i from add_comm _ _]

theorem Bnd.le {O : Finset α} {κ : α → ℕ → ℕ → ℝ} {c P : ℕ → ℕ → ℝ} {n : ℕ} {S : ℕ → ℕ → ℕ → ℝ} {T : α → ℕ → ℕ → ℝ} {γ ε q₁ q₂ q₃ c₁ c₂ : ℝ}
    (B : Bnd N O κ c P n S T γ ε q₁ q₂ q₃ c₁ c₂) {t x w : ℕ → ℕ → ℝ} {y : ℕ → ℝ} (hx : ∀ i j, x i j = w i j + ∑ m ∈ range n, y m * S m i j)
    (hc : Sym c) (hP : Sym P) (hP0 : ∀ i j, 0 ≤ P i j) (hS : ∀ m, Sym (S m)) (hw : Sym w) (hc1 : ∀ i < N, c i i = 1) (hx0 : ∀ i < N, x i i = 0)
    (hPc : ∀ i < N, ∀ j < N, i ≠ j → P i j * (1 - c i j) = 1) (hs : ∀ i < N, ∀ j < N, i ≠ j → |P i j * x i j| ≤ 1 / 30)
    (ht : ∀ i j, t i j = c i j + x i j)
    (hb : ∀ i < N, ∀ k < N, k ≠ i → ∑ j ∈ (range N).filter (· ≠ i), ((1 - t i j)⁻¹) ^ 2 * (t j k - t i j * t i k) = 0)
    {r W Y : ℝ} (hr : 0 ≤ r) (hW : 0 ≤ W) (hY : 0 ≤ Y) (h1 : SE N (fun i j => x i j ^ 2) ≤ r ^ 2) (h2 : SE N (fun i j => w i j ^ 2) ≤ W ^ 2)
    (h3 : ∑ m ∈ range n, y m ^ 2 ≤ Y ^ 2) :
    L2 O (fun o => SE N (fun i j => x i j * T o i j) + SE N (gK N (κ o) c P))
      (ε * r + (q₁ * W ^ 2 + (q₂ * W * Y + q₂ * W * Y) + q₃ * Y ^ 2 + r ^ 2 * (c₁ * W + c₂ * Y))) := by
  obtain ⟨p1, p2, p3, p4, p5, p6, p7⟩ := B.pos
  have hxs : Sym x := fun i j => by rw [hx, hx, hw i j]; congr 1; exact sum_congr rfl fun m _ => by rw [hS m i j]
  have hxe : x = fun i j => w i j + ∑ m ∈ range n, y m * S m i j := by funext i j; exact hx i j
  obtain ⟨G, g1, g2, g3⟩ := B.ww
  have hhs : ∀ o i j k, hQ (κ o) P i j k = hQ (κ o) P i k j := fun o i j k => by unfold hQ; ring
  have L1 := quad_ww (fun o => e_symm (N := N) (κ := κ o) hP) hhs g1 g2 p3 g3 hw hW h2
  have L2' := quad_wy p4 B.wy hW h2 hY h3
  have L3 := quad_yy p5 B.yy hY h3
  have L4 : L2 O (fun o => SE N fun i j => x i j ^ 2 * cK N (κ o) c P x i j) (r ^ 2 * (c₁ * W + c₂ * Y)) := by
    refine cubic_le (fun i j hi hj hij => ?_) (by positivity) h1
    have a1 : L2 O (fun o => Op N (e3 N (κ o) c P) (f3 (κ o) P) (fun i j => |w i j|) i j) (c₁ * W) := by
      refine ⟨by positivity, ?_⟩
      calc ∑ o ∈ O, Op N (e3 N (κ o) c P) (f3 (κ o) P) (fun i j => |w i j|) i j ^ 2
          ≤ ∑ o ∈ O, Fr N (e3 N (κ o) c P) (f3 (κ o) P) i j * W ^ 2 := by
            refine sum_le_sum fun o _ => (Op_sq_le _ _ (fun i j => by rw [hw i j]) hi hj hij.ne).trans (mul_le_mul_of_nonneg_left ?_ ?_)
            · simpa only [sq_abs] using h2
            · exact add_nonneg (sq_nonneg _) (sum_nonneg fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        _ = (∑ o ∈ O, Fr N (e3 N (κ o) c P) (f3 (κ o) P) i j) * W ^ 2 := (sum_mul _ _ _).symm
        _ ≤ c₁ ^ 2 * W ^ 2 := mul_le_mul_of_nonneg_right (B.cw i j hi hj hij) (sq_nonneg _)
        _ = (c₁ * W) ^ 2 := by ring
    have a2 : L2 O (fun o => ∑ m ∈ range n, |y m| * b3 N (κ o) c P (S m) i j) (c₂ * Y) := by
      refine ⟨by positivity, ?_⟩
      calc ∑ o ∈ O, (∑ m ∈ range n, |y m| * b3 N (κ o) c P (S m) i j) ^ 2
          ≤ ∑ o ∈ O, Y ^ 2 * ∑ m ∈ range n, b3 N (κ o) c P (S m) i j ^ 2 := by
            refine sum_le_sum fun o _ => (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
            simpa only [sq_abs] using h3
        _ = Y ^ 2 * ∑ o ∈ O, ∑ m ∈ range n, b3 N (κ o) c P (S m) i j ^ 2 := (mul_sum _ _ _).symm
        _ ≤ Y ^ 2 * c₂ ^ 2 := mul_le_mul_of_nonneg_left (B.cy i j hi hj hij) (sq_nonneg _)
        _ = (c₂ * Y) ^ 2 := by ring
    refine (a1.add a2).of_le fun o _ => ?_
    rw [hxe]
    refine cK_le hP0 hP ?_
    rw [← hx]
    exact hs i hi j hj hij.ne
  have L5 : L2 O (fun o => SE N fun i j => x i j * (Op N (eL N (κ o) c P) (fun i j k => fL (κ o) P i k j) (fun _ _ => 1) i j - T o i j)) (ε * r) := by
    refine ⟨by positivity, ?_⟩
    calc ∑ o ∈ O, (SE N fun i j => x i j * (Op N (eL N (κ o) c P) (fun i j k => fL (κ o) P i k j) (fun _ _ => 1) i j - T o i j)) ^ 2
        ≤ ∑ o ∈ O, r ^ 2 * SE N (fun i j => (Op N (eL N (κ o) c P) (fun i j k => fL (κ o) P i k j) (fun _ _ => 1) i j - T o i j) ^ 2) :=
          sum_le_sum fun o _ => (SE_cs _ _).trans (mul_le_mul_of_nonneg_right h1 (SE_nonneg fun _ _ => sq_nonneg _))
      _ = r ^ 2 * ∑ o ∈ O, SE N (fun i j => (Op N (eL N (κ o) c P) (fun i j k => fL (κ o) P i k j) (fun _ _ => 1) i j - T o i j) ^ 2) := (mul_sum _ _ _).symm
      _ ≤ r ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_left B.lin (sq_nonneg _)
      _ = (ε * r) ^ 2 := by ring
  refine (L5.add (((L1.add (L2'.add L2')).add L3).add L4)).neg.congr fun o _ => ?_
  have M := master (κ := κ o) hc hP hxs hc1 hx0 hPc (fun i hi j hj hij => by linarith [(abs_le.1 (hs i hi j hj hij)).2]) ht hb
  have q := quad_mix (N := N) (e := eQ N (κ o) c P) (hhs o) hw hS y n
  rw [← hxe] at q
  have q2 : (fun i j => (w i j + ∑ m ∈ range n, y m * S m i j) * Op N (eQ N (κ o) c P) (hQ (κ o) P) x i j)
      = fun i j => x i j * Op N (eQ N (κ o) c P) (hQ (κ o) P) x i j := by funext i j; rw [← hx]
  rw [q2] at q
  have l : SE N (fun i j => x i j * (Op N (eL N (κ o) c P) (fun i j k => fL (κ o) P i k j) (fun _ _ => 1) i j - T o i j))
      = SE N (fun i j => x i j * Op N (eL N (κ o) c P) (fun i j k => fL (κ o) P i k j) (fun _ _ => 1) i j) + -1 * SE N (fun i j => x i j * T o i j) := by
    rw [← SE_mul, ← SE_add]
    exact SE_congr fun i j _ _ _ => by ring
  rw [l]
  rw [q] at M
  linarith

end HE.L11
