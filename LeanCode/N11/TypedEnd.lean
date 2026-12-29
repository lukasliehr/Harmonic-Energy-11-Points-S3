import N11.TypedRange
import N11.Roots
import N11.Typed.Pr095Fin
import N11.Typed.Pr045Fin
import N11.Typed.Pr042Fin
import N11.Typed.Dg0Fin
import N11.Typed.Dg5Fin
import N11.Typed.KtFin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Sort

/-!
# Every minimizer has the type `Typ`

The six typed certificates and the linear programming bound give: all inner products are in `[-.95, .42]`, and the graph with the edges `t < -1/2` has degrees between 1
and 4 and no two points with three common neighbours. It has no triangle because of `|x + y + z|^2 ≥ 0`.
-/

namespace HE.N11.Ty

open HE HE.N11 HE.N11.Cover HE.N11.Dag Finset

/-- an injective list of points is the beginning of a relabelling -/
theorem ext_perm {m : ℕ} (hm : m ≤ 11) (f : Fin m → Fin 11) (hf : Function.Injective f) : ∃ σ : Equiv.Perm (Fin 11), ∀ a : Fin m, σ (Fin.castLE hm a) = f a := by
  classical
  have hg : Function.Injective (Fin.castLE hm) := Fin.castLE_injective hm
  refine ⟨Equiv.extendSubtype (p := fun i => i ∈ Set.range (Fin.castLE hm)) (q := fun i => i ∈ Set.range f) ((Equiv.ofInjective _ hg).symm.trans (Equiv.ofInjective f hf)), fun a => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem _ _ ⟨a, rfl⟩]
  have : (Equiv.ofInjective _ hg).symm ⟨Fin.castLE hm a, ⟨a, rfl⟩⟩ = a := Equiv.ofInjective_symm_apply hg a
  rw [Equiv.trans_apply, this]
  rfl

theorem neg_one_le {x : Conf} (hx : OnSphere x) (i j : Fin 11) : -1 ≤ dt (x i) (x j) := by
  have h : 0 ≤ ∑ k, (x i k + x j k) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  have e : ∑ k, (x i k + x j k) ^ 2 = dt (x i) (x i) + dt (x j) (x j) + 2 * dt (x i) (x j) := by
    unfold dt; rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [e, dt_self hx, dt_self hx] at h
  linarith

/-- a certificate for the inner product of two points -/
theorem pair_no {L U : Fin 11 → Fin 11 → ℤ} {l0 u0 l1 u1 : ℤ}
    (ht : ∀ a b : Fin 11, a ≠ b → ((a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧ L a b = l0 ∧ U a b = u0) ∨ (L a b = l1 ∧ U a b = u1))
    (hno : ∀ y : Conf, IsMinimizer y → (∀ a b, a ≠ b → (L a b : ℝ) ≤ 1000 * dt (y a) (y b) ∧ 1000 * dt (y a) (y b) ≤ U a b) → False)
    {x : Conf} (hx : IsMinimizer x) (h1 : ∀ a b, a ≠ b → (l1 : ℝ) ≤ 1000 * dt (x a) (x b) ∧ 1000 * dt (x a) (x b) ≤ u1) {i j : Fin 11} (hij : i ≠ j)
    (h0 : (l0 : ℝ) ≤ 1000 * dt (x i) (x j) ∧ 1000 * dt (x i) (x j) ≤ u0) : False := by
  obtain ⟨σ, hσ⟩ := ext_perm (m := 2) (by norm_num) ![i, j] (by
    intro a b h; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h hij | exact absurd h hij.symm)
  have s0 : σ 0 = i := hσ 0
  have s1 : σ 1 = j := hσ 1
  refine hno _ (minimizer_perm hx σ) fun a b hab => ?_
  rcases ht a b hab with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h2, h3⟩ | ⟨h2, h3⟩
  · rw [h2, h3, s0, s1]; exact h0
  · rw [h2, h3, s0, s1, dt_comm]; exact h0
  · rw [h2, h3]; exact h1 _ _ fun e => hab (σ.injective e)

/-- **The range of the inner products.** -/
theorem rng {x : Conf} (hx : IsMinimizer x) : ∀ i j, i ≠ j → -950 ≤ 1000 * dt (x i) (x j) ∧ 1000 * dt (x i) (x j) ≤ 420 := by
  have r1 : ∀ a b, a ≠ b → ((-1000 : ℤ) : ℝ) ≤ 1000 * dt (x a) (x b) ∧ 1000 * dt (x a) (x b) ≤ ((608 : ℤ) : ℝ) := fun a b hab => by
    have h1 := neg_one_le hx.1 a b; have h2 := range_lt hx hab
    push_cast; constructor <;> linarith
  have r2 : ∀ a b, a ≠ b → -950 ≤ 1000 * dt (x a) (x b) := fun a b hab => by
    by_contra h
    refine pair_no (L := fun a b => Pr095.lo (Pr095.cl a) (Pr095.cl b)) (U := fun a b => Pr095.up (Pr095.cl a) (Pr095.cl b)) (l0 := -1000) (u0 := -950) (by decide +kernel) (fun y hy hI => Pr095.no hy hI) hx r1 hab ⟨(r1 a b hab).1, ?_⟩
    push_cast; linarith
  have r3 : ∀ a b, a ≠ b → 1000 * dt (x a) (x b) ≤ 450 := fun a b hab => by
    by_contra h
    refine pair_no (L := fun a b => Pr045.lo (Pr045.cl a) (Pr045.cl b)) (U := fun a b => Pr045.up (Pr045.cl a) (Pr045.cl b)) (l0 := 450) (u0 := 608) (by decide +kernel) (fun y hy hI => Pr045.no hy hI) hx r1 hab ⟨?_, (r1 a b hab).2⟩
    push_cast; linarith
  have r4 : ∀ a b, a ≠ b → ((-950 : ℤ) : ℝ) ≤ 1000 * dt (x a) (x b) ∧ 1000 * dt (x a) (x b) ≤ ((450 : ℤ) : ℝ) := fun a b hab => by
    push_cast; exact ⟨r2 a b hab, r3 a b hab⟩
  refine fun a b hab => ⟨r2 a b hab, ?_⟩
  by_contra h
  refine pair_no (L := fun a b => Pr042.lo (Pr042.cl a) (Pr042.cl b)) (U := fun a b => Pr042.up (Pr042.cl a) (Pr042.cl b)) (l0 := 420) (u0 := 450) (by decide +kernel) (fun y hy hI => Pr042.no hy hI) hx r4 hab ⟨?_, (r4 a b hab).2⟩
  push_cast; linarith

theorem dg0_tab : ∀ a b : Fin 11, a ≠ b → ((a = 0 ∨ b = 0) ∧ Dg0.lo (Dg0.cl a) (Dg0.cl b) = -500 ∧ Dg0.up (Dg0.cl a) (Dg0.cl b) = 608) ∨
    (Dg0.lo (Dg0.cl a) (Dg0.cl b) = -1000 ∧ Dg0.up (Dg0.cl a) (Dg0.cl b) = 608) := by decide +kernel

/-- **Every point has a neighbour.** -/
theorem deg_pos {x : Conf} (hx : IsMinimizer x) (u : Fin 11) : ∃ w, Eg x w u := by
  by_contra hc
  have h0 : ∀ w, w ≠ u → -1 / 2 ≤ dt (x w) (x u) := fun w hw => by
    by_contra h; exact hc ⟨w, hw, not_le.1 h⟩
  obtain ⟨σ, hσ⟩ := ext_perm (m := 1) (by norm_num) ![u] fun a b _ => Subsingleton.elim a b
  have s0 : σ 0 = u := hσ 0
  refine Dg0.no (minimizer_perm hx σ) fun a b hab => ?_
  have hne : σ a ≠ σ b := fun e => hab (σ.injective e)
  obtain ⟨g1, g2⟩ := rng hx _ _ hne
  rcases dg0_tab a b hab with ⟨h1, h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> push_cast
  · have : -1 / 2 ≤ dt (x (σ a)) (x (σ b)) := by
      rcases h1 with rfl | rfl
      · rw [s0] at hne ⊢; rw [dt_comm]; exact h0 _ hne.symm
      · rw [s0] at hne ⊢; exact h0 _ hne
    constructor <;> linarith
  · constructor <;> linarith

/-- **No triangle.** -/
theorem no_tri {x : Conf} (hx : IsMinimizer x) (a b c : Fin 11) (h1 : Eg x a b) (h2 : Eg x b c) (h3 : Eg x a c) : False := by
  have h : 0 ≤ ∑ k, (x a k + x b k + x c k) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  have e : ∑ k, (x a k + x b k + x c k) ^ 2 = dt (x a) (x a) + dt (x b) (x b) + dt (x c) (x c) + 2 * dt (x a) (x b) + 2 * dt (x b) (x c) + 2 * dt (x a) (x c) := by
    unfold dt; simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [e, dt_self hx.1, dt_self hx.1, dt_self hx.1] at h
  have := h1.2; have := h2.2; have := h3.2
  linarith

theorem eg_symm {x : Conf} {a b : Fin 11} (h : Eg x a b) : Eg x b a := ⟨h.1.symm, by rw [dt_comm]; exact h.2⟩

theorem dg5_tab : ∀ a b : Fin 11, a ≠ b → ((a = 0 ∧ 1 ≤ b.val ∧ b.val ≤ 5 ∨ b = 0 ∧ 1 ≤ a.val ∧ a.val ≤ 5) ∧ Dg5.lo (Dg5.cl a) (Dg5.cl b) = -1000 ∧ Dg5.up (Dg5.cl a) (Dg5.cl b) = -500) ∨
    ((1 ≤ a.val ∧ a.val ≤ 5) ∧ (1 ≤ b.val ∧ b.val ≤ 5) ∧ Dg5.lo (Dg5.cl a) (Dg5.cl b) = -500 ∧ Dg5.up (Dg5.cl a) (Dg5.cl b) = 608) ∨
    (Dg5.lo (Dg5.cl a) (Dg5.cl b) = -1000 ∧ Dg5.up (Dg5.cl a) (Dg5.cl b) = 608) := by decide +kernel

/-- **Every point has at most four neighbours.** -/
theorem deg_le {x : Conf} (hx : IsMinimizer x) (u : Fin 11) (s : Finset (Fin 11)) (hs : ∀ w ∈ s, Eg x u w) : s.card ≤ 4 := by
  by_contra hc
  obtain ⟨t, hts, ht⟩ := exists_subset_card_eq (show 5 ≤ s.card by omega)
  obtain ⟨σ, hσ⟩ := ext_perm (m := 6) (by norm_num) (Fin.cons u (t.orderEmbOfFin ht)) (Fin.cons_injective_iff.2 ⟨by
    rintro ⟨k, hk⟩
    exact (hs _ (hts (t.orderEmbOfFin_mem ht k))).1 hk.symm, (t.orderEmbOfFin ht).injective⟩)
  have s0 : σ 0 = u := hσ 0
  have s1 : ∀ a : Fin 11, 1 ≤ a.val ∧ a.val ≤ 5 → Eg x u (σ a) := fun a ⟨h1, h2⟩ => by
    have h3 := hσ (Fin.succ ⟨a.val - 1, by omega⟩)
    rw [Fin.cons_succ] at h3
    have h4 : Fin.castLE (by norm_num : 6 ≤ 11) (Fin.succ ⟨a.val - 1, by omega⟩) = a := Fin.ext (by simp; omega)
    rw [h4] at h3
    rw [h3]
    exact hs _ (hts (t.orderEmbOfFin_mem ht _))
  refine Dg5.no (minimizer_perm hx σ) fun a b hab => ?_
  have hne : σ a ≠ σ b := fun e => hab (σ.injective e)
  obtain ⟨g1, g2⟩ := rng hx _ _ hne
  rcases dg5_tab a b hab with ⟨h1, h2, h3⟩ | ⟨h1, h4, h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2, h3] <;> push_cast
  · have : dt (x (σ a)) (x (σ b)) < -1 / 2 := by
      rcases h1 with ⟨rfl, h1⟩ | ⟨rfl, h1⟩
      · rw [s0]; exact (s1 b h1).2
      · rw [s0, dt_comm]; exact (s1 a h1).2
    constructor <;> linarith
  · have : -1 / 2 ≤ dt (x (σ a)) (x (σ b)) := by
      by_contra h
      exact no_tri hx u (σ a) (σ b) (s1 a h1) ⟨hne, not_le.1 h⟩ (s1 b h4)
    constructor <;> linarith
  · constructor <;> linarith

/-- two points with three common neighbours -/
theorem cs3 {x : Conf} (hx : OnSphere x) {u w a b c : Fin 11} (h1 : dt (x a) (x u) < -1 / 2) (h2 : dt (x b) (x u) < -1 / 2) (h3 : dt (x c) (x u) < -1 / 2) (h4 : dt (x a) (x w) < -1 / 2)
    (h5 : dt (x b) (x w) < -1 / 2) (h6 : dt (x c) (x w) < -1 / 2) (h7 : 1000 * dt (x a) (x b) ≤ 420) (h8 : 1000 * dt (x a) (x c) ≤ 420) (h9 : 1000 * dt (x b) (x c) ≤ 420) : -185 ≤ 1000 * dt (x u) (x w) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun k => x a k + x b k + x c k) fun k => x u k + x w k
  have e1 : ∑ k, (x a k + x b k + x c k) * (x u k + x w k) = dt (x a) (x u) + dt (x b) (x u) + dt (x c) (x u) + dt (x a) (x w) + dt (x b) (x w) + dt (x c) (x w) := by
    unfold dt; simp only [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  have e2 : ∑ k, (x a k + x b k + x c k) ^ 2 = dt (x a) (x a) + dt (x b) (x b) + dt (x c) (x c) + 2 * dt (x a) (x b) + 2 * dt (x a) (x c) + 2 * dt (x b) (x c) := by
    unfold dt; simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  have e3 : ∑ k, (x u k + x w k) ^ 2 = dt (x u) (x u) + dt (x w) (x w) + 2 * dt (x u) (x w) := by
    unfold dt; simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  have p3 : 0 ≤ ∑ k, (x u k + x w k) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  rw [e1, e2, e3] at h
  rw [e3] at p3
  rw [dt_self hx, dt_self hx] at p3
  simp only [dt_self hx] at h
  have q1 : 9 ≤ (dt (x a) (x u) + dt (x b) (x u) + dt (x c) (x u) + dt (x a) (x w) + dt (x b) (x w) + dt (x c) (x w)) ^ 2 := by nlinarith
  have q2 : (1 + 1 + 1 + 2 * dt (x a) (x b) + 2 * dt (x a) (x c) + 2 * dt (x b) (x c)) * (1 + 1 + 2 * dt (x u) (x w)) ≤ 552 / 100 * (1 + 1 + 2 * dt (x u) (x w)) :=
    mul_le_mul_of_nonneg_right (by linarith) p3
  linarith

/-- two points with two common neighbours -/
theorem cs2 {x : Conf} (hx : OnSphere x) {u w a b : Fin 11} (h1 : dt (x a) (x u) < -1 / 2) (h2 : dt (x b) (x u) < -1 / 2) (h4 : dt (x a) (x w) < -1 / 2)
    (h5 : dt (x b) (x w) < -1 / 2) (h7 : 1000 * dt (x u) (x w) ≤ 420) : -296 ≤ 1000 * dt (x a) (x b) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun k => x a k + x b k) fun k => x u k + x w k
  have e1 : ∑ k, (x a k + x b k) * (x u k + x w k) = dt (x a) (x u) + dt (x b) (x u) + dt (x a) (x w) + dt (x b) (x w) := by
    unfold dt; simp only [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  have e3 : ∀ u w, ∑ k, (x u k + x w k) ^ 2 = dt (x u) (x u) + dt (x w) (x w) + 2 * dt (x u) (x w) := fun u w => by
    unfold dt; simp only [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
  have p3 : 0 ≤ ∑ k, (x a k + x b k) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  rw [e1, e3, e3] at h
  rw [e3] at p3
  simp only [dt_self hx] at h p3
  have q1 : 4 ≤ (dt (x a) (x u) + dt (x b) (x u) + dt (x a) (x w) + dt (x b) (x w)) ^ 2 := by nlinarith
  have q2 : (1 + 1 + 2 * dt (x a) (x b)) * (1 + 1 + 2 * dt (x u) (x w)) ≤ (1 + 1 + 2 * dt (x a) (x b)) * (284 / 100) := mul_le_mul_of_nonneg_left (by linarith) p3
  linarith

theorem kt_tab : ∀ a b : Fin 11, a ≠ b → ((a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0) ∧ Kt.lo (Kt.cl a) (Kt.cl b) = -185 ∧ Kt.up (Kt.cl a) (Kt.cl b) = 420) ∨
    (((a = 0 ∨ a = 1) ∧ (b = 2 ∨ b = 3 ∨ b = 4) ∨ (b = 0 ∨ b = 1) ∧ (a = 2 ∨ a = 3 ∨ a = 4)) ∧ Kt.lo (Kt.cl a) (Kt.cl b) = -950 ∧ Kt.up (Kt.cl a) (Kt.cl b) = -500) ∨
    ((a = 2 ∨ a = 3 ∨ a = 4) ∧ (b = 2 ∨ b = 3 ∨ b = 4) ∧ Kt.lo (Kt.cl a) (Kt.cl b) = -296 ∧ Kt.up (Kt.cl a) (Kt.cl b) = 420) ∨
    (Kt.lo (Kt.cl a) (Kt.cl b) = -950 ∧ Kt.up (Kt.cl a) (Kt.cl b) = 420) := by decide +kernel

/-- **No two points have three common neighbours.** -/
theorem no_k23 {x : Conf} (hx : IsMinimizer x) (u w : Fin 11) (huw : u ≠ w) (a b c : Fin 11) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (h1 : Eg x a u) (h2 : Eg x b u) (h3 : Eg x c u)
    (h4 : Eg x a w) (h5 : Eg x b w) (h6 : Eg x c w) : False := by
  obtain ⟨σ, hσ⟩ := ext_perm (m := 5) (by norm_num) ![u, w, a, b, c] (by
    have q1 := h1.1; have q2 := h2.1; have q3 := h3.1; have q4 := h4.1; have q5 := h5.1; have q6 := h6.1
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by first | assumption | (apply Ne.symm; assumption)))
  have s0 : σ 0 = u := hσ 0
  have s1 : σ 1 = w := hσ 1
  have s2 : σ 2 = a := hσ 2
  have s3 : σ 3 = b := hσ 3
  have s4 : σ 4 = c := hσ 4
  have r := rng hx
  have e1 : ∀ i j : Fin 11, (i = 0 ∨ i = 1) → (j = 2 ∨ j = 3 ∨ j = 4) → dt (x (σ j)) (x (σ i)) < -1 / 2 := fun i j hi hj => by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> simp only [s0, s1, s2, s3, s4]
    exacts [h1.2, h2.2, h3.2, h4.2, h5.2, h6.2]
  have e2 : ∀ i j : Fin 11, i ≠ j → -296 ≤ 1000 * dt (x (σ i)) (x (σ j)) ∨ ¬((i = 2 ∨ i = 3 ∨ i = 4) ∧ (j = 2 ∨ j = 3 ∨ j = 4)) := fun i j hij => by
    by_cases h : (i = 2 ∨ i = 3 ∨ i = 4) ∧ (j = 2 ∨ j = 3 ∨ j = 4)
    · left
      exact cs2 hx.1 (e1 0 i (Or.inl rfl) h.1) (e1 0 j (Or.inl rfl) h.2) (e1 1 i (Or.inr rfl) h.1) (e1 1 j (Or.inr rfl) h.2) (by rw [s0, s1]; exact (r u w huw).2)
    · exact Or.inr h
  have e3 : -185 ≤ 1000 * dt (x u) (x w) := cs3 hx.1 h1.2 h2.2 h3.2 h4.2 h5.2 h6.2 (r a b hab).2 (r a c hac).2 (r b c hbc).2
  refine Kt.no (minimizer_perm hx σ) fun i j hij => ?_
  have hne : σ i ≠ σ j := fun e => hij (σ.injective e)
  obtain ⟨g1, g2⟩ := r _ _ hne
  rcases kt_tab i j hij with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p4, p2, p3⟩ | ⟨p2, p3⟩ <;> rw [p2, p3] <;> push_cast
  · have : -185 ≤ 1000 * dt (x (σ i)) (x (σ j)) := by
      rcases p1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [s0, s1]; exact e3
      · rw [s0, s1, dt_comm]; exact e3
    exact ⟨this, g2⟩
  · have : dt (x (σ i)) (x (σ j)) < -1 / 2 := by
      rcases p1 with ⟨p1, p4⟩ | ⟨p1, p4⟩
      · rw [dt_comm]; exact e1 i j p1 p4
      · exact e1 j i p1 p4
    constructor <;> linarith
  · exact ⟨(e2 i j hij).resolve_right fun h => h ⟨p1, p4⟩, g2⟩
  · exact ⟨g1, g2⟩

/-- **Every minimizer has the type `Typ`.** -/
theorem typ {x : Conf} (hx : IsMinimizer x) : Typ x where
  lo i j h := by have := (rng hx i j h).1; linarith
  hi i j h := by have := (rng hx i j h).2; linarith
  gr := {
    symm := fun _ _ h => eg_symm h
    irr := fun _ h => h.1 rfl
    tri := no_tri hx
    cod := no_k23 hx
    deg4 := deg_le hx
    deg1 := deg_pos hx }

end HE.N11.Ty
