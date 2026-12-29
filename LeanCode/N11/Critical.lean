module

public import N11.Exist
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# A minimizer of the harmonic energy is critical: the balance equations

For every number `N` of points. Let `x` be a minimizer (`IsMinimizer`), `dt u v = ∑ k, u k * v k`. If the point `x i` moves on the
great circle `cos θ x_i + sin θ v` with a unit vector `v ⊥ x_i`, then the energy has a minimum at `θ = 0`, and its derivative there is
`2 ∑_{j ≠ i} <v, x_j> / |x_i - x_j|⁴`. Hence

* `critical_of_isMinimizer`: `HE.Critical x`, the form of the statement;
* `balance`: `∑_{j ≠ i} (1 - t_ij)⁻² (t_jk - t_ij t_ik) = 0` for all `i, k`, the form of the certificates.
-/

@[expose] public section

namespace HE

open Finset

variable {N : ℕ}

/-- The inner product of two points given by coordinates. -/
def dt (u v : Fin 4 → ℝ) : ℝ := ∑ k, u k * v k

theorem dt_comm (u v : Fin 4 → ℝ) : dt u v = dt v u := sum_congr rfl fun _ _ => mul_comm _ _

theorem dt_self {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) (i : Fin N) : dt (x i) (x i) = 1 := by
  rw [← hx i]
  exact sum_congr rfl fun k _ => by ring

theorem sq_dist_eq {u v : Fin 4 → ℝ} (hu : dt u u = 1) (hv : dt v v = 1) :
    ∑ k, (u k - v k) ^ 2 = 2 - 2 * dt u v := by
  have h : ∑ k, (u k - v k) ^ 2 = dt u u + dt v v - 2 * dt u v := by
    unfold dt
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [h, hu, hv]
  ring

/-- Distinct points of the sphere have an inner product less than one. -/
theorem dt_lt_one {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) (hi : Function.Injective x) {i j : Fin N} (h : i ≠ j) :
    dt (x i) (x j) < 1 := by
  have h1 := sum_sq_sub_pos hi h
  rw [sq_dist_eq (dt_self hx i) (dt_self hx j)] at h1
  linarith

/-- The energy as a sum over ordered pairs, for a function of pairs that is symmetric. -/
theorem two_mul_sum_lt (F : Fin N → Fin N → ℝ) (h : ∀ i j, F i j = F j i) :
    2 * ∑ i, ∑ j with i < j, F i j = ∑ i, ∑ j with j ≠ i, F i j := by
  have h1 : ∑ i, ∑ j with j ≠ i, F i j = ∑ i, ∑ j with i < j, F i j + ∑ i, ∑ j with j < i, F i j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_union]
    · refine sum_congr ?_ fun _ _ => rfl
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro hj
        rcases lt_or_gt_of_ne hj with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact ne_of_gt h
        · exact ne_of_lt h
    · rw [disjoint_filter]
      exact fun j _ h1 h2 => absurd h1 (not_lt.mpr h2.le)
  have h2 : ∑ i, ∑ j with j < i, F i j = ∑ i, ∑ j with i < j, F i j := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h j i]
  rw [h1, h2]
  ring

/-- The part of the energy that belongs to one point: `energy y = R + ∑_{j ≠ i} 1 / |y_i - y_j|²`, where `R` does not depend on the point `i`. -/
theorem energy_split (i : Fin N) : ∃ R : (Fin N → Fin 4 → ℝ) → ℝ,
    (∀ y v, R (Function.update y i v) = R y) ∧
      ∀ y, energy y = R y + ∑ j with j ≠ i, 1 / ∑ k, (y i k - y j k) ^ 2 := by
  refine ⟨fun y => ∑ a with a ≠ i, ∑ b with a < b ∧ b ≠ i, 1 / ∑ k, (y a k - y b k) ^ 2, ?_, ?_⟩
  · intro y v
    refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
    rw [Function.update_of_ne (mem_filter.mp ha).2, Function.update_of_ne (mem_filter.mp hb).2.2]
  · intro y
    obtain ⟨F, hF⟩ : ∃ F : Fin N → Fin N → ℝ, F = fun a b => 1 / ∑ k, (y a k - y b k) ^ 2 := ⟨_, rfl⟩
    have hs : ∀ a b, F a b = F b a := by
      intro a b
      rw [hF]
      show 1 / ∑ k, (y a k - y b k) ^ 2 = 1 / ∑ k, (y b k - y a k) ^ 2
      rw [sum_sq_sub_comm]
    have e1 : energy y = ∑ a, ∑ b with a < b, F a b := by rw [hF]; rfl
    have e2 : ∑ a with a ≠ i, ∑ b with a < b ∧ b ≠ i, 1 / ∑ k, (y a k - y b k) ^ 2
        = ∑ a with a ≠ i, ∑ b with a < b ∧ b ≠ i, F a b := by rw [hF]
    have e3 : ∑ j with j ≠ i, 1 / ∑ k, (y i k - y j k) ^ 2 = ∑ j with j ≠ i, F i j := by rw [hF]
    beta_reduce
    rw [e1, e2, e3, ← add_sum_erase univ (fun a => ∑ b with a < b, F a b) (mem_univ i)]
    have e4 : ∑ a ∈ univ.erase i, ∑ b with a < b, F a b
        = ∑ a with a ≠ i, (∑ b with a < b ∧ b ≠ i, F a b + if a < i then F a i else 0) := by
      refine sum_congr (by ext a; simp) fun a _ => ?_
      by_cases h : a < i
      · rw [if_pos h, ← add_sum_erase _ _ (mem_filter.mpr ⟨mem_univ i, h⟩), add_comm]
        congr 1
        refine sum_congr ?_ fun _ _ => rfl
        ext b
        simp only [mem_erase, mem_filter, mem_univ, true_and]
        exact and_comm
      · rw [if_neg h, add_zero]
        refine sum_congr ?_ fun _ _ => rfl
        ext b
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun hb => ⟨hb, fun hbi => h (hbi ▸ hb)⟩, fun hb => hb.1⟩
    rw [e4, sum_add_distrib, ← sum_filter, filter_filter]
    have e5 : ∑ a with a ≠ i ∧ a < i, F a i = ∑ a with a < i, F i a := by
      refine sum_congr ?_ fun a _ => hs a i
      ext a
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨ne_of_lt h, h⟩⟩
    have e6 : ∑ j with j ≠ i, F i j = ∑ b with i < b, F i b + ∑ a with a < i, F i a := by
      rw [← sum_union]
      · refine sum_congr ?_ fun _ _ => rfl
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_union]
        constructor
        · intro hj
          rcases lt_or_gt_of_ne hj with h | h
          · exact Or.inr h
          · exact Or.inl h
        · rintro (h | h)
          · exact ne_of_gt h
          · exact ne_of_lt h
      · rw [disjoint_filter]
        exact fun j _ h1 h2 => absurd h1 (not_lt.mpr h2.le)
    rw [e5, e6]
    ring

/-- **First variation.** For a minimizer `x`, a point `i` and a unit vector `v ⊥ x_i`: `∑_{j ≠ i} <v, x_j> / |x_i - x_j|⁴ = 0`. -/
theorem first_variation {x : Fin N → Fin 4 → ℝ} (h : IsMinimizer x) (i : Fin N) {v : Fin 4 → ℝ}
    (hv : dt v v = 1) (hvx : dt v (x i) = 0) :
    ∑ j with j ≠ i, 1 / (2 - 2 * dt (x i) (x j)) ^ 2 * dt v (x j) = 0 := by
  obtain ⟨hs, hinj, hmin⟩ := h
  obtain ⟨R, hR1, hR2⟩ := energy_split (N := N) i
  obtain ⟨w, hw⟩ : ∃ w : ℝ → Fin 4 → ℝ, w = fun θ k => Real.cos θ * x i k + Real.sin θ * v k := ⟨_, rfl⟩
  have hwd : ∀ θ u, dt (w θ) u = Real.cos θ * dt (x i) u + Real.sin θ * dt v u := by
    intro θ u
    rw [hw]
    unfold dt
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  have hww : ∀ θ, dt (w θ) (w θ) = 1 := by
    intro θ
    rw [hwd, dt_comm (x i), dt_comm v, hwd, hwd, dt_self hs, hv, hvx, dt_comm (x i) v, hvx]
    have := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hw0 : w 0 = x i := by
    rw [hw]
    funext k
    simp
  -- the function of the angle
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun θ => ∑ j with j ≠ i, 1 / (2 - 2 * dt (w θ) (x j)) := ⟨_, rfl⟩
  have hcont : ∀ j, j ≠ i → ∀ᶠ θ in nhds (0 : ℝ), dt (w θ) (x j) < 1 := by
    intro j hj
    have hc : Continuous fun θ => dt (w θ) (x j) := by
      have e : (fun θ => dt (w θ) (x j)) = fun θ => Real.cos θ * dt (x i) (x j) + Real.sin θ * dt v (x j) :=
        funext fun θ => hwd θ (x j)
      rw [e]
      fun_prop
    refine hc.continuousAt.eventually_lt continuousAt_const ?_
    rw [hw0]
    exact dt_lt_one hs hinj hj.symm
  have hlt : ∀ᶠ θ in nhds (0 : ℝ), ∀ j, j ≠ i → dt (w θ) (x j) < 1 := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : j = i
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hcont j hj).mono fun _ h _ => h
  have hloc : IsLocalMin g 0 := by
    refine hlt.mono fun θ hθ => ?_
    have hsy : OnSphere (Function.update x i (w θ)) := by
      intro a
      by_cases ha : a = i
      · subst ha
        rw [Function.update_self]
        have := hww θ
        rw [← this]
        exact sum_congr rfl fun k _ => by ring
      · rw [Function.update_of_ne ha]
        exact hs a
    have hne : ∀ j, j ≠ i → w θ ≠ x j := by
      intro j hj he
      have h1 := hθ j hj
      rw [he, dt_self hs] at h1
      exact lt_irrefl _ h1
    have hiy : Function.Injective (Function.update x i (w θ)) := by
      intro a b hab
      by_cases ha : a = i
      · by_cases hb : b = i
        · rw [ha, hb]
        · rw [ha, Function.update_self, Function.update_of_ne hb] at hab
          exact absurd hab (hne b hb)
      · by_cases hb : b = i
        · rw [hb, Function.update_self, Function.update_of_ne ha] at hab
          exact absurd hab.symm (hne a ha)
        · rw [Function.update_of_ne ha, Function.update_of_ne hb] at hab
          exact hinj hab
    have h1 := hmin _ hsy hiy
    have h2 := hR2 x
    have h3 := hR2 (Function.update x i (w θ))
    rw [hR1] at h3
    have e1 : ∑ j with j ≠ i, 1 / ∑ k, (x i k - x j k) ^ 2 = g 0 := by
      rw [hg]
      refine sum_congr rfl fun j _ => ?_
      rw [sq_dist_eq (dt_self hs i) (dt_self hs j), hw0]
    have e2 : ∑ j with j ≠ i, 1 / ∑ k, (Function.update x i (w θ) i k - Function.update x i (w θ) j k) ^ 2 = g θ := by
      rw [hg]
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_self, Function.update_of_ne (mem_filter.mp hj).2, sq_dist_eq (hww θ) (dt_self hs j)]
    rw [e1] at h2
    rw [e2] at h3
    show g 0 ≤ g θ
    linarith
  -- its derivative
  have hder : HasDerivAt g (∑ j with j ≠ i, 2 * dt v (x j) / (2 - 2 * dt (x i) (x j)) ^ 2) 0 := by
    rw [hg]
    refine HasDerivAt.fun_sum fun j hj => ?_
    have hji := (mem_filter.mp hj).2
    have hpos : 2 - 2 * dt (w 0) (x j) ≠ 0 := by
      rw [hw0]
      have := dt_lt_one hs hinj (Ne.symm hji)
      exact ne_of_gt (by linarith)
    have h1 : HasDerivAt (fun θ => 2 - 2 * dt (w θ) (x j)) (-(2 * dt v (x j))) 0 := by
      have e : (fun θ => 2 - 2 * dt (w θ) (x j))
          = fun θ => 2 - 2 * (Real.cos θ * dt (x i) (x j) + Real.sin θ * dt v (x j)) := funext fun θ => by rw [hwd]
      rw [e]
      have h2 := (((Real.hasDerivAt_cos 0).mul_const (dt (x i) (x j))).add
        ((Real.hasDerivAt_sin 0).mul_const (dt v (x j)))).const_mul (2 : ℝ)
      have h3 := h2.const_sub 2
      exact h3.congr_deriv (by simp)
    have h4 := h1.inv hpos
    have e : (fun θ => 1 / (2 - 2 * dt (w θ) (x j))) = (fun θ => 2 - 2 * dt (w θ) (x j))⁻¹ := by
      funext θ
      simp [one_div]
    rw [e]
    refine h4.congr_deriv ?_
    rw [hw0]
    ring
  have h0 := hloc.hasDerivAt_eq_zero hder
  have e : ∑ j with j ≠ i, 2 * dt v (x j) / (2 - 2 * dt (x i) (x j)) ^ 2
      = 2 * ∑ j with j ≠ i, 1 / (2 - 2 * dt (x i) (x j)) ^ 2 * dt v (x j) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e] at h0
  linarith

/-- The same for every vector `v ⊥ x_i`. -/
theorem first_variation' {x : Fin N → Fin 4 → ℝ} (h : IsMinimizer x) (i : Fin N) {v : Fin 4 → ℝ}
    (hvx : dt v (x i) = 0) :
    ∑ j with j ≠ i, 1 / (2 - 2 * dt (x i) (x j)) ^ 2 * dt v (x j) = 0 := by
  have hnn : 0 ≤ dt v v := sum_nonneg fun k _ => mul_self_nonneg _
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · have hz : ∀ k, v k = 0 := by
      intro k
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (v k))).mp h0.symm k (mem_univ k)
      exact mul_self_eq_zero.mp h1
    refine sum_eq_zero fun j _ => ?_
    have : dt v (x j) = 0 := sum_eq_zero fun k _ => by rw [hz k, zero_mul]
    rw [this, mul_zero]
  · obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (dt v v) := ⟨_, rfl⟩
    have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr hpos
    have hr2 : r * r = dt v v := by rw [hr]; exact Real.mul_self_sqrt hnn
    have hsc : ∀ u, dt (fun k => r⁻¹ * v k) u = r⁻¹ * dt v u := by
      intro u
      unfold dt
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    have h1 : dt (fun k => r⁻¹ * v k) (fun k => r⁻¹ * v k) = 1 := by
      rw [hsc, dt_comm, hsc, ← hr2]
      field_simp
    have h2 := first_variation h i h1 (by rw [hsc, hvx, mul_zero])
    have e : ∑ j with j ≠ i, 1 / (2 - 2 * dt (x i) (x j)) ^ 2 * dt (fun k => r⁻¹ * v k) (x j)
        = r⁻¹ * ∑ j with j ≠ i, 1 / (2 - 2 * dt (x i) (x j)) ^ 2 * dt v (x j) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [hsc]; ring
    rw [e] at h2
    exact (mul_eq_zero.mp h2).resolve_left (inv_ne_zero hr0.ne')

theorem dt_sub_smul (a b c : Fin 4 → ℝ) (s : ℝ) : dt (fun k => a k - s * b k) c = dt a c - s * dt b c := by
  unfold dt
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ => by ring

/-- **The balance equations** of a minimizer, in the form of the certificates. -/
theorem balance {x : Fin N → Fin 4 → ℝ} (h : IsMinimizer x) (i k : Fin N) :
    ∑ j with j ≠ i, (1 / (1 - dt (x i) (x j))) ^ 2 * (dt (x j) (x k) - dt (x i) (x j) * dt (x i) (x k)) = 0 := by
  have h1 := first_variation' h i (v := fun l => x k l - dt (x i) (x k) * x i l)
    (by rw [dt_sub_smul, dt_self h.1, dt_comm (x k)]; ring)
  have e : ∑ j with j ≠ i, 1 / (2 - 2 * dt (x i) (x j)) ^ 2 * dt (fun l => x k l - dt (x i) (x k) * x i l) (x j)
      = 1 / 4 * ∑ j with j ≠ i, (1 / (1 - dt (x i) (x j))) ^ 2 * (dt (x j) (x k) - dt (x i) (x j) * dt (x i) (x k)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hne : 1 - dt (x i) (x j) ≠ 0 := by
      have := dt_lt_one h.1 h.2.1 (Ne.symm (mem_filter.mp hj).2)
      exact ne_of_gt (by linarith)
    rw [dt_sub_smul, dt_comm (x k) (x j)]
    have e2 : 2 - 2 * dt (x i) (x j) = 2 * (1 - dt (x i) (x j)) := by ring
    rw [e2]
    field_simp
    ring
  rw [e] at h1
  linarith

/-- **A minimizer is critical**, in the form of the statement. -/
theorem critical_of_isMinimizer {x : Fin N → Fin 4 → ℝ} (h : IsMinimizer x) : Critical x := by
  intro i
  obtain ⟨F, hF⟩ : ∃ F : Fin 4 → ℝ, F = fun l => ∑ j with j ≠ i, 1 / (2 - 2 * dt (x i) (x j)) ^ 2 * x j l := ⟨_, rfl⟩
  have hFd : ∀ u, dt u F = ∑ j with j ≠ i, 1 / (2 - 2 * dt (x i) (x j)) ^ 2 * dt u (x j) := by
    intro u
    rw [hF]
    unfold dt
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
  obtain ⟨u, hu⟩ : ∃ u : Fin 4 → ℝ, u = fun l => F l - dt F (x i) * x i l := ⟨_, rfl⟩
  have hux : dt u (x i) = 0 := by rw [hu, dt_sub_smul, dt_self h.1]; ring
  have huF : dt u F = 0 := by rw [hFd]; exact first_variation' h i hux
  have huu : dt u u = 0 := by
    have e : dt u u = dt F u - dt F (x i) * dt (x i) u := by
      have h5 := dt_sub_smul F (x i) u (dt F (x i))
      rw [← hu] at h5
      exact h5
    rw [e, dt_comm F, huF, dt_comm (x i), hux]
    ring
  refine ⟨dt F (x i), fun l => ?_⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (u k))).mp huu l (mem_univ l)
  have h2 : u l = 0 := mul_self_eq_zero.mp h1
  rw [hu] at h2
  have h3 : F l = dt F (x i) * x i l := sub_eq_zero.mp h2
  rw [← h3, hF]
  exact sum_congr rfl fun j _ => by rw [sq_dist_eq (dt_self h.1 i) (dt_self h.1 j)]

end HE
