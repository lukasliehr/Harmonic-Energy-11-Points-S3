module

public import N11.Critical
public import CAP.Wsos.TypedSum

/-!
# Rooted forms on the three-sphere, and the labelled three-point bound with balance multipliers

For a configuration `x` and a root `i` let `yy x i j k = t_jk - t_ij t_ik`, the inner product of the projections of `x_j` and `x_k`
to `x_i^⊥`, a space of dimension three. Four kinds of rooted forms have a nonnegative sum over all pairs `(j, k)`:

* `rootA_nonneg`: `u_j u_k` (degree 0);
* `rootC_nonneg`: `u_j u_k yy_jk` (degree 1);
* `rootD_nonneg`: `u_j u_k (3 yy_jk² - yy_jj yy_kk)` (degree 2, the second Legendre polynomial);
* `rootB_sum`: for a minimizer the form with the multipliers `m_ik` of the balance equations has the sum zero.

So the balance equations need no theorem of their own: their multipliers are one more rooted form. `labelled_bound` is the theorem that
turns such forms, an inequality for every triple and an inequality for every pair into a lower bound of the energy. Both the labelled and
the typed three-point bounds are instances: classes and types enter only through the choice of the functions.
-/

@[expose] public section

namespace HE

open Finset CAP.ThreePoint

variable {N : ℕ}

/-! ## Projections -/

/-- The inner product of the projections of `x j` and `x k` to the orthogonal complement of `x i`. -/
def yy (x : Fin N → Fin 4 → ℝ) (i j k : Fin N) : ℝ := dt (x j) (x k) - dt (x i) (x j) * dt (x i) (x k)

theorem yy_comm (x : Fin N → Fin 4 → ℝ) (i j k : Fin N) : yy x i j k = yy x i k j := by
  unfold yy
  rw [dt_comm (x j) (x k), mul_comm]

theorem dt_sub_mul (u v w : Fin 4 → ℝ) (p : ℝ) : ∑ a, u a * (v a - p * w a) = dt u v - p * dt u w := by
  unfold dt
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun a _ => by ring

/-- The projection of `x j` to the orthogonal complement of `x i`. -/
def pr (x : Fin N → Fin 4 → ℝ) (i j : Fin N) (a : Fin 4) : ℝ := x j a - dt (x i) (x j) * x i a

theorem pr_root {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) (i j : Fin N) : ∑ a, x i a * pr x i j a = 0 := by
  unfold pr
  rw [dt_sub_mul, dt_self hx]
  ring

theorem yy_pr {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) (i j k : Fin N) : yy x i j k = ∑ a, pr x i j a * pr x i k a := by
  have e : ∑ a, pr x i j a * pr x i k a = ∑ a, x j a * pr x i k a - dt (x i) (x j) * ∑ a, x i a * pr x i k a := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by unfold pr; ring
  have e2 : ∑ a, x j a * pr x i k a = dt (x j) (x k) - dt (x i) (x k) * dt (x j) (x i) := dt_sub_mul _ _ _ _
  rw [e, pr_root hx, e2, dt_comm (x j) (x i)]
  unfold yy
  ring

theorem yy_root {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) (i k : Fin N) : yy x i i k = 0 := by
  unfold yy
  rw [dt_self hx]
  ring

/-! ## The rooted forms -/

theorem rootA_nonneg (u : Fin N → ℝ) : 0 ≤ ∑ j, ∑ k, u j * u k := by
  rw [← sum_mul_sum]
  exact mul_self_nonneg _

/-- A sum of products of coordinates is nonnegative. -/
theorem coord_nonneg {ι : Type*} (s : Finset ι) (f : ι → Fin N → ℝ) : 0 ≤ ∑ j, ∑ k, ∑ a ∈ s, f a j * f a k := by
  have e : ∑ j, ∑ k, ∑ a ∈ s, f a j * f a k = ∑ a ∈ s, (∑ j, f a j) * ∑ k, f a k := by
    simp only [sum_mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
  rw [e]
  exact sum_nonneg fun a _ => mul_self_nonneg _

theorem rootC_nonneg {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) (i : Fin N) (u : Fin N → ℝ) :
    0 ≤ ∑ j, ∑ k, u j * u k * yy x i j k := by
  have h := coord_nonneg (univ : Finset (Fin 4)) fun a j => u j * pr x i j a
  refine h.trans_eq (sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_)
  rw [yy_pr hx, mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-- The scalar product of the trace-free parts of `u ⊗ u` and `v ⊗ v`. -/
theorem trace_free (u v x : Fin 4 → ℝ) (α β : ℝ) :
    ∑ a, ∑ b, (u a * u b - α * ((if a = b then 1 else 0) - x a * x b)) * (v a * v b - β * ((if a = b then 1 else 0) - x a * x b))
      = (∑ a, u a * v a) ^ 2 - β * (∑ a, u a * u a - (∑ a, x a * u a) ^ 2) - α * (∑ a, v a * v a - (∑ a, x a * v a) ^ 2)
        + α * β * (4 - 2 * (∑ a, x a * x a) + (∑ a, x a * x a) ^ 2) := by
  simp only [Fin.sum_univ_four, Fin.isValue]
  norm_num [Fin.ext_iff]
  ring

/-- The trace-free part of the square of the projection of `x j`. -/
noncomputable def tf (x : Fin N → Fin 4 → ℝ) (i j : Fin N) (c : Fin 4 × Fin 4) : ℝ :=
  pr x i j c.1 * pr x i j c.2 - yy x i j j / 3 * ((if c.1 = c.2 then 1 else 0) - x i c.1 * x i c.2)

theorem tf_mul {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) (i j k : Fin N) :
    3 * ∑ c, tf x i j c * tf x i k c = 3 * yy x i j k ^ 2 - yy x i j j * yy x i k k := by
  have h := trace_free (pr x i j) (pr x i k) (x i) (yy x i j j / 3) (yy x i k k / 3)
  rw [pr_root hx, pr_root hx, ← yy_pr hx, ← yy_pr hx, ← yy_pr hx, show ∑ a, x i a * x i a = 1 from dt_self hx i] at h
  rw [Fintype.sum_prod_type]
  unfold tf
  simp only
  rw [h]
  ring

theorem rootD_nonneg {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) (i : Fin N) (u : Fin N → ℝ) :
    0 ≤ ∑ j, ∑ k, u j * u k * (3 * yy x i j k ^ 2 - yy x i j j * yy x i k k) := by
  have h := mul_nonneg zero_le_three (coord_nonneg (univ : Finset (Fin 4 × Fin 4)) fun c j => u j * tf x i j c)
  refine h.trans_eq ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← tf_mul hx]
  simp only [mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-- `p_ij = 1 / (1 - t_ij)`, twice the energy of a pair. -/
noncomputable def pp (x : Fin N → Fin 4 → ℝ) (i j : Fin N) : ℝ := 1 / (1 - dt (x i) (x j))

theorem pp_comm (x : Fin N → Fin 4 → ℝ) (i j : Fin N) : pp x i j = pp x j i := by
  unfold pp
  rw [dt_comm]

/-- The rooted form of the multipliers `m k` of the balance equations at the root `i`. -/
noncomputable def balF (x : Fin N → Fin 4 → ℝ) (i : Fin N) (m : Fin N → ℝ) (j k : Fin N) : ℝ :=
  if j = i ∨ k = i then 0 else (m k * pp x i j ^ 2 + m j * pp x i k ^ 2) * yy x i j k

theorem balF_comm (x : Fin N → Fin 4 → ℝ) (i : Fin N) (m : Fin N → ℝ) (j k : Fin N) : balF x i m j k = balF x i m k j := by
  unfold balF
  rw [yy_comm x i j k]
  by_cases h : j = i ∨ k = i
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun h' => h h'.symm]
    ring

/-- **The balance equations as a rooted form.** -/
theorem rootB_sum {x : Fin N → Fin 4 → ℝ} (h : IsMinimizer x) (i : Fin N) (m : Fin N → ℝ) :
    ∑ j, ∑ k, balF x i m j k = 0 := by
  have hb : ∀ k, ∑ j, (if j = i then 0 else pp x i j ^ 2 * yy x i j k) = 0 := by
    intro k
    have h0 := balance h i k
    rw [sum_filter] at h0
    refine Eq.trans (sum_congr rfl fun j _ => ?_) h0
    by_cases hj : j = i
    · rw [if_pos hj, if_neg (not_not.mpr hj)]
    · rw [if_neg hj, if_pos hj]
      rfl
  have h1 : ∑ j, ∑ k, (if j = i ∨ k = i then 0 else m k * pp x i j ^ 2 * yy x i j k) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : k = i
    · exact sum_eq_zero fun j _ => if_pos (Or.inr hk)
    · have e : ∑ j, (if j = i ∨ k = i then 0 else m k * pp x i j ^ 2 * yy x i j k)
          = m k * ∑ j, (if j = i then 0 else pp x i j ^ 2 * yy x i j k) := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j = i
        · rw [if_pos (Or.inl hj), if_pos hj, mul_zero]
        · rw [if_neg (by tauto), if_neg hj, mul_assoc]
      rw [e, hb, mul_zero]
  have h2 : ∑ j, ∑ k, (if j = i ∨ k = i then 0 else m j * pp x i k ^ 2 * yy x i j k) = 0 := by
    refine Eq.trans ?_ h1
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [yy_comm x i k j]
    exact if_congr (or_comm) rfl rfl
  have e : ∀ j k, balF x i m j k = (if j = i ∨ k = i then 0 else m k * pp x i j ^ 2 * yy x i j k)
      + (if j = i ∨ k = i then 0 else m j * pp x i k ^ 2 * yy x i j k) := by
    intro j k
    unfold balF
    split_ifs <;> ring
  simp only [e, sum_add_distrib]
  rw [h1, h2, add_zero]

/-! ## The bound -/

/-- The energy in terms of the inner products. -/
theorem energy_eq_pp {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) : energy x = ∑ i, ∑ j with i < j, pp x i j / 2 := by
  unfold energy pp
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sq_dist_eq (dt_self hx i) (dt_self hx j), show 2 - 2 * dt (x i) (x j) = 2 * (1 - dt (x i) (x j)) by ring, div_div, mul_comm]

/-- **The labelled three-point bound.** Let `S i j k` be the values of rooted forms with a nonnegative sum for every root, symmetric in
`j, k`, let `Pp i j k` be the share of the pair `i, j` in the triple with the third point `k`, symmetric in `i, j`, and let `c i j` be numbers. If
the inequality `htri` holds for every triple `i < j < k` and the inequality `hpair` for every pair, then the energy is at least
`∑ i < j, c i j - ∑ i, S i i i`. -/
theorem labelled_bound {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) (S Pp : Fin N → Fin N → Fin N → ℝ) (c : Fin N → Fin N → ℝ)
    (hS : ∀ i, 0 ≤ ∑ j, ∑ k, S i j k) (hSs : ∀ i j k, S i j k = S i k j) (hPs : ∀ i j k, Pp i j k = Pp j i k)
    (htri : ∀ i j k, i < j → j < k → 2 * (S i j k + S j i k + S k i j) ≤ Pp i j k + Pp i k j + Pp j k i)
    (hpair : ∀ i j, i < j → c i j + (∑ k, if i ≠ k ∧ j ≠ k then Pp i j k else 0)
      + (S i j j + 2 * S i i j + S j i i + 2 * S j j i) ≤ pp x i j / 2) :
    ∑ i, ∑ j with i < j, c i j - ∑ i, S i i i ≤ energy x := by
  obtain ⟨H, hH⟩ : ∃ H : Fin N → Fin N → ℝ, H = fun i j => (∑ k, if i ≠ k ∧ j ≠ k then Pp i j k else 0)
      + (S i j j + 2 * S i i j + S j i i + 2 * S j j i) := ⟨_, rfl⟩
  have hHs : ∀ i j, H i j = H j i := by
    intro i j
    rw [hH]
    have e : (∑ k, if i ≠ k ∧ j ≠ k then Pp i j k else 0) = ∑ k, if j ≠ k ∧ i ≠ k then Pp j i k else 0 :=
      sum_congr rfl fun k _ => by rw [hPs i j k]; exact if_congr and_comm rfl rfl
    simp only [e]
    ring
  have h1 := CAP.Wsos.typed_sum S Pp (fun _ _ _ => 0) H hS (fun i j _ => by
      rw [hH]
      simp only
      rw [hSs i j i, hSs j i j]
      ring) (by
    intro i j k ⟨hij, hik, hjk⟩
    have key : ∀ i j k, i < j → j < k → 0 ≤ Pp i j k + Pp i k j + Pp j k i - 2 * (S i j k + S j i k + S k i j) :=
      fun i j k h1 h2 => by linarith [htri i j k h1 h2]
    rcases lt_or_gt_of_ne hij with a | a <;> rcases lt_or_gt_of_ne hik with b | b <;> rcases lt_or_gt_of_ne hjk with d | d
    · exact key i j k a d
    · linarith [key i k j b d, hSs i j k, hSs j i k, hSs k i j, hPs i j k, hPs i k j, hPs j k i]
    · exact absurd (a.trans d) (not_lt.mpr b.le)
    · linarith [key k i j b a, hSs i j k, hSs j i k, hSs k i j, hPs i j k, hPs i k j, hPs j k i]
    · linarith [key j i k a b, hSs i j k, hSs j i k, hSs k i j, hPs i j k, hPs i k j, hPs j k i]
    · exact absurd (d.trans a) (not_lt.mpr b.le)
    · linarith [key j k i d b, hSs i j k, hSs j i k, hSs k i j, hPs i j k, hPs i k j, hPs j k i]
    · linarith [key k j i d a, hSs i j k, hSs j i k, hSs k i j, hPs i j k, hPs i k j, hPs j k i])
  have h2 : CAP.Wsos.dsum3 (fun _ _ _ : Fin N => (0 : ℝ)) = 0 := by simp [CAP.Wsos.dsum3, sum3]
  have h3 : (∑ i, ∑ j, if i ≠ j then H i j else 0) = 2 * ∑ i, ∑ j with i < j, H i j := by
    rw [two_mul_sum_lt H hHs]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter]
    exact sum_congr rfl fun j _ => if_congr ne_comm rfl rfl
  have h4 : ∑ i, ∑ j with i < j, (c i j + H i j) ≤ energy x := by
    rw [energy_eq_pp hx]
    refine sum_le_sum fun i _ => sum_le_sum fun j hj => ?_
    have := hpair i j (mem_filter.mp hj).2
    rw [hH]
    simp only
    linarith
  simp only [sum_add_distrib] at h4
  rw [h2, h3] at h1
  linarith

end HE
