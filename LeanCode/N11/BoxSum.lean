import N11.Rooted

/-!
# The labelled bound with constants of the triples and a scale

`labelled_scaled`: as `labelled_bound`, with a constant `K i j k` for every triple `i < j < k` and all numbers multiplied by `s`.
`pairs_fin`, `trips_fin`: the sums over pairs and triples as sums over natural numbers, in the order of the kernel functions.
-/

namespace HE

open Finset CAP.ThreePoint CAP.Wsos

section
variable {N : ℕ}

/-- `K` on the increasing triples -/
noncomputable def inc (K : Fin N → Fin N → Fin N → ℝ) (i j k : Fin N) : ℝ := if i < j ∧ j < k then K i j k else 0

/-- the symmetric function that agrees with `K` on the increasing triples -/
noncomputable def symK (K : Fin N → Fin N → Fin N → ℝ) (i j k : Fin N) : ℝ :=
  inc K i j k + inc K i k j + (inc K j i k + inc K j k i) + (inc K k i j + inc K k j i)

theorem symK_inc (K : Fin N → Fin N → Fin N → ℝ) {i j k : Fin N} (h1 : i < j) (h2 : j < k) : symK K i j k = K i j k := by
  unfold symK inc
  rw [if_pos ⟨h1, h2⟩, if_neg fun h => absurd h.2 h2.asymm, if_neg fun h => absurd h.1 h1.asymm, if_neg fun h => absurd h.2 (h1.trans h2).asymm,
    if_neg fun h => absurd h.1 (h1.trans h2).asymm, if_neg fun h => absurd h.1 h2.asymm]
  ring

theorem dsum3_symK (K : Fin N → Fin N → Fin N → ℝ) : dsum3 (symK K) = 6 * ∑ i, ∑ j, ∑ k, inc K i j k := by
  have e : dsum3 (symK K) = 6 * dsum3 (inc K) := by
    unfold symK
    rw [dsum3_add (fun i j k => inc K i j k + inc K i k j + (inc K j i k + inc K j k i)) fun i j k => inc K k i j + inc K k j i,
      dsum3_add (fun i j k => inc K i j k + inc K i k j) fun i j k => inc K j i k + inc K j k i, dsum3_add (fun i j k => inc K i j k) fun i j k => inc K i k j,
      dsum3_add (fun i j k => inc K j i k) fun i j k => inc K j k i, dsum3_add (fun i j k => inc K k i j) fun i j k => inc K k j i,
      dsum3_swap23 (inc K), dsum3_swap12 (inc K), dsum3_231 (inc K), dsum3_312 (inc K)]
    have : dsum3 (fun i j k => inc K k j i) = dsum3 (inc K) := by
      rw [← dsum3_swap12 (inc K), ← dsum3_231 fun i j k => inc K j i k]
    rw [this]; ring
  rw [e]
  congr 1
  unfold dsum3 sum3
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  show (if Distinct3 i j k then inc K i j k else 0) = inc K i j k
  by_cases h : i < j ∧ j < k
  · rw [if_pos ⟨h.1.ne, (h.1.trans h.2).ne, h.2.ne⟩]
  · rw [show inc K i j k = 0 from if_neg h]; exact ite_self _

theorem labelled_scaled {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) (s : ℝ) (S Pp K : Fin N → Fin N → Fin N → ℝ) (c : Fin N → Fin N → ℝ)
    (hS : ∀ i, 0 ≤ ∑ j, ∑ k, S i j k) (hSs : ∀ i j k, S i j k = S i k j) (hPs : ∀ i j k, Pp i j k = Pp j i k)
    (htri : ∀ i j k, i < j → j < k → 2 * (S i j k + S j i k + S k i j) ≤ Pp i j k + Pp i k j + Pp j k i + K i j k)
    (hpair : ∀ i j, i < j → c i j + (∑ k, if i ≠ k ∧ j ≠ k then Pp i j k else 0)
      + (S i j j + 2 * S i i j + S j i i + 2 * S j j i) ≤ s * (pp x i j / 2)) :
    ∑ i, ∑ j with i < j, c i j - ∑ i, S i i i - ∑ i, ∑ j, ∑ k, inc K i j k ≤ s * energy x := by
  obtain ⟨H, hH⟩ : ∃ H : Fin N → Fin N → ℝ, H = fun i j => (∑ k, if i ≠ k ∧ j ≠ k then Pp i j k else 0)
      + (S i j j + 2 * S i i j + S j i i + 2 * S j j i) := ⟨_, rfl⟩
  have hHs : ∀ i j, H i j = H j i := by
    intro i j
    rw [hH]
    have e : (∑ k, if i ≠ k ∧ j ≠ k then Pp i j k else 0) = ∑ k, if j ≠ k ∧ i ≠ k then Pp j i k else 0 :=
      sum_congr rfl fun k _ => by rw [hPs i j k]; exact if_congr and_comm rfl rfl
    simp only [e]
    ring
  have hKs : ∀ i j k, symK K i j k = symK K i k j ∧ symK K i j k = symK K j i k ∧ symK K i j k = symK K j k i ∧ symK K i j k = symK K k i j ∧ symK K i j k = symK K k j i :=
    fun i j k => by unfold symK; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have h1 := typed_sum S Pp (fun i j k => - symK K i j k) H hS (fun i j _ => by
      rw [hH]
      simp only
      rw [hSs i j i, hSs j i j]
      ring) (by
    intro i j k ⟨hij, hik, hjk⟩
    have key : ∀ i j k, i < j → j < k → 0 ≤ Pp i j k + Pp i k j + Pp j k i + symK K i j k - 2 * (S i j k + S j i k + S k i j) :=
      fun i j k h1 h2 => by rw [symK_inc K h1 h2]; linarith [htri i j k h1 h2]
    obtain ⟨k1, k2, k3, k4, k5⟩ := hKs i j k
    rcases lt_or_gt_of_ne hij with a | a <;> rcases lt_or_gt_of_ne hik with b | b <;> rcases lt_or_gt_of_ne hjk with d | d
    · linarith [key i j k a d]
    · linarith [key i k j b d, hSs i j k, hSs j i k, hSs k i j, hPs i j k, hPs i k j, hPs j k i]
    · exact absurd (a.trans d) (not_lt.mpr b.le)
    · linarith [key k i j b a, hSs i j k, hSs j i k, hSs k i j, hPs i j k, hPs i k j, hPs j k i]
    · linarith [key j i k a b, hSs i j k, hSs j i k, hSs k i j, hPs i j k, hPs i k j, hPs j k i]
    · exact absurd (d.trans a) (not_lt.mpr b.le)
    · linarith [key j k i d b, hSs i j k, hSs j i k, hSs k i j, hPs i j k, hPs i k j, hPs j k i]
    · linarith [key k j i d a, hSs i j k, hSs j i k, hSs k i j, hPs i j k, hPs i k j, hPs j k i])
  have h2 : dsum3 (fun i j k => - symK K i j k) = - (6 * ∑ i, ∑ j, ∑ k, inc K i j k) := by
    rw [← dsum3_symK, ← neg_one_mul, ← dsum3_smul]
    congr 1
    funext i j k
    ring
  have h3 : (∑ i, ∑ j, if i ≠ j then H i j else 0) = 2 * ∑ i, ∑ j with i < j, H i j := by
    rw [two_mul_sum_lt H hHs]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_filter]
    exact sum_congr rfl fun j _ => if_congr ne_comm rfl rfl
  have h4 : ∑ i, ∑ j with i < j, (c i j + H i j) ≤ s * energy x := by
    rw [energy_eq_pp hx, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    have := hpair i j (mem_filter.mp hj).2
    rw [hH]
    simp only
    linarith
  simp only [sum_add_distrib] at h4
  rw [h2, h3] at h1
  linarith

/-- the sum over the pairs in the order of the kernel function `pairs` -/
theorem pairs_fin (c : ℕ → ℕ → ℝ) : ∑ i : Fin N, ∑ j : Fin N with i < j, c i j = ∑ j ∈ range N, ∑ i ∈ range j, c i j := by
  have e1 : ∀ i : Fin N, ∑ j : Fin N with i < j, c i j = ∑ j : Fin N, if (i : ℕ) < j then c i j else 0 := fun i => by
    rw [sum_filter]
    exact sum_congr rfl fun j _ => if_congr Fin.lt_def rfl rfl
  rw [sum_congr rfl fun i _ => e1 i, sum_comm, ← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range j, c i j) N]
  refine sum_congr rfl fun j _ => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < (j : ℕ) then c i j else 0) N, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨h.trans j.2, h⟩⟩

theorem trips_fin (K : ℕ → ℕ → ℕ → ℝ) : ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, inc (fun i j k => K i j k) i j k = ∑ k ∈ range N, ∑ j ∈ range k, ∑ i ∈ range j, K i j k := by
  have e1 : ∀ i : Fin N, ∑ j : Fin N, ∑ k : Fin N, inc (fun i j k => K i j k) i j k = ∑ k : Fin N, ∑ j : Fin N, if (i : ℕ) < j ∧ (j : ℕ) < k then K i j k else 0 := fun i => by
    rw [sum_comm]; rfl
  rw [sum_congr rfl fun i _ => e1 i, sum_comm, ← Fin.sum_univ_eq_sum_range (fun k => ∑ j ∈ range k, ∑ i ∈ range j, K i j k) N]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm, Fin.sum_univ_eq_sum_range (fun j => ∑ i : Fin N, if (i : ℕ) < j ∧ j < (k : ℕ) then K i j k else 0) N]
  have e2 : (range (k : ℕ)) = (range N).filter fun j => j < (k : ℕ) := by
    ext j; simp only [mem_filter, mem_range]; exact ⟨fun h => ⟨h.trans k.2, h⟩, fun h => h.2⟩
  rw [e2, sum_filter]
  refine sum_congr rfl fun j hj => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < j ∧ j < (k : ℕ) then K i j k else 0) N]
  by_cases h : j < (k : ℕ)
  · rw [if_pos h]
    have e3 : (range j) = (range N).filter fun i => i < j := by
      ext i; simp only [mem_filter, mem_range]; exact ⟨fun h' => ⟨h'.trans (mem_range.mp hj), h'⟩, fun h => h.2⟩
    rw [e3, sum_filter]
    exact sum_congr rfl fun i _ => if_congr (and_iff_left h) rfl rfl
  · rw [if_neg h]
    exact sum_eq_zero fun i _ => if_neg fun h' => h h'.2
end
end HE
