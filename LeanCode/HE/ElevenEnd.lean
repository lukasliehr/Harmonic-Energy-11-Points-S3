module

public import HE.ElevenCrt
public import HE.ElevenUnique
public import HE.ElevenFrame
public import HE.ElevenSol
public import N11.Exist
public import N11.Rooted

/-!
# Eleven points: the end of the proof

`harmonic11_of`: the theorem `Harmonic11` from the hypothesis `Near11`: every minimizer of eleven points has a labelling whose scalar products are at
distance at most `1/50` from the centre `cc` of the local lemma.
-/

@[expose] public section

namespace HE.L11

open Finset

/-- **The open input**: every minimizer is, up to the labelling, in the ball of the local lemma. -/
def Near11 : Prop := ∀ x : Fin 11 → Fin 4 → ℝ, IsMinimizer x →
  ∃ s : Equiv.Perm (Fin 11), ∑ i, ∑ j with i < j, (dt (x (s i)) (x (s j)) - cc i j) ^ 2 ≤ (1 / 50) ^ 2

/-! ## The solution as a table -/

/-- The table of the scalar products. -/
noncomputable def TT (i j : ℕ) : ℝ := (gT i j : ℝ) / U62 - 1

theorem U_eq : ((U62 : ℕ) : ℝ) = 2 ^ 62 := by
  have : U62 = 2 ^ 62 := by decide
  rw [this]; norm_num
theorem U_pos : (0 : ℝ) < U62 := by rw [U_eq]; positivity

theorem gT_eq (i j : ℕ) : (gT i j : ℝ) = U62 * (TT i j + 1) := by
  unfold TT; have := U_pos.ne'; field_simp; ring
theorem TT_self (i : ℕ) : TT i i = 1 := by
  have h : gT i i = 2 * U62 := by unfold gT; rw [show Nat.beq i i = true from Nat.beq_refl i]; rfl
  have := U_pos.ne'
  unfold TT; rw [h]; push_cast; field_simp; ring
theorem TT_symm : Sym TT := fun i j => by
  by_cases h : i = j
  · rw [h]
  · have e1 : Nat.beq i j = false := by rw [Bool.eq_false_iff]; exact fun e => h (Nat.eq_of_beq_eq_true e)
    have e2 : Nat.beq j i = false := by rw [Bool.eq_false_iff]; exact fun e => h (Nat.eq_of_beq_eq_true e).symm
    unfold TT gT; rw [e1, e2, tri_comm]

theorem cPN (o : ℕ) : (cP' o : ℝ) - cN' o = R * D ^ 3 * SE 11 (gK 11 (kk o) cc PP) := by
  unfold cP' cN'
  rw [se_sub (gP o) (gN o) (fun i j => R * D ^ 3 * gK 11 (kk o) cc PP i j) fun i j hi hj hij => g_eq o hi hj hij.ne, SE_mul]

/-- The table is the explicit approximation of the solution. -/
theorem TT_near {i j : ℕ} (hi : i < 11) (hj : j < 11) (hij : i < j) : |cc i j + zz cc PP SS KK MM i j - TT i j| ≤ 1 / 10 ^ 17 := by
  have h := (Nat.cast_le (α := ℝ)).2 (sol_ok i hi j hj hij)
  have d := D_pos; have r := R_pos; have u := U_pos
  have d2 : ((D2 : ℕ) : ℝ) = D ^ 2 := by unfold D2; rw [Nat.mul_eq]; push_cast; ring
  have d3 : ((D3 : ℕ) : ℝ) = D ^ 3 := by unfold D3; rw [Nat.mul_eq]; push_cast; rw [d2]; ring
  push_cast at h
  rw [di_eq (x := U62 * R ^ 2 * D ^ 3 * (cc i j + zz cc PP SS KK MM i j - TT i j)), abs_mul, abs_of_pos (by positivity), d3] at h
  · have : (U62 * R ^ 2 * D ^ 3 : ℝ) * (10 ^ 17 * |cc i j + zz cc PP SS KK MM i j - TT i j|) ≤ U62 * R ^ 2 * D ^ 3 * 1 := by linarith
    have := le_of_mul_le_mul_left this (by positivity)
    linarith
  · have a := cPN (tri i j); have b := cPN 55; have c := cPN 56
    have e : zz cc PP SS KK MM i j = -SE 11 (gK 11 (kk (tri i j)) cc PP) - (SS 0 i j * SE 11 (gK 11 (kk 55) cc PP) + SS 1 i j * SE 11 (gK 11 (kk 56) cc PP)) := by
      unfold zz; rw [sum_range_succ, sum_range_one]; rfl
    unfold solP solN
    simp only [Nat.add_eq, Nat.mul_eq]; push_cast
    rw [d2, d3, gC_eq hij.ne, gT_eq, gS_eq, gS_eq, e]
    linear_combination -(U62 * R : ℝ) * a - (U62 * R * SS 0 i j : ℝ) * b - (U62 * R * SS 1 i j : ℝ) * c

/-! ## Configurations and matrices of scalar products -/

variable {x y : Fin 11 → Fin 4 → ℝ}

/-- The scalar products as a function of numbers. -/
noncomputable def tx (x : Fin 11 → Fin 4 → ℝ) (i j : ℕ) : ℝ := if h : i < 11 ∧ j < 11 then dt (x ⟨i, h.1⟩) (x ⟨j, h.2⟩) else 0

theorem tx_fin (x : Fin 11 → Fin 4 → ℝ) (i j : Fin 11) : tx x i j = dt (x i) (x j) := by
  unfold tx; rw [dif_pos ⟨i.isLt, j.isLt⟩]

theorem tx_symm (x : Fin 11 → Fin 4 → ℝ) : Sym (tx x) := fun i j => by
  unfold tx
  by_cases h : i < 11 ∧ j < 11
  · rw [dif_pos h, dif_pos h.symm, dt_comm]
  · rw [dif_neg h, dif_neg fun h' => h h'.symm]

theorem SE_fin (g : ℕ → ℕ → ℝ) : SE 11 g = ∑ i : Fin 11, ∑ j : Fin 11 with i < j, g i j := by
  rw [SE_eq, sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range, sum_filter]
  exact sum_congr rfl fun j _ => if_congr Fin.lt_def.symm rfl rfl

theorem tx_self (hx : OnSphere x) : ∀ i < 11, tx x i i = 1 := fun i hi => by rw [tx_fin x ⟨i, hi⟩ ⟨i, hi⟩]; exact dt_self hx _

theorem tx_bal (hx : IsMinimizer x) : Bal (tx x) := by
  intro i hi k hk _
  have h := balance hx ⟨i, hi⟩ ⟨k, hk⟩
  refine Eq.trans ?_ h
  rw [sum_filter, sum_range, sum_filter]
  refine sum_congr rfl fun j _ => if_congr (by rw [Ne, Ne, Fin.ext_iff]) ?_ rfl
  rw [tx_fin x ⟨i, hi⟩ j, tx_fin x j ⟨k, hk⟩, tx_fin x ⟨i, hi⟩ ⟨k, hk⟩, one_div]

/-- A configuration with the scalar products of a minimizer is a minimizer. -/
theorem min_of_gram (hx : IsMinimizer x) (h : ∀ i j, dt (y i) (y j) = dt (x i) (x j)) : IsMinimizer y := by
  have h1 : OnSphere y := fun i => by
    have := h i i
    rw [dt_self hx.1] at this
    rw [← this]; exact sum_congr rfl fun k _ => _root_.sq _
  refine ⟨h1, fun i j e => ?_, fun z a b => ?_⟩
  · by_contra hij
    have a := dt_lt_one hx.1 hx.2.1 hij
    rw [← h, e, dt_self h1] at a
    exact lt_irrefl _ a
  · have : energy y = energy x := by
      rw [energy_eq_pp h1, energy_eq_pp hx.1]
      unfold pp
      simp only [h]
    rw [this]; exact hx.2.2 z a b

theorem min_of_perm (hx : IsMinimizer x) (s : Equiv.Perm (Fin 11)) : IsMinimizer fun i => x (s i) := by
  have h1 : OnSphere fun i => x (s i) := fun i => hx.1 (s i)
  refine ⟨h1, fun i j e => s.injective (hx.2.1 e), fun z a b => ?_⟩
  have : energy (fun i => x (s i)) = energy x := by
    have g : ∀ F : Fin 11 → Fin 11 → ℝ, ∑ i, ∑ j with j ≠ i, F (s i) (s j) = ∑ i, ∑ j with j ≠ i, F i j := fun F => by
      rw [← Equiv.sum_comp s fun i => ∑ j with j ≠ i, F i j]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_filter, sum_filter, ← Equiv.sum_comp s fun j => if j ≠ s i then F (s i) j else 0]
      exact sum_congr rfl fun j _ => if_congr (by rw [Ne, Ne, s.apply_eq_iff_eq]) rfl rfl
    have k1 := two_mul_sum_lt (fun i j => pp x i j / 2) fun i j => by rw [pp_comm]
    have k2 := two_mul_sum_lt (fun i j => pp (fun i => x (s i)) i j / 2) fun i j => by rw [pp_comm]
    have k3 := g fun i j => pp x i j / 2
    rw [energy_eq_pp h1, energy_eq_pp hx.1]
    have k4 : ∑ i, ∑ j with j ≠ i, pp (fun i => x (s i)) i j / 2 = ∑ i, ∑ j with j ≠ i, pp x (s i) (s j) / 2 := rfl
    linarith
  rw [this]; exact hx.2.2 z a b

theorem hc1 : ∀ i < 11, ∀ j < 11, i ≠ j → |cc i j| ≤ 1 := by
  have h : ∀ i < 11, ∀ j < 11, i ≠ j → gC i j ≤ 2 * D := by decide +kernel
  intro i hi j hj hij
  have a := (Nat.cast_le (α := ℝ)).2 (h i hi j hj hij)
  have b : (0 : ℝ) ≤ gC i j := Nat.cast_nonneg _
  push_cast at a
  rw [gC_eq hij] at a b
  have d := D_pos
  rw [abs_le]; constructor <;> nlinarith

/-- The scalar products of a minimizer in the ball. -/
theorem in_ball (hx : IsMinimizer x) (h : ∑ i, ∑ j with i < j, (dt (x i) (x j) - cc i j) ^ 2 ≤ (1 / 50) ^ 2) :
    ∀ i < 11, ∀ j < 11, i < j → |tx x i j - TT i j| ≤ 51 / 10 ^ 17 ∧ |tx x i j - cc i j| ≤ 5 / 10 ^ 10 := by
  have h' : SE 11 (fun i j => (tx x i j - cc i j) ^ 2) ≤ (1 / 50) ^ 2 := by
    rw [SE_fin]; simp only [tx_fin]; exact h
  have k := crt.near (tx_symm x) (tx_self hx.1) (tx_bal hx) h'
  intro i hi j hj hij
  obtain ⟨a, b⟩ := k i hi j hj hij
  refine ⟨?_, b⟩
  have e : tx x i j - TT i j = (tx x i j - cc i j - zz cc PP SS KK MM i j) + (cc i j + zz cc PP SS KK MM i j - TT i j) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have := TT_near hi hj hij
  linarith

theorem near_all (h1 : OnSphere x) (h : ∀ i < 11, ∀ j < 11, i < j → |tx x i j - TT i j| ≤ 51 / 10 ^ 17) : ∀ i < 11, ∀ j < 11, |tx x i j - TT i j| ≤ 51 / 10 ^ 17 := by
  intro i hi j hj
  rcases lt_trichotomy i j with g | g | g
  · exact h i hi j hj g
  · rw [g, tx_self h1 j hj, TT_self]; norm_num
  · rw [tx_symm x i j, TT_symm i j]; exact h j hj i hi g

/-! ## The energy -/

theorem inv_div {m e K : ℕ} (he : e < m) {v : ℝ} (v1 : v ≤ m + e) (v2 : m - e ≤ v) :
    ((Nat.div K (m + e) : ℕ) : ℝ) ≤ K / v ∧ (K : ℝ) / v ≤ ((Nat.div K (m - e) + 1 : ℕ) : ℝ) := by
  have he' : (e : ℝ) < m := by exact_mod_cast he
  have v0 : 0 < v := by linarith
  have v3 : (0 : ℝ) < ((m - e : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt he
  constructor
  · have q : ((K / (m + e) : ℕ) : ℝ) ≤ (K : ℝ) / ((m + e : ℕ) : ℝ) := Nat.cast_div_le
    refine le_trans q (div_le_div_of_nonneg_left (Nat.cast_nonneg _) v0 ?_)
    push_cast; exact v1
  · refine (div_le_div_of_nonneg_left (Nat.cast_nonneg _) v3 (by rw [Nat.cast_sub he.le]; exact v2)).trans ?_
    have q := (Nat.lt_div_mul_add (a := K) (b := m - e) (Nat.sub_pos_of_lt he)).le
    rw [div_le_iff₀ v3]
    have : K ≤ (K / (m - e) + 1) * (m - e) := by rw [Nat.add_mul, Nat.one_mul]; exact q
    exact_mod_cast this

theorem energy_bounds (hx : OnSphere x) (h : ∀ i < 11, ∀ j < 11, i < j → |tx x i j - TT i j| ≤ 51 / 10 ^ 17) :
    28.208956505018555 ≤ energy x ∧ energy x ≤ 28.208956505018684 := by
  have e : energy x = SE 11 fun i j => (1 - tx x i j)⁻¹ / 2 := by
    rw [energy_eq_pp hx, SE_fin]; simp only [tx_fin, pp, one_div]
  obtain ⟨a, b⟩ := en_ok
  have a' := (Nat.cast_le (α := ℝ)).2 a
  have b' := (Nat.cast_le (α := ℝ)).2 b
  rw [Nat.cast_mul, Nat.cast_mul] at a' b'
  unfold enL enU at *
  rw [se_cast] at a' b'
  have key : ∀ i j, i < 11 → j < 11 → i < j → ((Nat.div (2 ^ 132) (2 * U62 - gT i j + 2352) : ℕ) : ℝ) ≤ 2 ^ 71 * ((1 - tx x i j)⁻¹ / 2) ∧
      2 ^ 71 * ((1 - tx x i j)⁻¹ / 2) ≤ ((Nat.div (2 ^ 132) (2 * U62 - gT i j - 2352) + 1 : ℕ) : ℝ) := by
    intro i j hi hj hij
    have g := gT_ok i hi j hj hij
    have t := abs_le.1 (h i hi j hj hij)
    have u : ((2 * U62 - gT i j : ℕ) : ℝ) = U62 * (1 - TT i j) := by
      rw [Nat.cast_sub (by omega), gT_eq]; push_cast; ring
    have up := U_pos
    have ue := U_eq
    have m1 : 2352 < 2 * U62 - gT i j := lt_of_lt_of_le (b := 2 ^ 60) (by norm_num) (by omega)
    have tau : (U62 : ℝ) * (51 / 10 ^ 17) ≤ 2352 := by rw [ue]; norm_num
    have k1 := mul_le_mul_of_nonneg_left t.1 up.le
    have k2 := mul_le_mul_of_nonneg_left t.2 up.le
    have k := inv_div (K := 2 ^ 132) m1 (v := U62 * (1 - tx x i j)) (by rw [u]; push_cast; linarith) (by rw [u]; push_cast; linarith)
    have ei : (2 : ℝ) ^ 71 * ((1 - tx x i j)⁻¹ / 2) = ((2 ^ 132 : ℕ) : ℝ) / (U62 * (1 - tx x i j)) := by
      rw [ue, div_eq_mul_inv ((2 ^ 132 : ℕ) : ℝ), mul_inv]; push_cast; ring
    rw [ei]; exact k
  have lo : SE 11 (fun i j => ((Nat.div (2 ^ 132) (2 * U62 - gT i j + 2352) : ℕ) : ℝ)) ≤ 2 ^ 71 * energy x := by
    rw [e, ← SE_mul]; exact SE_le fun i j hi hj hij => (key i j hi hj hij).1
  have hi : 2 ^ 71 * energy x ≤ SE 11 (fun i j => ((Nat.div (2 ^ 132) (2 * U62 - gT i j - 2352) + 1 : ℕ) : ℝ)) := by
    rw [e, ← SE_mul]; exact SE_le fun i j hi hj hij => (key i j hi hj hij).2
  generalize SE 11 (fun i j => ((Nat.div (2 ^ 132) (2 * U62 - gT i j + 2352) : ℕ) : ℝ)) = A at a' lo
  generalize SE 11 (fun i j => ((Nat.div (2 ^ 132) (2 * U62 - gT i j - 2352) + 1 : ℕ) : ℝ)) = B at b' hi
  push_cast at a' b'
  constructor
  · norm_num at a' lo ⊢; linarith
  · norm_num at b' hi ⊢; linarith

/-! ## The coordinates -/

/-- The four combinations. -/
noncomputable def FF (a i : ℕ) : ℝ := ((gFP a i : ℝ) - gFN a i) / 2 ^ 56

theorem sN_cast (f : ℕ → ℕ) : ∀ n, ((sN' f n : ℕ) : ℝ) = ∑ i ∈ range n, (f i : ℝ)
  | 0 => by simp [sN']
  | n + 1 => by rw [sN', Nat.add_eq, sum_range_succ, ← sN_cast f n]; push_cast; rfl

theorem sN_sub (f g : ℕ → ℕ) (h : ℕ → ℝ) (n : ℕ) (H : ∀ i, (f i : ℝ) - g i = h i) : ((sN' f n : ℕ) : ℝ) - sN' g n = ∑ i ∈ range n, h i := by
  rw [sN_cast, sN_cast, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => H i

theorem gr_eq (a b : ℕ) : (grP a b : ℝ) - grN a b = 2 ^ 112 * U62 * ∑ i ∈ range 11, ∑ j ∈ range 11, FF a i * FF b j * TT i j := by
  rw [mul_sum]
  refine sN_sub _ _ _ 11 fun i => ?_
  rw [mul_sum]
  refine sN_sub _ _ _ 11 fun j => ?_
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [gT_eq]; unfold FF; ring

theorem co_eq (a s : ℕ) : (coP a s : ℝ) - coN a s = 2 ^ 56 * U62 * ∑ i ∈ range 11, FF a i * TT i s := by
  rw [mul_sum]
  refine sN_sub _ _ _ 11 fun i => ?_
  simp only [Nat.add_eq, Nat.mul_eq]; push_cast
  rw [gT_eq]; unfold FF; ring

theorem gr_near {a b : ℕ} (ha : a < 4) (hb : b < 4) : |∑ i ∈ range 11, ∑ j ∈ range 11, FF a i * FF b j * TT i j - if a = b then 1 else 0| ≤ 4 / 10 ^ 15 := by
  have u := U_pos
  have h := (Nat.cast_le (α := ℝ)).2 (gr_ok a ha b hb)
  push_cast at h
  rw [di_eq (x := 2 ^ 112 * U62 * (∑ i ∈ range 11, ∑ j ∈ range 11, FF a i * FF b j * TT i j - if a = b then 1 else 0)), abs_mul, abs_of_pos (by positivity)] at h
  · have : (2 ^ 112 * U62 : ℝ) * (10 ^ 15 * |∑ i ∈ range 11, ∑ j ∈ range 11, FF a i * FF b j * TT i j - if a = b then 1 else 0|) ≤ 2 ^ 112 * U62 * 4 := by linarith
    have := le_of_mul_le_mul_left this (by positivity)
    linarith
  · have g := gr_eq a b
    push_cast
    split_ifs
    · push_cast; linear_combination g
    · push_cast; linear_combination g

theorem tb {k a p n : ℕ} {x : ℝ} (h1 : gBP k a = p) (h2 : gBN k a = n) (h3 : x = ((p : ℝ) - n) / 10 ^ 12) : x = ((gBP k a : ℝ) - gBN k a) / 10 ^ 12 := by
  rw [h1, h2, h3]

theorem table_eq : ∀ k : Fin 11, ∀ a : Fin 4, table11 k a = ((gBP k a : ℝ) - gBN k a) / 10 ^ 12 := by
  intro k a
  fin_cases k <;> fin_cases a
  · exact tb (p := 1000000000000) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 204454030967) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 572648350007) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 793896981009) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 37534199607) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 999295343660) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 329635517510) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 162161623544) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 930077434112) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 802319025204) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 18255183326) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 596616233502) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 36946433900) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 755382624726) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 262788742166) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 599144496991) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 36946433900) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 755382624726) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 262788742166) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 599144496991) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 222436360676) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 291555630657) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 457910355427) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 809836703338) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 222436360676) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 291555630657) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 457910355427) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 809836703338) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 639541758191) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 181824347166) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 425355742370) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 614002230240) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 639541758191) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 181824347166) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 425355742370) (n := 0) (by decide +kernel) (by decide +kernel) (by norm_num [table11])
  · exact tb (p := 0) (n := 614002230240) (by decide +kernel) (by decide +kernel) (by norm_num [table11])

end HE.L11
