module

public import HE.ElevenEnd

/-!
# Eleven points: the theorem from the covering of the configurations

`harmonic11_of`: the theorem `Harmonic11` from the hypothesis `Near11` (every minimizer of eleven points has a labelling whose scalar products are at
distance at most `1/50` from the centre `cc` of the local lemma).
-/

@[expose] public section

namespace HE.L11

open Finset

/-- The point of the certificate for a point of the table. -/
def sgf (k : Fin 11) : Fin 11 := ![7, 8, 0, 4, 10, 5, 9, 6, 1, 2, 3] k
theorem sgf_bij : Function.Bijective sgf := by decide
noncomputable def sgp : Equiv.Perm (Fin 11) := Equiv.ofBijective sgf sgf_bij
theorem sg_eq : ∀ k : Fin 11, sg.getD k 0 = sgf k := by decide

theorem FF_sum : ∀ a < 4, ∑ i ∈ range 11, (gFP a i + gFN a i) ≤ 3 * 2 ^ 56 := by decide +kernel

theorem FF_abs {a : ℕ} (ha : a < 4) : ∑ i ∈ range 11, |FF a i| ≤ 3 := by
  have h := (Nat.cast_le (α := ℝ)).2 (FF_sum a ha)
  push_cast at h
  have : ∑ i ∈ range 11, |FF a i| ≤ ∑ i ∈ range 11, ((gFP a i : ℝ) + gFN a i) / 2 ^ 56 := by
    refine sum_le_sum fun i _ => ?_
    unfold FF
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 56)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
  refine this.trans ?_
  rw [← sum_div, div_le_iff₀ (by positivity)]
  exact h.trans (by norm_num)

/-- A point of the great circle with rational coordinates. -/
noncomputable def x0 (k : Fin 11) : Fin 4 → ℝ := ![(1 - (k.val : ℝ) ^ 2) / (1 + (k.val : ℝ) ^ 2), 2 * k.val / (1 + (k.val : ℝ) ^ 2), 0, 0]

theorem x0_sphere : OnSphere x0 := by
  intro k
  have : (0 : ℝ) < 1 + (k.val : ℝ) ^ 2 := by positivity
  simp only [x0, Fin.sum_univ_four, Matrix.cons_val]
  field_simp; ring

theorem x0_inj : Function.Injective x0 := by
  intro i j e
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [x0, Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  have pi : (0 : ℝ) < 1 + (i.val : ℝ) ^ 2 := by positivity
  have pj : (0 : ℝ) < 1 + (j.val : ℝ) ^ 2 := by positivity
  have h : (1 : ℝ) + (i.val : ℝ) ^ 2 = 1 + (j.val : ℝ) ^ 2 := by
    rw [div_eq_div_iff pi.ne' pj.ne'] at e0; linarith
  rw [h, div_left_inj' pj.ne'] at e1
  exact Fin.ext (by exact_mod_cast (by linarith : (i.val : ℝ) = j.val))

theorem dt_mulVec {U : Matrix (Fin 4) (Fin 4) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin 4) ℝ) (u v : Fin 4 → ℝ) : dt (U.mulVec u) (U.mulVec v) = dt u v := by
  have h : U.transpose * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 hU
  change U.mulVec u ⬝ᵥ U.mulVec v = u ⬝ᵥ v
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, h, Matrix.vecMul_one]

/-- **Eleven points**: the theorem from the statement that every minimizer is in the ball of the local lemma. -/
theorem harmonic11_of (h : Near11) : Harmonic11 := by
  obtain ⟨x, hx⟩ := exists_minimizer x0_sphere x0_inj
  obtain ⟨s, hs⟩ := h x hx
  obtain ⟨y, hy⟩ : ∃ y : Fin 11 → Fin 4 → ℝ, y = fun i => x (s i) := ⟨_, rfl⟩
  have my : IsMinimizer y := by rw [hy]; exact min_of_perm hx s
  have by' := in_ball my (by rw [hy]; exact hs)
  have nr := near_all my.1 fun i hi j hj hij => (by' i hi j hj hij).1
  have nr' : ∀ i j : Fin 11, |dt (y i) (y j) - TT i j| ≤ 51 / 10 ^ 17 := fun i j => by rw [← tx_fin]; exact nr i i.isLt j j.isLt
  -- the orthogonal map
  obtain ⟨hspan, U, hU, hUt⟩ := exists_frame my.1 (fun a i => FF a i) (ε := 1 / 10 ^ 14) (by norm_num) (by norm_num) (by
    intro a ha b hb
    have g := gr_near ha hb
    simp only [sum_range] at g
    have e : ∑ i : Fin 11, ∑ j : Fin 11, FF a i * FF b j * dt (y i) (y j) - (if a = b then (1 : ℝ) else 0)
        = (∑ i : Fin 11, ∑ j : Fin 11, FF a i * FF b j * TT i j - if a = b then 1 else 0) + ∑ i : Fin 11, ∑ j : Fin 11, FF a i * FF b j * (dt (y i) (y j) - TT i j) := by
      simp only [mul_sub, sum_sub_distrib]; ring
    rw [e]
    have k : |∑ i : Fin 11, ∑ j : Fin 11, FF a i * FF b j * (dt (y i) (y j) - TT i j)| ≤ 3 * 3 * (51 / 10 ^ 17) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => abs_sum_le_sum_abs _ _).trans ?_)
      have k1 : ∀ i j : Fin 11, |FF a i * FF b j * (dt (y i) (y j) - TT i j)| ≤ |FF a i| * |FF b j| * (51 / 10 ^ 17) := fun i j => by
        rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left (nr' i j) (by positivity)
      refine (sum_le_sum fun i _ => sum_le_sum fun j _ => k1 i j).trans ?_
      simp only [← sum_mul, ← mul_sum]
      have fa := FF_abs ha; have fb := FF_abs hb
      rw [sum_range] at fa fb
      exact mul_le_mul_of_nonneg_right (mul_le_mul fa fb (sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)) (by norm_num)
    refine (abs_add_le _ _).trans ?_
    linarith)
  obtain ⟨X, hX⟩ : ∃ X : Fin 11 → Fin 4 → ℝ, X = fun k => U.mulVec (y (sgp k)) := ⟨_, rfl⟩
  have mX : IsMinimizer X := min_of_gram (min_of_perm my sgp) fun i j => by rw [hX]; exact dt_mulVec hU _ _
  have eX : energy X = energy y := le_antisymm (mX.2.2 y my.1 my.2.1) (my.2.2 X mX.1 mX.2.1)
  have hE := energy_bounds my.1 fun i hi j hj hij => (by' i hi j hj hij).1
  refine ⟨X, fun k a => ?_, critical_of_isMinimizer mX, ⟨mX.1, mX.2.1, fun z hz1 hz2 => ⟨mX.2.2 z hz1 hz2, fun he => ?_⟩⟩, by rw [eX]; exact hE.1, by rw [eX]; exact hE.2⟩
  · -- the coordinates
    have t1 := hUt (sgp k) a
    have t2 : |∑ i : Fin 11, FF a i * dt (y i) (y (sgp k)) - ∑ i : Fin 11, FF a i * TT i (sgf k)| ≤ 3 * (51 / 10 ^ 17) := by
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have fa := FF_abs a.isLt
      rw [sum_range] at fa
      refine le_trans (sum_le_sum fun i _ => ?_) ((sum_mul (univ : Finset (Fin 11)) (fun i => |FF a i|) (51 / 10 ^ 17)).symm.le.trans (mul_le_mul_of_nonneg_right fa (by norm_num)))
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (nr' i (sgp k)) (abs_nonneg _)
    have t3 : |∑ i : Fin 11, FF a i * TT i (sgf k) - table11 k a| ≤ 6 / 10 ^ 13 := by
      have u := U_pos
      have g := (Nat.cast_le (α := ℝ)).2 (co_ok k k.isLt a a.isLt)
      have c := co_eq a (sg.getD k 0)
      push_cast at g
      rw [di_eq (x := 10 ^ 12 * (2 ^ 56 * U62) * (∑ i ∈ range 11, FF a i * TT i (sg.getD k 0) - table11 k a)), abs_mul, abs_of_pos (by positivity)] at g
      · rw [sg_eq, sum_range] at g
        have : (2 ^ 56 * U62 : ℝ) * (10 ^ 13 * |∑ i : Fin 11, FF a i * TT i (sgf k) - table11 k a|) ≤ 2 ^ 56 * U62 * 6 := by linarith
        have := le_of_mul_le_mul_left this (by positivity)
        linarith
      · rw [table_eq]; push_cast
        linear_combination (10 : ℝ) ^ 12 * c
    rw [hX]
    have e : U.mulVec (y (sgp k)) a - table11 k a = (U.mulVec (y (sgp k)) a - ∑ i : Fin 11, FF a i * dt (y i) (y (sgp k)))
        + (∑ i : Fin 11, FF a i * dt (y i) (y (sgp k)) - ∑ i : Fin 11, FF a i * TT i (sgf k)) + (∑ i : Fin 11, FF a i * TT i (sgf k) - table11 k a) := by ring
    dsimp only
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (U.mulVec (y (sgp k)) a - ∑ i : Fin 11, FF a i * dt (y i) (y (sgp k))) (∑ i : Fin 11, FF a i * dt (y i) (y (sgp k)) - ∑ i : Fin 11, FF a i * TT i (sgf k))
    linarith
  · -- the uniqueness
    have mz : IsMinimizer z := ⟨hz1, hz2, fun w a b => he ▸ mX.2.2 w a b⟩
    obtain ⟨s', hs'⟩ := h z mz
    obtain ⟨w, hw⟩ : ∃ w : Fin 11 → Fin 4 → ℝ, w = fun i => z (s' i) := ⟨_, rfl⟩
    have mw : IsMinimizer w := by rw [hw]; exact min_of_perm mz s'
    have bw := in_ball mw (by rw [hw]; exact hs')
    have eq := crt.unique hc1 (tx_symm y) (tx_symm w) (tx_self my.1) (tx_self mw.1) (tx_bal my) (tx_bal mw)
      (fun i hi j hj hij => (by' i hi j hj hij).2) fun i hi j hj hij => (bw i hi j hj hij).2
    obtain ⟨V, hV, hVe⟩ := congr_of_gram (x := y) (y := w) (fun i j => by rw [← tx_fin, ← tx_fin]; exact eq i i.isLt j j.isLt) hspan
    refine ⟨V * star U, mul_mem hV (Unitary.star_mem hU), s'.symm.trans sgp.symm, fun i => ?_⟩
    have a1 : z i = w (s'.symm i) := by rw [hw]; simp
    have a2 : X (sgp.symm (s'.symm i)) = U.mulVec (y (s'.symm i)) := by rw [hX]; simp
    have a3 : star U * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 hU
    rw [a1, hVe, Equiv.trans_apply, a2, Matrix.mulVec_mulVec, Matrix.mul_assoc, a3, Matrix.mul_one]

end HE.L11
