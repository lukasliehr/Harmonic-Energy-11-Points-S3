import N11.BoxPair
import N11.BoxSum

/-!
# The theorem of the box checker

`box_bound`: if `check C gq gl g0 tgt = true`, then every minimizer of 11 points whose inner products lie in the box of `C` has the energy at least
`tgt / 2^142`. The functions `gq, gl` and the number `g0` stand for a nonnegative global form in the box variables; `box_bound0` is the case without it.
-/

namespace HE.N11.Box

open CAP CAP.Wsos Finset HE

variable {C : Cert}

/-- the data of the points: the box variables `Y` with the inner products -/
structure InBox (C : Cert) (x : Fin 11 → Fin 4 → ℝ) (Y : Fin 11 → Fin 11 → ℝ) : Prop where
  symm : ∀ i j, Y i j = Y j i
  le : ∀ i j, |Y i j| ≤ 1
  eq : ∀ i j : Fin 11, i < j → tt C i j (Y i j) = 2 ^ 23 * dt (x i) (x j)

/-! ## The rooted forms -/

section forms
variable (C) (vA vC vD : ℕ → ℕ → ℕ → ℤ) (x : Fin 11 → Fin 4 → ℝ) (Y : Fin 11 → Fin 11 → ℝ)

noncomputable def UA (i : Fin 11) (q : ℕ) (j : Fin 11) : ℝ := if j = i then (vA i q (2 * i) : ℝ) else ((vA i q (2 * j) : ℝ) + vA i q (2 * j + 1) * Y i j) * Y i j
noncomputable def UC (i : Fin 11) (q : ℕ) (j : Fin 11) : ℝ := (vC i q (2 * j) : ℝ) + vC i q (2 * j + 1) * Y i j

noncomputable def SS (i j k : Fin 11) : ℝ :=
  2 ^ 92 * ∑ q ∈ range C.na, UA vA Y i q j * UA vA Y i q k + 2 ^ 92 * ∑ q ∈ range C.nc, UC vC Y i q j * UC vC Y i q k * yy x i j k
    + 2 ^ 91 * ∑ q ∈ range C.nd, (vD i q j : ℝ) * vD i q k * (3 * yy x i j k ^ 2 - yy x i j j * yy x i k k)
    + balF x i (fun k => 2 ^ 101 * mur C i k (Y i k)) j k

theorem SS_symm (i j k : Fin 11) : SS C vA vC vD x Y i j k = SS C vA vC vD x Y i k j := by
  unfold SS
  rw [balF_comm, yy_comm x i j k]
  congr 1
  congr 1
  congr 1
  · congr 1; exact sum_congr rfl fun q _ => by ring
  · congr 1; exact sum_congr rfl fun q _ => by ring
  · congr 1; exact sum_congr rfl fun q _ => by ring

theorem sum_q (n : ℕ) (f : ℕ → Fin 11 → Fin 11 → ℝ) (h : ∀ q, 0 ≤ ∑ j, ∑ k, f q j k) : 0 ≤ ∑ j, ∑ k, ∑ q ∈ range n, f q j k := by
  have e : ∑ j, ∑ k, ∑ q ∈ range n, f q j k = ∑ q ∈ range n, ∑ j, ∑ k, f q j k := by
    symm
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  rw [e]
  exact sum_nonneg fun q _ => h q

theorem SS_nonneg (hx : IsMinimizer x) (i : Fin 11) : 0 ≤ ∑ j, ∑ k, SS C vA vC vD x Y i j k := by
  unfold SS
  simp only [sum_add_distrib, ← mul_sum]
  rw [rootB_sum hx, add_zero]
  have h1 := sum_q C.na (fun q j k => UA vA Y i q j * UA vA Y i q k) fun q => rootA_nonneg _
  have h2 := sum_q C.nc (fun q j k => UC vC Y i q j * UC vC Y i q k * yy x i j k) fun q => rootC_nonneg hx.1 i _
  have h3 := sum_q C.nd (fun q j k => (vD i q j : ℝ) * vD i q k * (3 * yy x i j k ^ 2 - yy x i j j * yy x i k k)) fun q => rootD_nonneg hx.1 i fun j => (vD i q j : ℝ)
  simp only [mul_sum] at h1 h2 h3 ⊢
  simp only [← mul_sum] at h1 h2 h3 ⊢
  positivity

theorem yy_diag (hx : OnSphere x) (i j : Fin 11) : yy x i j j = 1 - dt (x i) (x j) ^ 2 := by
  unfold yy; rw [dt_self hx]; ring

theorem SS_const (hx : OnSphere x) (i : Fin 11) : SS C vA vC vD x Y i i i = 2 ^ 92 * gr C.na (vA i) (2 * i) (2 * i) := by
  unfold SS balF gr UA
  simp only [yy_root hx, if_true, true_or]
  simp

theorem gg_t (hY : InBox C x Y) {i j : Fin 11} (h : i < j) : gg C i j (Y i j) = 2 ^ 23 * (1 - dt (x i) (x j)) := by
  rw [gg_eq, hY.eq i j h]; ring

theorem two_SS {i j k : Fin 11} (hj : j ≠ i) (hk : k ≠ i) :
    2 * SS C vA vC vD x Y i j k = RR C vA vC vD i j k (Y i j) (Y i k) (2 ^ 46 * yy x i j k) (2 ^ 46 * yy x i j j) (2 ^ 46 * yy x i k k)
      + 2 ^ 102 * ((mur C i k (Y i k) * pp x i j ^ 2 + mur C i j (Y i j) * pp x i k ^ 2) * yy x i j k) := by
  unfold SS RR balF ph gr UA UC
  rw [if_neg (not_or.mpr ⟨hj, hk⟩)]
  simp only [if_neg hj, if_neg hk]
  have e1 : ∑ q ∈ range C.na, ((vA i q (2 * j) : ℝ) + vA i q (2 * j + 1) * Y i j) * Y i j * (((vA i q (2 * k) : ℝ) + vA i q (2 * k + 1) * Y i k) * Y i k)
      = (∑ q ∈ range C.na, ((vA i q (2 * j) : ℝ) + vA i q (2 * j + 1) * Y i j) * ((vA i q (2 * k) : ℝ) + vA i q (2 * k + 1) * Y i k)) * (Y i j * Y i k) := by
    rw [sum_mul]; exact sum_congr rfl fun q _ => by ring
  rw [e1, ← sum_mul, ← sum_mul]
  ring

/-- the balance terms, sorted by the pairs -/
theorem bal_sort {t0 t1 t2 P0 P1 P2 : ℝ} (h0 : P0 * (1 - t0) = 1) (h1 : P1 * (1 - t1) = 1) (h2 : P2 * (1 - t2) = 1) (mij mik mji mjk mki mkj : ℝ) :
    2 ^ 102 * ((mik * P0 ^ 2 + mij * P1 ^ 2) * (t2 - t0 * t1)) + 2 ^ 102 * ((mjk * P0 ^ 2 + mji * P2 ^ 2) * (t1 - t0 * t2))
      + 2 ^ 102 * ((mkj * P1 ^ 2 + mki * P2 ^ 2) * (t0 - t1 * t2))
      = 2 ^ 79 * (BT P0 mik mjk (2 ^ 23 * t1) (2 ^ 23 * t2) + BT P1 mij mkj (2 ^ 23 * t0) (2 ^ 23 * t2) + BT P2 mji mki (2 ^ 23 * t0) (2 ^ 23 * t1)) := by
  unfold BT
  linear_combination 2 ^ 102 * P0 * (mik * t1 + mjk * t2) * h0 + 2 ^ 102 * P1 * (mij * t0 + mkj * t2) * h1 + 2 ^ 102 * P2 * (mji * t0 + mki * t1) * h2

theorem pp_mul (hx : IsMinimizer x) {i j : Fin 11} (h : i ≠ j) : pp x i j * (1 - dt (x i) (x j)) = 1 :=
  div_mul_cancel₀ _ (sub_pos.mpr (dt_lt_one hx.1 hx.2.1 h)).ne'

theorem pp_eq (hx : IsMinimizer x) (hY : InBox C x Y) {i j : Fin 11} (h : i < j) : pp x i j = 2 ^ 23 / gg C i j (Y i j) := by
  rw [gg_t C x Y hY h]
  unfold pp
  rw [← div_div, div_self (by norm_num)]

theorem gg_pos (hx : IsMinimizer x) (hY : InBox C x Y) {i j : Fin 11} (h : i < j) : 0 < gg C i j (Y i j) := by
  rw [gg_t C x Y hY h]
  exact mul_pos (by norm_num) (sub_pos.mpr (dt_lt_one hx.1 hx.2.1 h.ne))

theorem triple_eq (hx : IsMinimizer x) (hY : InBox C x Y) {i j k : Fin 11} (h1 : i < j) (h2 : j < k) :
    2 * (SS C vA vC vD x Y i j k + SS C vA vC vD x Y j i k + SS C vA vC vD x Y k i j)
      = RT C vA vC vD i j k ![Y i j, Y i k, Y j k] (tt C i j (Y i j)) (tt C i k (Y i k)) (tt C j k (Y j k))
        + 2 ^ 79 * (BT (pp x i j) (mur C i k (Y i k)) (mur C j k (Y j k)) (tt C i k (Y i k)) (tt C j k (Y j k))
          + BT (pp x i k) (mur C i j (Y i j)) (mur C k j (Y j k)) (tt C i j (Y i j)) (tt C j k (Y j k))
          + BT (pp x j k) (mur C j i (Y i j)) (mur C k i (Y i k)) (tt C i j (Y i j)) (tt C i k (Y i k))) := by
  have h3 := h1.trans h2
  have b := bal_sort (pp_mul x hx h1.ne) (pp_mul x hx h3.ne) (pp_mul x hx h2.ne) (mur C i j (Y i j)) (mur C i k (Y i k)) (mur C j i (Y i j)) (mur C j k (Y j k)) (mur C k i (Y i k)) (mur C k j (Y j k))
  have a1 := two_SS C vA vC vD x Y h1.ne' h3.ne'
  have a2 := two_SS C vA vC vD x Y h1.ne h2.ne'
  have a3 := two_SS C vA vC vD x Y h3.ne h2.ne
  rw [hY.symm j i, pp_comm x j i] at a2
  rw [hY.symm k i, hY.symm k j, pp_comm x k i, pp_comm x k j] at a3
  rw [mul_add, mul_add, a1, a2, a3, hY.eq _ _ h1, hY.eq _ _ h2, hY.eq _ _ h3, ← b]
  have y1 : yy x i j k = dt (x j) (x k) - dt (x i) (x j) * dt (x i) (x k) := rfl
  have y2 : yy x j i k = dt (x i) (x k) - dt (x i) (x j) * dt (x j) (x k) := by unfold yy; rw [dt_comm (x j) (x i)]
  have y3 : yy x k i j = dt (x i) (x j) - dt (x i) (x k) * dt (x j) (x k) := by unfold yy; rw [dt_comm (x k) (x i), dt_comm (x k) (x j)]
  rw [yy_diag _ hx.1, yy_diag _ hx.1, yy_diag _ hx.1, yy_diag _ hx.1, yy_diag _ hx.1, yy_diag _ hx.1, y1, y2, y3, dt_comm (x j) (x i), dt_comm (x k) (x i), dt_comm (x k) (x j)]
  unfold RT
  have e : ∀ u v w : ℝ, yR (2 ^ 23 * u) (2 ^ 23 * v) (2 ^ 23 * w) = 2 ^ 46 * (u - v * w) := fun u v w => by unfold yR; ring
  have e' : ∀ u : ℝ, 2 ^ 46 - (2 ^ 23 * u) ^ 2 = 2 ^ 46 * (1 - u ^ 2) := fun u => by ring
  rw [e, e, e, e', e', e']
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- the Gram determinant of three points -/
theorem det_nonneg (hx : IsMinimizer x) (hY : InBox C x Y) {i j k : Fin 11} (h1 : i < j) (h2 : j < k) :
    0 ≤ det3 (tt C i j (Y i j)) (tt C i k (Y i k)) (tt C j k (Y j k)) := by
  rw [hY.eq _ _ h1, hY.eq _ _ h2, hY.eq _ _ (h1.trans h2)]
  have c := sum_mul_sq_le_sq_mul_sq univ (HE.pr x i j) (HE.pr x i k)
  rw [← yy_pr hx.1] at c
  have e : ∀ a, ∑ b, HE.pr x i a b ^ 2 = 1 - dt (x i) (x a) ^ 2 := fun a => by
    rw [← yy_diag x hx.1, yy_pr hx.1]; exact sum_congr rfl fun b _ => by ring
  rw [e, e] at c
  unfold yy at c
  unfold det3
  nlinarith [c]

/-! ## The pairs -/

theorem pair_eq (hx : IsMinimizer x) {i j : Fin 11} (hY : InBox C x Y) (h : i < j) :
    SS C vA vC vD x Y i j j + 2 * SS C vA vC vD x Y i i j + SS C vA vC vD x Y j i i + 2 * SS C vA vC vD x Y j j i
      = 2 ^ 92 * (dAr C.na (vA i) i j (Y i j) + dAr C.na (vA j) j i (Y i j)) + 2 ^ 46 * ((2 ^ 46 - tt C i j (Y i j) ^ 2) * (dCr C.nc (vC i) j (Y i j) + dCr C.nc (vC j) i (Y i j)))
        + (2 ^ 46 - tt C i j (Y i j) ^ 2) ^ 2 * (gr C.nd (vD i) j j + gr C.nd (vD j) i i)
        + 2 ^ 56 * (pp x i j ^ 2 * ((2 ^ 46 - tt C i j (Y i j) ^ 2) * (mur C i j (Y i j) + mur C j i (Y i j)))) := by
  have key : ∀ i j : Fin 11, i ≠ j → SS C vA vC vD x Y i j j + 2 * SS C vA vC vD x Y i i j = 2 ^ 92 * dAr C.na (vA i) i j (Y i j)
      + 2 ^ 92 * ((1 - dt (x i) (x j) ^ 2) * dCr C.nc (vC i) j (Y i j)) + 2 ^ 92 * ((1 - dt (x i) (x j) ^ 2) ^ 2 * gr C.nd (vD i) j j)
      + 2 ^ 102 * (pp x i j ^ 2 * ((1 - dt (x i) (x j) ^ 2) * mur C i j (Y i j))) := by
    intro i j hij
    unfold SS balF UA UC dAr dCr gr
    simp only [yy_root hx.1, yy_diag _ hx.1, if_true, if_neg hij.symm, true_or, or_self, if_false, mul_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, sum_const_zero, add_zero]
    have e1 : ∑ q ∈ range C.na, ((vA i q (2 * j) : ℝ) + vA i q (2 * j + 1) * Y i j) * Y i j * (((vA i q (2 * j) : ℝ) + vA i q (2 * j + 1) * Y i j) * Y i j)
        = (∑ q ∈ range C.na, (vA i q (2 * j) : ℝ) * vA i q (2 * j)) * Y i j ^ 2 + 2 * (∑ q ∈ range C.na, (vA i q (2 * j) : ℝ) * vA i q (2 * j + 1)) * Y i j ^ 3
          + (∑ q ∈ range C.na, (vA i q (2 * j + 1) : ℝ) * vA i q (2 * j + 1)) * Y i j ^ 4 := by
      simp only [mul_sum, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun q _ => by ring
    have e2 : ∑ q ∈ range C.na, (vA i q (2 * i) : ℝ) * (((vA i q (2 * j) : ℝ) + vA i q (2 * j + 1) * Y i j) * Y i j)
        = (∑ q ∈ range C.na, (vA i q (2 * i) : ℝ) * vA i q (2 * j)) * Y i j + (∑ q ∈ range C.na, (vA i q (2 * i) : ℝ) * vA i q (2 * j + 1)) * Y i j ^ 2 := by
      simp only [sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun q _ => by ring
    have e3 : ∑ q ∈ range C.nc, ((vC i q (2 * j) : ℝ) + vC i q (2 * j + 1) * Y i j) * ((vC i q (2 * j) : ℝ) + vC i q (2 * j + 1) * Y i j) * (1 - dt (x i) (x j) ^ 2)
        = (1 - dt (x i) (x j) ^ 2) * ((∑ q ∈ range C.nc, (vC i q (2 * j) : ℝ) * vC i q (2 * j)) + 2 * (∑ q ∈ range C.nc, (vC i q (2 * j) : ℝ) * vC i q (2 * j + 1)) * Y i j
          + (∑ q ∈ range C.nc, (vC i q (2 * j + 1) : ℝ) * vC i q (2 * j + 1)) * Y i j ^ 2) := by
      simp only [mul_sum, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun q _ => by ring
    rw [e1, e2, e3, ← sum_mul]
    generalize ∑ q ∈ range C.na, (vA i q (2 * j) : ℝ) * vA i q (2 * j) = A1
    generalize ∑ q ∈ range C.na, (vA i q (2 * j) : ℝ) * vA i q (2 * j + 1) = A2
    generalize ∑ q ∈ range C.na, (vA i q (2 * j + 1) : ℝ) * vA i q (2 * j + 1) = A3
    generalize ∑ q ∈ range C.na, (vA i q (2 * i) : ℝ) * vA i q (2 * j) = A4
    generalize ∑ q ∈ range C.na, (vA i q (2 * i) : ℝ) * vA i q (2 * j + 1) = A5
    ring
  have k1 := key i j h.ne
  have k2 := key j i h.ne'
  rw [hY.symm j i, dt_comm (x j) (x i), pp_comm x j i] at k2
  rw [hY.eq i j h]
  linear_combination k1 + k2

end forms

/-! ## The main theorem -/

section main
variable (C) (gq : ℕ → ℕ → ℕ → ℕ) (x : Fin 11 → Fin 4 → ℝ) (Y : Fin 11 → Fin 11 → ℝ)

/-- the share of the pair number `r` in the triple `a < b < c` -/
noncomputable def sF (y P : ℝ) (a b c r : ℕ) : ℝ :=
  sh4r (E0 C gq a b c) (sOf r) y - 2 ^ 183 * (y + y ^ 2 + y ^ 3 + y ^ 4) + (P * (dz (E1 C a b c r) + 5 * 2 ^ C.k1) + P ^ 2 * (dz (E2 C a b c r) + 5 * 2 ^ C.k2))

noncomputable def PP (i j k : Fin 11) : ℝ := if i < j then thF 0 (sF C gq (Y i j) (pp x i j)) i j k else thF 0 (sF C gq (Y i j) (pp x i j)) j i k

theorem PP_symm (hY : ∀ i j, Y i j = Y j i) (i j k : Fin 11) : PP C gq x Y i j k = PP C gq x Y j i k := by
  unfold PP
  rw [hY j i, pp_comm x j i]
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos h, if_neg h.asymm]
  · rw [h]
  · rw [if_neg h.asymm, if_pos h]

theorem PP_tri {i j k : Fin 11} (h1 : i < j) (h2 : j < k) : PP C gq x Y i j k = sF C gq (Y i j) (pp x i j) i j k 0 ∧ PP C gq x Y i k j = sF C gq (Y i k) (pp x i k) i j k 1
    ∧ PP C gq x Y j k i = sF C gq (Y j k) (pp x j k) i j k 2 := by
  have a : (i : ℕ) < j := h1
  have b : (j : ℕ) < k := h2
  refine ⟨?_, ?_, ?_⟩
  · unfold PP thF
    rw [if_pos h1, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · unfold PP thF
    rw [if_pos (h1.trans h2), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  · unfold PP thF
    rw [if_pos h2, if_pos a]

theorem PP_sum {i j : Fin 11} (h : i < j) : (∑ k, if i ≠ k ∧ j ≠ k then PP C gq x Y i j k else 0)
    = ∑ k ∈ range 11, thF 0 (fun a b c r => sh4r (E0 C gq a b c) (sOf r) (Y i j) - 2 ^ 183 * (Y i j + Y i j ^ 2 + Y i j ^ 3 + Y i j ^ 4)) i j k
      + (pp x i j * QR (E1 C) C.k1 i j + pp x i j ^ 2 * QR (E2 C) C.k2 i j) := by
  have e1 : ∀ k : Fin 11, (if i ≠ k ∧ j ≠ k then PP C gq x Y i j k else 0) = thF 0 (sF C gq (Y i j) (pp x i j)) i j k := fun k => by
    unfold PP
    rw [if_pos h]
    by_cases hk : i ≠ k ∧ j ≠ k
    · rw [if_pos hk]
    · rw [if_neg hk]
      unfold thF
      have h' : (i : ℕ) < j := h
      by_cases h1 : i = k
      · rw [← h1, if_neg (lt_irrefl _), if_pos rfl]
      · have h2 : j = k := by by_contra h2; exact hk ⟨h1, h2⟩
        rw [← h2, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  rw [sum_congr rfl fun k _ => e1 k, Fin.sum_univ_eq_sum_range (fun k => thF 0 (sF C gq (Y i j) (pp x i j)) i j k) 11]
  have m : ∀ (a : ℝ) (f : ℕ → ℕ → ℕ → ℕ → ℝ), a * ∑ k ∈ range 11, thF 0 f i j k = ∑ k ∈ range 11, thF 0 (fun p q u r => a * f p q u r) i j k := fun a f => by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    unfold thF
    split_ifs <;> simp
  unfold QR
  rw [m, m, third_add, third_add]
  rfl

theorem pur_eq (e : ℕ) (a b c : ℝ) : pur pure0e e ![a, b, c] = dz e + (sh4r e (sOf 0) a - 2 ^ 183 * (a + a ^ 2 + a ^ 3 + a ^ 4)) + (sh4r e (sOf 1) b - 2 ^ 183 * (b + b ^ 2 + b ^ 3 + b ^ 4))
    + (sh4r e (sOf 2) c - 2 ^ 183 * (c + c ^ 2 + c ^ 3 + c ^ 4)) := by
  have l : pure0e.map (fun q => (((dg 184 e (sl PT q) : ℕ) : ℝ) - 2 ^ 183) * mr ![a, b, c] q)
      = [((dg 184 e 0 : ℕ) : ℝ) - 2 ^ 183, (((dg 184 e 192 : ℕ) : ℝ) - 2 ^ 183) * a, (((dg 184 e 384 : ℕ) : ℝ) - 2 ^ 183) * a ^ 2, (((dg 184 e 576 : ℕ) : ℝ) - 2 ^ 183) * a ^ 3, (((dg 184 e 768 : ℕ) : ℝ) - 2 ^ 183) * a ^ 4,
        (((dg 184 e 2112 : ℕ) : ℝ) - 2 ^ 183) * b, (((dg 184 e 4224 : ℕ) : ℝ) - 2 ^ 183) * b ^ 2, (((dg 184 e 6336 : ℕ) : ℝ) - 2 ^ 183) * b ^ 3, (((dg 184 e 8448 : ℕ) : ℝ) - 2 ^ 183) * b ^ 4,
        (((dg 184 e 2880 : ℕ) : ℝ) - 2 ^ 183) * c, (((dg 184 e 5760 : ℕ) : ℝ) - 2 ^ 183) * c ^ 2, (((dg 184 e 8640 : ℕ) : ℝ) - 2 ^ 183) * c ^ 3, (((dg 184 e 11520 : ℕ) : ℝ) - 2 ^ 183) * c ^ 4] := by
    simp [pure0e, mr, sl, PT]
  unfold pur
  rw [l]
  have s0 : sOf 0 = 192 := rfl
  have s1 : sOf 1 = 2112 := rfl
  have s2 : sOf 2 = 2880 := rfl
  unfold sh4r dz
  rw [s0, s1, s2]
  simp only [List.sum_cons, List.sum_nil, Nat.mul_eq, Nat.reduceMul]
  ring

theorem par_of (h : parOk C = true) : Par C ∧ ∀ i j, i < j → j < 11 → boxOk C i j := by
  unfold parOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h0, ⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, ⟨h7, h8⟩, h9, h10, h11⟩ := h
  refine ⟨⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5, Nat.le_of_ble_eq_true h6,
    Nat.le_of_ble_eq_true h7, Nat.le_of_ble_eq_true h8, Nat.le_of_ble_eq_true h9, Nat.le_of_ble_eq_true h10, Nat.le_of_ble_eq_true h11⟩, fun i j hij hj => ?_⟩
  have h12 := allN_iff _ _ (allN_iff _ _ h0 j hj) i hij
  unfold boxOkB at h12
  rw [Bool.and_eq_true] at h12
  exact ⟨Nat.le_of_ble_eq_true h12.1, (Nat.le_of_ble_eq_true h12.2).trans (by norm_num)⟩

theorem pairs_cast (f : ℕ → ℕ → ℕ) : ((pairs f : ℕ) : ℝ) = ∑ j ∈ range 11, ∑ i ∈ range j, (f i j : ℝ) := by
  unfold pairs
  rw [sumN_eq]
  push_cast
  exact sum_congr rfl fun j _ => by rw [sumN_eq]; push_cast; rfl

theorem trips_cast (f : ℕ → ℕ → ℕ → ℕ) : ((trips f : ℕ) : ℝ) = ∑ k ∈ range 11, ∑ j ∈ range k, ∑ i ∈ range j, (f i j k : ℝ) := by
  unfold trips
  rw [sumN_eq]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rw [sumN_eq]
  push_cast
  exact sum_congr rfl fun j _ => by rw [sumN_eq]; push_cast; rfl

theorem pairs_const (c : ℝ) : ∑ j ∈ range 11, ∑ _i ∈ range j, c = 55 * c := by
  simp only [sum_const, card_range, nsmul_eq_mul]
  norm_num [sum_range_succ]
  ring

theorem trips_const (c : ℝ) : ∑ k ∈ range 11, ∑ j ∈ range k, ∑ _i ∈ range j, c = 165 * c := by
  simp only [sum_const, card_range, nsmul_eq_mul]
  norm_num [sum_range_succ]
  ring

/-- the test of the constants in real numbers -/
theorem tot_real {vA vC vD : ℕ → ℕ → ℕ → ℤ} (hg : Gr C vA vC vD) {g0 tgt : ℕ} (h : totOk C gq g0 tgt = true) :
    (tgt : ℝ) ≤ ∑ j ∈ range 11, ∑ i ∈ range j, (((cst C i j : ℕ) : ℝ) - 2 ^ 183) - ∑ i ∈ range 11, 2 ^ 92 * gr C.na (vA i) (2 * i) (2 * i)
      - ∑ k ∈ range 11, ∑ j ∈ range k, ∑ i ∈ range j, (dz (E0 C gq i j k) + 22 * 2 ^ C.k0) - ((g0 : ℝ) - 2 ^ 183) := by
  have h1 := Nat.le_of_ble_eq_true h
  have h2 : ((_ : ℕ) : ℝ) ≤ ((_ : ℕ) : ℝ) := Nat.cast_le.mpr h1
  simp only [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul] at h2
  have sh : ∀ a b : ℕ, ((Nat.shiftLeft a b : ℕ) : ℝ) = a * 2 ^ b := fun a b => by
    show (((a <<< b : ℕ)) : ℝ) = _
    rw [Nat.shiftLeft_eq]; push_cast; rfl
  simp only [sh] at h2
  rw [pairs_cast, trips_cast, sumN_eq] at h2
  have e1 : ((∑ i ∈ range 11, g2 (GA C i) (2 * i) (2 * i) : ℕ) : ℝ) = 11 * 2 ^ 77 + ∑ i ∈ range 11, gr C.na (vA i) (2 * i) (2 * i) := by
    push_cast
    rw [sum_congr rfl fun i hi => g2_real (hg.ha i) (r := 2 * i) (s := 2 * i) (by have := mem_range.mp hi; omega) (by have := mem_range.mp hi; omega), sum_add_distrib]
    simp
  rw [e1] at h2
  simp only [sum_sub_distrib, sum_add_distrib, pairs_const, trips_const, ← mul_sum]
  unfold dz
  simp only [sum_sub_distrib, trips_const]
  push_cast at h2
  linarith

/-- **The box checker**, with the value of the global form. -/
theorem box_main {gl : ℕ → ℕ → ℕ} {g0 tgt : ℕ} (hck : check C gq gl g0 tgt = true) (G : ℕ → ℕ → ℕ → (Fin 3 → ℝ) → ℝ) (Gl : ℕ → ℕ → ℝ → ℝ)
    (hG : ∀ i j k, i < j → j < k → k < 11 → Den PT (gq i j k) (2 ^ 184) 4 (G i j k)) (hGl : ∀ i j, i < j → j < 11 → Den PN (gl i j) (2 ^ 184) 4 (fun x => Gl i j (x 0)))
    (hx : IsMinimizer x) (hY : InBox C x Y)
:
    (tgt : ℝ) + (∑ i, ∑ j, ∑ k, inc (fun i j k : Fin 11 => G i j k ![Y i j, Y i k, Y j k]) i j k + ∑ i, ∑ j with i < j, Gl (i : Fin 11) (j : Fin 11) (Y i j) + ((g0 : ℝ) - 2 ^ 183))
      ≤ 2 ^ 142 * energy x := by
  unfold check at hck
  simp only [Bool.and_eq_true] at hck
  obtain ⟨c1, c2, c3, c4⟩ := hck
  obtain ⟨hC, hb⟩ := par_of C c1
  obtain ⟨vA, vC, vD, hg⟩ := exists_Gr hC
  have T1 : ∀ i j k, i < j → j < k → k < 11 → triOk C gq i j k = true := fun i j k h1 h2 h3 => allN_iff _ _ (allN_iff _ _ (allN_iff _ _ c2 k h3) j h2) i h1
  have T2 : ∀ i j, i < j → j < 11 → pairOk C gq gl i j = true := fun i j h1 h2 => allN_iff _ _ (allN_iff _ _ c3 j h2) i h1
  have main := labelled_scaled hx.1 (2 ^ 142) (SS C vA vC vD x Y) (PP C gq x Y)
    (fun i j k => (dz (E0 C gq i j k) + 22 * 2 ^ C.k0) - G i j k ![Y i j, Y i k, Y j k]) (fun i j => (((cst C i j : ℕ) : ℝ) - 2 ^ 183) + Gl i j (Y i j))
    (SS_nonneg C vA vC vD x Y hx) (SS_symm C vA vC vD x Y) (PP_symm C gq x Y hY.symm) ?_ ?_
  · have t := tot_real C gq hg c4
    have e1 : ∑ i : Fin 11, SS C vA vC vD x Y i i i = ∑ i ∈ range 11, 2 ^ 92 * gr C.na (vA i) (2 * i) (2 * i) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => 2 ^ 92 * gr C.na (vA i) (2 * i) (2 * i)) 11]
      exact sum_congr rfl fun i _ => SS_const C vA vC vD x Y hx.1 i
    have e2 : ∑ i : Fin 11, ∑ j : Fin 11, ∑ k : Fin 11, inc (fun i j k : Fin 11 => (dz (E0 C gq i j k) + 22 * 2 ^ C.k0) - G i j k ![Y i j, Y i k, Y j k]) i j k
        = ∑ i : Fin 11, ∑ j : Fin 11, ∑ k : Fin 11, inc (fun i j k : Fin 11 => dz (E0 C gq i j k) + 22 * 2 ^ C.k0) i j k
          - ∑ i : Fin 11, ∑ j : Fin 11, ∑ k : Fin 11, inc (fun i j k : Fin 11 => G i j k ![Y i j, Y i k, Y j k]) i j k := by
      simp only [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
      unfold inc
      split_ifs <;> simp
    have e3 := pairs_fin (N := 11) fun i j => ((cst C i j : ℕ) : ℝ) - 2 ^ 183
    have e4 := trips_fin (N := 11) fun i j k => dz (E0 C gq i j k) + 22 * 2 ^ C.k0
    simp only [sum_add_distrib] at main
    simp only [sum_add_distrib] at e4 t
    rw [e1, e2, e3] at main
    linarith
  · intro i j k h1 h2
    have h3 := h1.trans h2
    have i1 : (i : ℕ) < j := h1
    have i2 : (j : ℕ) < k := h2
    have u := tri_spec hC hg i.2 j.2 k.2 (hb i j i1 j.2) (hb i k (i1.trans i2) k.2) (hb j k i2 k.2) (hG i j k i1 i2 k.2) (T1 i j k i1 i2 k.2) (x := ![Y i j, Y i k, Y j k])
      (by intro r; fin_cases r <;> exact hY.le _ _) (gg_pos C x Y hx hY h1) (gg_pos C x Y hx hY h3) (gg_pos C x Y hx hY h2) (det_nonneg C x Y hx hY h1 h2)
      (pp_eq C x Y hx hY h1) (pp_eq C x Y hx hY h3) (pp_eq C x Y hx hY h2)
    obtain ⟨p1, p2, p3⟩ := PP_tri C gq x Y h1 h2
    rw [triple_eq C vA vC vD x Y hx hY h1 h2, p1, p2, p3]
    rw [pur_eq] at u
    unfold sF
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at u ⊢
    linarith
  · intro i j h
    have i1 : (i : ℕ) < j := h
    have v := pair_test hC hg gq i1 j.2 (hb i j i1 j.2) (hGl i j i1 j.2) (T2 i j i1 j.2) (hY.le i j)
    have hP : pp x i j * gg C i j (Y i j) = 2 ^ 23 := by rw [pp_eq C x Y hx hY h]; exact div_mul_cancel₀ _ (gg_pos C x Y hx hY h).ne'
    rw [PP_sum C gq x Y h, pair_eq C vA vC vD x Y hx hY h]
    have w := mul_le_mul_of_nonneg_left v (show 0 ≤ pp x i j ^ 2 / 2 ^ 46 by positivity)
    set P := pp x i j
    set g := gg C i j (Y i j)
    set X := XR C vA vC vD gq (Gl i j) i j (Y i j) with hX
    set Q1 := QR (E1 C) C.k1 i j
    set Q2 := QR (E2 C) C.k2 i j
    have w1 : P ^ 2 / 2 ^ 46 * (g ^ 2 * X + 2 ^ 23 * (g * Q1) + 2 ^ 46 * Q2 + 2 ^ 102 * ((2 ^ 46 - tt C i j (Y i j) ^ 2) * (mur C i j (Y i j) + mur C j i (Y i j))))
        = X + P * Q1 + P ^ 2 * Q2 + 2 ^ 56 * (P ^ 2 * ((2 ^ 46 - tt C i j (Y i j) ^ 2) * (mur C i j (Y i j) + mur C j i (Y i j)))) := by
      linear_combination (X * (P * g + 2 ^ 23) / 2 ^ 46 + P * Q1 / 2 ^ 23) * hP
    have w2 : P ^ 2 / 2 ^ 46 * (2 ^ 164 * g) = 2 ^ 142 * (P / 2) := by linear_combination (2 ^ 118 * P) * hP
    rw [w1, w2] at w
    unfold XR at hX
    rw [hX] at w
    linear_combination w

/-- **The box checker** for a nonnegative global form. -/
theorem box_bound {gl : ℕ → ℕ → ℕ} {g0 tgt : ℕ} (hck : check C gq gl g0 tgt = true) (G : ℕ → ℕ → ℕ → (Fin 3 → ℝ) → ℝ) (Gl : ℕ → ℕ → ℝ → ℝ)
    (hG : ∀ i j k, i < j → j < k → k < 11 → Den PT (gq i j k) (2 ^ 184) 4 (G i j k)) (hGl : ∀ i j, i < j → j < 11 → Den PN (gl i j) (2 ^ 184) 4 (fun x => Gl i j (x 0)))
    (hx : IsMinimizer x) (hY : InBox C x Y)
    (hsum : 0 ≤ ∑ i, ∑ j, ∑ k, inc (fun i j k : Fin 11 => G i j k ![Y i j, Y i k, Y j k]) i j k + ∑ i, ∑ j with i < j, Gl (i : Fin 11) (j : Fin 11) (Y i j) + ((g0 : ℝ) - 2 ^ 183)) :
    (tgt : ℝ) ≤ 2 ^ 142 * energy x := by
  have := box_main C gq x Y hck G Gl hG hGl hx hY
  linarith

/-- the box checker without the global forms -/
theorem box_bound0 {tgt : ℕ} (hck : check0 C tgt = true) (hx : IsMinimizer x) (hY : InBox C x Y) : (tgt : ℝ) ≤ 2 ^ 142 * energy x := by
  have z : ∀ (P : Params) (B d : ℕ), Den P 0 B d (fun _ => 0) := fun P B d => ((Den.const (P := P) 0).mono (Nat.zero_le _) (Nat.zero_le _)).congr fun x => by simp
  refine box_bound C (fun _ _ _ => 0) x Y (gl := fun _ _ => 0) (g0 := Nat.shiftLeft 1 183) hck (fun _ _ _ _ => 0) (fun _ _ _ => 0) (fun _ _ _ _ _ _ => z _ _ _) (fun _ _ _ _ => z _ _ _) hx hY ?_
  have e : ((Nat.shiftLeft 1 183 : ℕ) : ℝ) = 2 ^ 183 := by rw [show Nat.shiftLeft 1 183 = 2 ^ 183 from Nat.one_shiftLeft _]; exact Nat.cast_pow 2 183 |>.trans (by norm_num)
  rw [e]
  simp [inc]

end main

/-! ## Boxes for the inner products -/

/-- the inner products lie in the box of the certificate: `|D (1 + t) - c| ≤ h` -/
def inBox (C : Cert) (x : Fin 11 → Fin 4 → ℝ) : Prop :=
  ∀ i j : Fin 11, i < j → |2 ^ 23 * (1 + dt (x i) (x j)) - ((cc C i j : ℕ) : ℝ)| ≤ ((hh C i j : ℕ) : ℝ)

theorem exists_InBox {x : Fin 11 → Fin 4 → ℝ} (h : inBox C x) : ∃ Y, InBox C x Y := by
  have h1 : ∀ i j : Fin 11, i < j → ∃ y : ℝ, |y| ≤ 1 ∧ tt C i j y = 2 ^ 23 * dt (x i) (x j) := by
    intro i j hij
    have h2 := h i j hij
    unfold tt
    rcases Nat.eq_zero_or_pos (hh C i j) with h0 | h0
    · refine ⟨0, by simp, ?_⟩
      rw [h0] at h2 ⊢
      have h3 : 2 ^ 23 * (1 + dt (x i) (x j)) - ((cc C i j : ℕ) : ℝ) = 0 := by simpa using h2
      push_cast
      linarith
    · have h4 : (0 : ℝ) < (hh C i j : ℕ) := by exact_mod_cast h0
      refine ⟨(2 ^ 23 * (1 + dt (x i) (x j)) - ((cc C i j : ℕ) : ℝ)) / ((hh C i j : ℕ) : ℝ), ?_, ?_⟩
      · rw [abs_div, abs_of_pos h4, div_le_one h4]; exact h2
      · rw [mul_div_cancel₀ _ h4.ne']; ring
  choose! y y1 y2 using h1
  refine ⟨fun i j => if i < j then y i j else if j < i then y j i else 0, ⟨fun i j => ?_, fun i j => ?_, fun i j hij => ?_⟩⟩
  · rcases lt_trichotomy i j with h | h | h
    · simp only [if_pos h, if_neg h.asymm]
    · simp only [h]
    · simp only [if_pos h, if_neg h.asymm]
  · show |if i < j then y i j else if j < i then y j i else 0| ≤ 1
    split_ifs with a b
    · exact y1 i j a
    · exact y1 j i b
    · simp
  · simp only [if_pos hij]; exact y2 i j hij

/-- **A certificate that passes the check bounds the energy of the minimizers in its box.** -/
theorem box_energy {tgt : ℕ} (hck : check0 C tgt = true) {x : Fin 11 → Fin 4 → ℝ} (hx : IsMinimizer x) (hb : inBox C x) : (tgt : ℝ) / 2 ^ 142 ≤ energy x := by
  obtain ⟨Y, hY⟩ := exists_InBox hb
  rw [div_le_iff₀ (by norm_num)]
  have := box_bound0 C x Y hck hx hY
  linarith

end HE.N11.Box
#print axioms HE.N11.Box.box_energy
#print axioms HE.N11.Box.box_bound
