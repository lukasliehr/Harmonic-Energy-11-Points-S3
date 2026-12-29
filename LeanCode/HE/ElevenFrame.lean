module

public import N11.Critical
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The local lemma for eleven points: orthonormal frames near almost orthonormal vectors

* `gs`: four vectors whose scalar products are the ones of an orthonormal frame up to `ε` are the limit of an orthonormal frame up to `216 ε`.
* `exists_frame`: if four combinations of the points of a configuration are such vectors, then an orthogonal map moves the configuration
  close to the scalar products with these combinations, and the points span the space.
* `congr_of_gram`: two configurations with equal scalar products that span the space are congruent.
-/

@[expose] public section

namespace HE.L11

open Finset

section gs

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- One step of the orthonormalization. -/
theorem gs_step {k : ℕ} {e : Fin k → V} (he : Orthonormal ℝ e) (S : Submodule ℝ V) (heS : ∀ i, e i ∈ S) {Y : V} (hY : Y ∈ S) {A β : ℝ}
    (hA : ∑ i, |inner ℝ (e i) Y| ≤ A) (hβ : |‖Y‖ - 1| ≤ β) (hs : A + β < 1) :
    ∃ f ∈ S, ‖f‖ = 1 ∧ (∀ i, inner ℝ (e i) f = 0) ∧ ‖f - Y‖ ≤ 2 * A + β := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∑ i, inner ℝ (e i) Y • e i := ⟨_, rfl⟩
  have nZ : ‖Z‖ ≤ A := by
    rw [hZ]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => ?_).trans hA)
    rw [norm_smul, he.1 i, mul_one, Real.norm_eq_abs]
  obtain ⟨W, hW⟩ : ∃ W, W = Y - Z := ⟨_, rfl⟩
  have b1 := abs_le.1 hβ
  have n1 : ‖W‖ ≤ ‖Y‖ + ‖Z‖ := by rw [hW]; exact norm_sub_le _ _
  have n2 : ‖Y‖ - ‖Z‖ ≤ ‖W‖ := by rw [hW]; exact norm_sub_norm_le _ _
  have n0 : 0 < ‖W‖ := by linarith
  have oW : ∀ i, inner ℝ (e i) W = 0 := by
    intro i
    rw [hW, inner_sub_right, hZ, inner_sum, sum_eq_single i]
    · rw [inner_smul_right, real_inner_self_eq_norm_sq, he.1 i]; ring
    · intro j _ hj; rw [inner_smul_right, he.2 hj.symm, mul_zero]
    · intro h; exact absurd (mem_univ i) h
  refine ⟨‖W‖⁻¹ • W, ?_, ?_, ?_, ?_⟩
  · refine S.smul_mem _ ?_
    rw [hW, hZ]
    exact S.sub_mem hY (S.sum_mem fun i _ => S.smul_mem _ (heS i))
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0.ne']
  · intro i; rw [inner_smul_right, oW, mul_zero]
  · have e1 : ‖W‖⁻¹ • W - Y = (‖W‖⁻¹ - 1) • W - Z := by rw [sub_smul, one_smul, hW]; abel
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    have e2 : ‖(‖W‖⁻¹ - 1) • W‖ = |1 - ‖W‖| := by
      rw [norm_smul, Real.norm_eq_abs]
      nth_rewrite 2 [← abs_of_pos n0]
      rw [← abs_mul, sub_mul, inv_mul_cancel₀ n0.ne', one_mul]
    have : |1 - ‖W‖| ≤ A + β := abs_le.2 ⟨by linarith, by linarith⟩
    rw [e2]; linarith

/-- Four almost orthonormal vectors are close to an orthonormal frame. -/
theorem gs {Y : ℕ → V} (S : Submodule ℝ V) (hS : ∀ a < 4, Y a ∈ S) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 10 ^ 6)
    (h : ∀ a < 4, ∀ b < 4, |inner ℝ (Y a) (Y b) - if a = b then 1 else 0| ≤ ε) :
    ∀ k ≤ 4, ∃ e : Fin k → V, Orthonormal ℝ e ∧ (∀ i, e i ∈ S) ∧ ∀ i : Fin k, ‖e i - Y i‖ ≤ 6 ^ (i : ℕ) * ε := by
  intro k
  induction k with
  | zero => exact fun _ => ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro hk
    obtain ⟨e, he, heS, hd⟩ := ih (by omega)
    have hk4 : k < 4 := by omega
    have hβ : |‖Y k‖ - 1| ≤ ε := by
      have := h k hk4 k hk4
      rw [if_pos rfl, real_inner_self_eq_norm_sq] at this
      have e1 : ‖Y k‖ ^ 2 - 1 = (‖Y k‖ - 1) * (‖Y k‖ + 1) := by ring
      rw [e1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ‖Y k‖ + 1)] at this
      nlinarith [abs_nonneg (‖Y k‖ - 1), norm_nonneg (Y k)]
    have nY : ‖Y k‖ ≤ 1 + ε := by have := (abs_le.1 hβ).2; linarith
    have hi : ∀ i : Fin k, |inner ℝ (e i) (Y k)| ≤ ε + 6 ^ (i : ℕ) * ε * (1 + ε) := by
      intro i
      have e1 : inner ℝ (e i) (Y k) = inner ℝ (Y i) (Y k) + inner ℝ (e i - Y i) (Y k) := by rw [inner_sub_left]; ring
      have a := h i (by omega) k hk4
      rw [if_neg (by omega), sub_zero] at a
      have b := abs_real_inner_le_norm (e i - Y i) (Y k)
      rw [e1]
      refine (abs_add_le _ _).trans (add_le_add a (b.trans ?_))
      exact mul_le_mul (hd i) nY (norm_nonneg _) (by positivity)
    have hA : ∑ i, |inner ℝ (e i) (Y k)| ≤ ∑ i : Fin k, (ε + 6 ^ (i : ℕ) * ε * (1 + ε)) := sum_le_sum fun i _ => hi i
    have hA' : 2 * (∑ i : Fin k, (ε + 6 ^ (i : ℕ) * ε * (1 + ε))) + ε ≤ 6 ^ k * ε := by
      have ee : ε * ε ≤ ε / 10 ^ 6 := by nlinarith
      interval_cases k
      · simp
      · simp [Fin.sum_univ_succ]; nlinarith
      · simp [Fin.sum_univ_succ]; nlinarith
      · simp [Fin.sum_univ_succ]; nlinarith
    have hk6 : (6 : ℝ) ^ k * ε ≤ 216 * ε := by
      refine mul_le_mul_of_nonneg_right ?_ h0
      calc (6 : ℝ) ^ k ≤ 6 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
        _ = 216 := by norm_num
    have hA0 : 0 ≤ ∑ i : Fin k, (ε + 6 ^ (i : ℕ) * ε * (1 + ε)) := sum_nonneg fun i _ => by positivity
    obtain ⟨f, hfS, nf, of, df⟩ := gs_step he S heS (hS k hk4) hA hβ (by linarith)
    refine ⟨Fin.snoc e f, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact nf
      · rw [Fin.snoc_castSucc]; exact he.1 i
    · intro i j
      refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc, real_inner_comm]; exact of j
      · intro _; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact of i
      · intro h; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact he.2 fun h' => h (by rw [h'])
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact hfS
      · rw [Fin.snoc_castSucc]; exact heS i
    · intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last, Fin.val_last]; exact df.trans hA'
      · rw [Fin.snoc_castSucc, Fin.val_castSucc]; exact hd i

end gs

/-! ## Configurations -/

variable {N : ℕ}

theorem dt_comb (x : Fin N → Fin 4 → ℝ) (p q : Fin N → ℝ) : ∑ a, (∑ i, p i * x i a) * (∑ j, q j * x j a) = ∑ i, ∑ j, p i * q j * dt (x i) (x j) := by
  simp only [sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [dt, mul_sum]
  exact sum_congr rfl fun a _ => by ring

/-- Two configurations with the same scalar products are congruent. -/
theorem congr_of_gram {x y : Fin N → Fin 4 → ℝ} (h : ∀ i j, dt (x i) (x j) = dt (y i) (y j)) (hs : ∀ v : Fin 4 → ℝ, ∃ g : Fin N → ℝ, ∀ a, ∑ i, g i * x i a = v a) :
    ∃ U ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∀ i, y i = U.mulVec (x i) := by
  choose g hg using fun b : Fin 4 => hs (Pi.single b 1)
  have tr : ∀ p q : Fin N → ℝ, ∑ a, (∑ i, p i * y i a) * (∑ j, q j * y j a) = ∑ a, (∑ i, p i * x i a) * (∑ j, q j * x j a) := fun p q => by
    rw [dt_comb, dt_comb]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h]
  have zr : ∀ p : Fin N → ℝ, (∀ a, ∑ i, p i * x i a = 0) → ∀ a, ∑ i, p i * y i a = 0 := by
    intro p hp a
    have e := tr p p
    simp only [hp, mul_zero, sum_const_zero] at e
    have := (sum_eq_zero_iff_of_nonneg fun a _ => mul_self_nonneg (∑ i, p i * y i a)).1 e a (mem_univ a)
    exact mul_self_eq_zero.1 this
  refine ⟨Matrix.of fun a b => ∑ i, g b i * y i a, ?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff']
    ext b c
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [tr]
    simp only [hg, Matrix.one_apply, Pi.single_apply]
    rw [sum_eq_single b]
    · simp [eq_comm]
    · intro a _ ha; rw [if_neg ha, zero_mul]
    · intro h; exact absurd (mem_univ b) h
  · intro j
    funext a
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.of_apply]
    have z := zr (fun i => (∑ b, x j b * g b i) - if i = j then 1 else 0) (fun c => by
      simp only [sub_mul, sum_sub_distrib, sum_mul]
      rw [sum_comm]
      have : ∀ b, ∑ i, x j b * g b i * x i c = x j b * ∑ i, g b i * x i c := fun b => by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
      simp only [this, hg, Pi.single_apply]
      simp) a
    simp only [sub_mul, sum_sub_distrib, sum_mul] at z
    rw [sum_comm] at z
    have e2 : ∑ i, (if i = j then (1 : ℝ) else 0) * y i a = y j a := by simp
    rw [e2, sub_eq_zero] at z
    rw [← z]
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by ring

/-- A configuration with four almost orthonormal combinations. -/
theorem exists_frame {x : Fin N → Fin 4 → ℝ} (hx : OnSphere x) (F : ℕ → Fin N → ℝ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 10 ^ 6)
    (h : ∀ a < 4, ∀ b < 4, |∑ i, ∑ j, F a i * F b j * dt (x i) (x j) - if a = b then 1 else 0| ≤ ε) :
    (∀ v : Fin 4 → ℝ, ∃ g : Fin N → ℝ, ∀ a, ∑ i, g i * x i a = v a) ∧
      ∃ U ∈ Matrix.orthogonalGroup (Fin 4) ℝ, ∀ (j : Fin N) (a : Fin 4), |U.mulVec (x j) a - ∑ i, F a i * dt (x i) (x j)| ≤ 216 * ε := by
  obtain ⟨z, hz⟩ : ∃ z : Fin N → EuclideanSpace ℝ (Fin 4), z = fun i => WithLp.toLp 2 (x i) := ⟨_, rfl⟩
  have hz' : ∀ i a, z i a = x i a := fun i a => by rw [hz]
  have inn : ∀ u v : EuclideanSpace ℝ (Fin 4), inner ℝ u v = ∑ a, u a * v a := fun u v => by
    rw [PiLp.inner_apply]; exact sum_congr rfl fun a _ => by simp [mul_comm]
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → EuclideanSpace ℝ (Fin 4), Y = fun a => ∑ i, F a i • z i := ⟨_, rfl⟩
  have hY' : ∀ a b, Y a b = ∑ i, F a i * x i b := fun a b => by
    rw [hY]; dsimp only
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    exact sum_congr rfl fun i _ => by rw [PiLp.smul_apply, hz', smul_eq_mul]
  obtain ⟨e, he, heS, hd⟩ := gs (Submodule.span ℝ (Set.range z)) (Y := Y)
    (fun a _ => by rw [hY]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)) h0 h1
    (fun a ha b hb => by rw [inn]; simp only [hY']; rw [dt_comb]; exact h a ha b hb) 4 le_rfl
  have oE : (Matrix.of fun a b => e a b) * star (Matrix.of fun a b => e a b) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext a b
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [← inn, Matrix.one_apply]
    split_ifs with hab
    · rw [hab, real_inner_self_eq_norm_sq, he.1 b]; norm_num
    · exact he.2 hab
  have oE' : star (Matrix.of fun a b => e a b) * (Matrix.of fun a b => e a b) = (1 : Matrix (Fin 4) (Fin 4) ℝ) := mul_eq_one_comm.1 oE
  refine ⟨fun v => ?_, Matrix.of fun a b => e a b, (Matrix.mem_orthogonalGroup_iff _ _).2 oE, fun j a => ?_⟩
  · choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun ℝ).1 (heS a)
    refine ⟨fun i => ∑ a, (∑ b, e a b * v b) * c a i, fun d => ?_⟩
    have e1 : ∀ a, e a d = ∑ i, c a i * x i d := fun a => by
      rw [← hc a, WithLp.ofLp_sum, Finset.sum_apply]
      exact sum_congr rfl fun i _ => by rw [PiLp.smul_apply, hz', smul_eq_mul]
    have e2 : ∑ a, (∑ b, e a b * v b) * e a d = v d := by
      have e3 : ∀ b, ∑ a, e a b * e a d = if b = d then 1 else 0 := fun b => by
        have := congrFun (congrFun oE' b) d
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, Matrix.one_apply] at this
        exact this
      simp only [sum_mul]
      rw [sum_comm]
      have : ∀ b, ∑ a, e a b * v b * e a d = v b * ∑ a, e a b * e a d := fun b => by rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
      simp only [this, e3]
      simp
    rw [← e2]
    simp only [sum_mul, e1, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring
  · have e1 : (Matrix.of fun a b => e a b).mulVec (x j) a = inner ℝ (e a) (z j) := by
      rw [inn, Matrix.mulVec, dotProduct]
      exact sum_congr rfl fun b _ => by rw [hz']; rfl
    have e2 : ∑ i, F a i * dt (x i) (x j) = inner ℝ (Y a) (z j) := by
      rw [inn]
      simp only [hY', hz', dt, mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun b _ => sum_congr rfl fun i _ => by ring
    rw [e1, e2, ← inner_sub_left]
    have nz : ‖z j‖ = 1 := by
      have : ‖z j‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, inn, ← hx j]
        exact sum_congr rfl fun b _ => by rw [hz']; ring
      nlinarith [norm_nonneg (z j)]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [nz, mul_one]
    refine (hd a).trans (mul_le_mul_of_nonneg_right ?_ h0)
    calc (6 : ℝ) ^ (a : ℕ) ≤ 6 ^ 3 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 216 := by norm_num

end HE.L11
