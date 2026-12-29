module

public import HE.ElevenLocal

/-!
# The local lemma for eleven points: two solutions near the centre are equal

`Crt.unique`: the difference `d` of two solutions solves the linear part of the equations up to an error of `3/100` of its largest entry, and the rows
`κ`, `μ` invert the linear part.
-/

@[expose] public section

namespace HE.L11

open Finset

theorem card_oth' : ∀ i < 11, ∀ j < 11, i ≠ j → (oth 11 i j).card = 9 := by decide
theorem card_Ed : (Ed 11).card = 55 := by decide

theorem UK_le {κ x : ℕ → ℕ → ℝ} (hκ : ∀ i k, |κ i k| ≤ 64) {m : ℝ} (hx : ∀ i < 11, ∀ j < 11, i ≠ j → |x i j| ≤ m) {i j : ℕ} (hi : i < 11) (hj : j < 11) (hij : i ≠ j) :
    |UK 11 κ x i j| ≤ 2304 * m := by
  unfold UK
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ oth 11 i j, |(κ i k - κ j k) * (x j k - x i k)| ≤ 256 * m := by
    intro k hk
    rw [oth, mem_filter, mem_range] at hk
    have a1 := abs_le.1 (hκ i k); have a2 := abs_le.1 (hκ j k)
    have b1 := hx i hi k hk.1 hk.2.1.symm; have b2 := hx j hj k hk.1 hk.2.2.symm
    rw [abs_mul]
    calc _ ≤ 128 * (2 * m) := mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
  rw [card_oth' i hi j hj hij, nsmul_eq_mul]; push_cast; ring

theorem VK_le {κ x : ℕ → ℕ → ℝ} (hκ : ∀ i k, |κ i k| ≤ 64) {m : ℝ} (hx : ∀ i < 11, ∀ j < 11, i ≠ j → |x i j| ≤ m) {i j : ℕ} (hi : i < 11) (hj : j < 11) (hij : i ≠ j) :
    |VK 11 κ x i j| ≤ 1152 * m := by
  unfold VK
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ oth 11 i j, |κ i k * x i k + κ j k * x j k| ≤ 128 * m := by
    intro k hk
    rw [oth, mem_filter, mem_range] at hk
    have b1 := hx i hi k hk.1 hk.2.1.symm; have b2 := hx j hj k hk.1 hk.2.2.symm
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have c1 := mul_le_mul (hκ i k) b1 (abs_nonneg _) (by norm_num)
    have c2 := mul_le_mul (hκ j k) b2 (abs_nonneg _) (by norm_num)
    linarith
  refine (sum_le_card_nsmul _ _ _ this).trans (le_of_eq ?_)
  rw [card_oth' i hi j hj hij, nsmul_eq_mul]; push_cast; ring

theorem abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem three (a b l : ℕ → ℕ → ℝ) (ha : SE 11 a = 0) (hb : SE 11 b = 0) : SE 11 l = -1 * SE 11 (fun i j => a i j + (-1 * b i j + -1 * l i j)) := by
  rw [SE_add a, SE_add (fun i j => -1 * b i j), SE_mul, SE_mul, ha, hb]; ring

/-- The error of the linear part for one pair. -/
theorem pair_err {s U V Uc Vc Ud Vd p p' P d M : ℝ} (hs : |s| ≤ 128) (hU : |U - Uc| ≤ 2304 * (5 / 10 ^ 10)) (hV : |V - Vc| ≤ 1152 * (5 / 10 ^ 10)) (hUc : |Uc| ≤ 2304)
    (hVc : |Vc| ≤ 1152) (hUd : |Ud| ≤ 2304 * M) (hVd : |Vd| ≤ 1152 * M) (hd : |d| ≤ M) (hP : |P| ≤ 5 / 3) (hp : |p - P| ≤ 2 / 10 ^ 9) (hp' : |p' - P| ≤ 2 / 10 ^ 9) :
    |2 * s * (p * p' - P ^ 2) * d + ((p + p') * (p * p') * U - 2 * P ^ 3 * Uc) * d + (p * p' * V - P ^ 2 * Vc) * d + (p' ^ 2 - P ^ 2) * Ud + (p' - P) * Vd| ≤ M / 2000 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hd
  obtain ⟨a, rfl⟩ : ∃ a, p = P + a := ⟨p - P, by ring⟩
  obtain ⟨b, rfl⟩ : ∃ b, p' = P + b := ⟨p' - P, by ring⟩
  obtain ⟨u, rfl⟩ : ∃ u, U = Uc + u := ⟨U - Uc, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, V = Vc + v := ⟨V - Vc, by ring⟩
  rw [add_sub_cancel_left] at hp hp' hU hV
  obtain ⟨e, he⟩ : ∃ e, e = (P + a) * (P + b) - P ^ 2 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = (P + a + (P + b)) * ((P + a) * (P + b)) - 2 * P ^ 3 := ⟨_, rfl⟩
  have tri3 : ∀ x y z : ℝ, |x + y + z| ≤ |x| + |y| + |z| := fun x y z => (abs_add_le _ _).trans (by linarith [abs_add_le x y])
  have e1 : |e| ≤ 7 / 10 ^ 9 := by
    have : e = P * a + P * b + a * b := by rw [he]; ring
    rw [this]
    have := tri3 (P * a) (P * b) (a * b)
    linarith [abs_mul_le hP hp, abs_mul_le hP hp', abs_mul_le hp hp']
  have p2 : |P ^ 2| ≤ 25 / 9 := by rw [sq]; exact (abs_mul_le hP hP).trans (by norm_num)
  have p3 : |2 * P ^ 3| ≤ 10 := by
    have : 2 * P ^ 3 = 2 * (P * P ^ 2) := by ring
    rw [this, abs_mul, abs_two]; linarith [abs_mul_le hP p2]
  have ab : |a + b| ≤ 4 / 10 ^ 9 := (abs_add_le _ _).trans (by linarith)
  have f1 : |f| ≤ 4 / 10 ^ 8 := by
    have : f = 2 * (P * e) + (a + b) * P ^ 2 + (a + b) * e := by rw [hf, he]; ring
    rw [this]
    have := tri3 (2 * (P * e)) ((a + b) * P ^ 2) ((a + b) * e)
    rw [abs_mul 2, abs_two] at this
    linarith [abs_mul_le hP e1, abs_mul_le ab p2, abs_mul_le ab e1]
  have g1 : |(P + b) ^ 2 - P ^ 2| ≤ 7 / 10 ^ 9 := by
    have : (P + b) ^ 2 - P ^ 2 = P * b + P * b + b * b := by ring
    rw [this]
    have := tri3 (P * b) (P * b) (b * b)
    linarith [abs_mul_le hP hp', abs_mul_le hp' hp']
  have t1 : |2 * s * e| ≤ 1 / 10 ^ 5 := by rw [mul_assoc, abs_mul, abs_two]; linarith [abs_mul_le hs e1]
  have t2 : |f * Uc + f * u + 2 * P ^ 3 * u| ≤ 2 / 10 ^ 4 := by
    have := tri3 (f * Uc) (f * u) (2 * P ^ 3 * u)
    linarith [abs_mul_le f1 hUc, abs_mul_le f1 hU, abs_mul_le p3 hU]
  have t3 : |e * Vc + e * v + P ^ 2 * v| ≤ 2 / 10 ^ 5 := by
    have := tri3 (e * Vc) (e * v) (P ^ 2 * v)
    linarith [abs_mul_le e1 hVc, abs_mul_le e1 hV, abs_mul_le p2 hV]
  have eq : 2 * s * ((P + a) * (P + b) - P ^ 2) * d + ((P + a + (P + b)) * ((P + a) * (P + b)) * (Uc + u) - 2 * P ^ 3 * Uc) * d + ((P + a) * (P + b) * (Vc + v) - P ^ 2 * Vc) * d
      + ((P + b) ^ 2 - P ^ 2) * Ud + (P + b - P) * Vd = 2 * s * e * d + (f * Uc + f * u + 2 * P ^ 3 * u) * d + (e * Vc + e * v + P ^ 2 * v) * d + (((P + b) ^ 2 - P ^ 2) * Ud + b * Vd) := by
    rw [he, hf]; ring
  rw [eq]
  have s1 := abs_mul_le t1 hd
  have s2 := abs_mul_le t2 hd
  have s3 := abs_mul_le t3 hd
  have s4 := abs_mul_le g1 hUd
  have s5 := abs_mul_le hp' hVd
  refine (abs_add_le _ _).trans ?_
  have := tri3 (2 * s * e * d) ((f * Uc + f * u + 2 * P ^ 3 * u) * d) ((e * Vc + e * v + P ^ 2 * v) * d)
  have := abs_add_le (((P + b) ^ 2 - P ^ 2) * Ud) (b * Vd)
  linarith

section

variable {c P : ℕ → ℕ → ℝ} {S : ℕ → ℕ → ℕ → ℝ} {κ : ℕ × ℕ → ℕ → ℕ → ℝ} {μ : ℕ → ℕ → ℕ → ℝ} (H : Crt c P S κ μ) (hc1 : ∀ i < 11, ∀ j < 11, i ≠ j → |c i j| ≤ 1)

include H

/-- The inverse of the distance. -/
theorem Crt.inv_near {t : ℕ → ℕ → ℝ} (hn : ∀ i < 11, ∀ j < 11, i ≠ j → |t i j - c i j| ≤ 5 / 10 ^ 10) {i j : ℕ} (hi : i < 11) (hj : j < 11) (hij : i ≠ j) :
    0 < 1 - t i j ∧ |(1 - t i j)⁻¹ - P i j| ≤ 2 / 10 ^ 9 := by
  have a := H.Pc i hi j hj hij
  have b := H.P0 i j
  have b' := H.P2 i j
  have x := hn i hi j hj hij
  have x' := abs_le.1 x
  have k : 3 / 5 ≤ 1 - c i j := by
    by_contra h; push Not at h
    have : P i j * (1 - c i j) ≤ P i j * (3 / 5) := mul_le_mul_of_nonneg_left h.le b
    have h0 : 0 < 1 - c i j := by
      by_contra h1; push Not at h1
      have := mul_nonpos_of_nonneg_of_nonpos b h1
      linarith
    have : P i j * (1 - c i j) < 1 := by nlinarith
    linarith
  have k2 : 59 / 100 ≤ 1 - t i j := by linarith
  have k0 : 0 < 1 - t i j := by linarith
  refine ⟨k0, ?_⟩
  have q : (1 - t i j)⁻¹ * (1 - t i j) = 1 := inv_mul_cancel₀ k0.ne'
  have q0 : 0 < (1 - t i j)⁻¹ := inv_pos.2 k0
  generalize (1 - t i j)⁻¹ = p at *
  have q1 : p ≤ 17 / 10 := by nlinarith
  have e : p - P i j = p * P i j * (t i j - c i j) := by linear_combination P i j * q - p * a
  rw [e]
  have : |p * P i j| ≤ 17 / 10 * (5 / 3) := abs_mul_le (by rw [abs_of_pos q0]; exact q1) (by rw [abs_of_nonneg b]; exact b')
  linarith [abs_mul_le this x]

include hc1

/-- One row for the difference of two solutions. -/
theorem Crt.row {κ : ℕ → ℕ → ℝ} (hκ : ∀ i k, |κ i k| ≤ 64) {T : ℕ → ℕ → ℝ} {t t' : ℕ → ℕ → ℝ} (ht : Sym t) (ht' : Sym t') (h1 : ∀ i < 11, t i i = 1) (h1' : ∀ i < 11, t' i i = 1)
    (hb : Bal t) (hb' : Bal t') (hn : ∀ i < 11, ∀ j < 11, i ≠ j → |t i j - c i j| ≤ 5 / 10 ^ 10) (hn' : ∀ i < 11, ∀ j < 11, i ≠ j → |t' i j - c i j| ≤ 5 / 10 ^ 10)
    (hT : SE 11 (fun i j => (Op 11 (eL 11 κ c P) (fun i j k => fL κ P i k j) (fun _ _ => 1) i j - T i j) ^ 2) ≤ (1 / 10 ^ 9) ^ 2) {M : ℝ}
    (hM : ∀ i < 11, ∀ j < 11, i ≠ j → |t i j - t' i j| ≤ M) : |SE 11 fun i j => (t i j - t' i j) * T i j| ≤ 3 / 100 * M := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by norm_num) 1 (by norm_num) (by norm_num))
  obtain ⟨d, hd⟩ : ∃ d : ℕ → ℕ → ℝ, d = fun i j => t i j - t' i j := ⟨_, rfl⟩
  have hds : Sym d := fun i j => by rw [hd]; dsimp only; rw [ht i j, ht' i j]
  have dM : ∀ i < 11, ∀ j < 11, i ≠ j → |d i j| ≤ M := by rw [hd]; exact hM
  have b1 := base ht h1 (fun i hi j hj hij h => by have := (H.inv_near hn hi hj hij).1; rw [h] at this; norm_num at this) hb κ
  have b2 := base ht' h1' (fun i hi j hj hij h => by have := (H.inv_near hn' hi hj hij).1; rw [h] at this; norm_num at this) hb' κ
  have o1 : ∀ i j, Op 11 (eL 11 κ c P) (fL κ P) d i j = eL 11 κ c P i j * d i j + P i j ^ 2 * UK 11 κ d i j + P i j * VK 11 κ d i j := fun i j =>
    op_of H.hP _ (fun i j => P i j ^ 2) P (fun i j => by dsimp only; rw [H.hP i j]) H.hP d i j
  have h2 : SE 11 (fun i j => Op 11 (eL 11 κ c P) (fL κ P) d i j) = SE 11 (fun i j => d i j * Op 11 (eL 11 κ c P) (fun i j k => fL κ P i k j) (fun _ _ => 1) i j) := by
    rw [← SE_op hds (z := fun _ _ => 1) (fun _ _ => rfl)]
    exact SE_congr fun i j _ _ _ => (one_mul _).symm
  have cM : ∀ i < 11, ∀ j < 11, i ≠ j → |c i j| ≤ 1 := hc1
  -- the error of the linear part
  have h3 : |SE 11 (fun i j => Op 11 (eL 11 κ c P) (fL κ P) d i j)| ≤ 55 * (M / 2000) := by
    have e : SE 11 (fun i j => Op 11 (eL 11 κ c P) (fL κ P) d i j) = -1 * SE 11 (fun i j =>
        (sK κ i j * (2 * (1 - t i j)⁻¹ - 1) + ((1 - t i j)⁻¹) ^ 2 * UK 11 κ t i j + (1 - t i j)⁻¹ * VK 11 κ t i j)
        + (-1 * (sK κ i j * (2 * (1 - t' i j)⁻¹ - 1) + ((1 - t' i j)⁻¹) ^ 2 * UK 11 κ t' i j + (1 - t' i j)⁻¹ * VK 11 κ t' i j)
        + -1 * Op 11 (eL 11 κ c P) (fL κ P) d i j)) := by
      exact three _ _ _ b1 b2
    rw [e, abs_mul, abs_neg, abs_one, one_mul]
    unfold SE
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul (Ed 11) _ (M / 2000) fun p hp => ?_).trans (le_of_eq (by rw [card_Ed, nsmul_eq_mul]; norm_num))
    obtain ⟨i, j⟩ := p
    rw [Ed, mem_filter, mem_product, mem_range, mem_range] at hp
    obtain ⟨⟨hi, hj⟩, hij⟩ := hp
    simp only at hi hj hij ⊢
    obtain ⟨k0, k1⟩ := H.inv_near hn hi hj hij.ne
    obtain ⟨k0', k1'⟩ := H.inv_near hn' hi hj hij.ne
    have t1 : t = fun i j => c i j + (t i j - c i j) := by funext i j; ring
    have t2 : t = fun i j => t' i j + d i j := by funext i j; rw [hd]; ring
    have u1 : UK 11 κ t i j - UK 11 κ c i j = UK 11 κ (fun i j => t i j - c i j) i j := by
      have := UK_add (N := 11) (κ := κ) (c := c) (fun i j => t i j - c i j) i j; rw [← t1] at this; linear_combination this
    have v1 : VK 11 κ t i j - VK 11 κ c i j = VK 11 κ (fun i j => t i j - c i j) i j := by
      have := VK_add (N := 11) (κ := κ) (c := c) (fun i j => t i j - c i j) i j; rw [← t1] at this; linear_combination this
    have u2 : UK 11 κ t' i j = UK 11 κ t i j - UK 11 κ d i j := by
      have := UK_add (N := 11) (κ := κ) (c := t') d i j; rw [← t2] at this; linear_combination -this
    have v2 : VK 11 κ t' i j = VK 11 κ t i j - VK 11 κ d i j := by
      have := VK_add (N := 11) (κ := κ) (c := t') d i j; rw [← t2] at this; linear_combination -this
    have q : (1 - t i j)⁻¹ * (1 - t i j) = 1 := inv_mul_cancel₀ k0.ne'
    have q' : (1 - t' i j)⁻¹ * (1 - t' i j) = 1 := inv_mul_cancel₀ k0'.ne'
    have dd : d i j = t i j - t' i j := by rw [hd]
    have x1 := UK_le hκ hn hi hj hij.ne
    have x2 := VK_le hκ hn hi hj hij.ne
    rw [← u1] at x1; rw [← v1] at x2
    have x3 := UK_le hκ cM hi hj hij.ne
    have x4 := VK_le hκ cM hi hj hij.ne
    have x5 := UK_le hκ dM hi hj hij.ne
    have x6 := VK_le hκ dM hi hj hij.ne
    have x7 : |sK κ i j| ≤ 128 := (abs_add_le _ _).trans (by linarith [hκ i j, hκ j i])
    have P0 := H.P0 i j
    have key := pair_err x7 x1 x2 (by linarith) (by linarith) x5 x6 (dM i hi j hj hij.ne) (by rw [abs_of_nonneg P0]; exact H.P2 i j) k1 k1'
    refine (le_of_eq (congrArg _ ?_)).trans key
    rw [o1, u2, v2, dd]
    unfold eL
    generalize (1 - t i j)⁻¹ = p at *
    generalize (1 - t' i j)⁻¹ = p' at *
    have pp : p - p' = p * p' * (t i j - t' i j) := by linear_combination p' * q - p * q'
    linear_combination (2 * sK κ i j + (p + p') * UK 11 κ t i j + VK 11 κ t i j) * pp
  -- the error of the inverse
  have h4 : |SE 11 fun i j => d i j * (Op 11 (eL 11 κ c P) (fun i j k => fL κ P i k j) (fun _ _ => 1) i j - T i j)| ≤ 1 / 10 ^ 8 * M := by
    have s1 := SE_cs (N := 11) d (fun i j => Op 11 (eL 11 κ c P) (fun i j k => fL κ P i k j) (fun _ _ => 1) i j - T i j)
    have s2 : SE 11 (fun i j => d i j ^ 2) ≤ 55 * M ^ 2 := by
      unfold SE
      refine (sum_le_card_nsmul (Ed 11) _ (M ^ 2) fun p hp => ?_).trans (le_of_eq (by rw [card_Ed, nsmul_eq_mul]; norm_num))
      rw [Ed, mem_filter, mem_product, mem_range, mem_range] at hp
      show d p.1 p.2 ^ 2 ≤ M ^ 2
      rw [← sq_abs (d p.1 p.2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (dM _ hp.1.1 _ hp.1.2 hp.2.ne) 2
    refine abs_le_of_sq_le_sq (s1.trans ?_) (by positivity)
    refine (mul_le_mul s2 hT (SE_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans ?_
    nlinarith [sq_nonneg M]
  have e5 : SE 11 (fun i j => d i j * T i j) = SE 11 (fun i j => Op 11 (eL 11 κ c P) (fL κ P) d i j)
      + -1 * SE 11 (fun i j => d i j * (Op 11 (eL 11 κ c P) (fun i j k => fL κ P i k j) (fun _ _ => 1) i j - T i j)) := by
    rw [h2, ← SE_mul, ← SE_add]
    exact SE_congr fun i j _ _ _ => by ring
  have e6 : (fun i j => (t i j - t' i j) * T i j) = fun i j => d i j * T i j := by rw [hd]
  rw [e6, e5]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_neg, abs_one, one_mul]
  linarith

/-- **Two solutions near the centre are equal.** -/
theorem Crt.unique {t t' : ℕ → ℕ → ℝ} (ht : Sym t) (ht' : Sym t') (h1 : ∀ i < 11, t i i = 1) (h1' : ∀ i < 11, t' i i = 1) (hb : Bal t) (hb' : Bal t')
    (hn : ∀ i < 11, ∀ j < 11, i < j → |t i j - c i j| ≤ 5 / 10 ^ 10) (hn' : ∀ i < 11, ∀ j < 11, i < j → |t' i j - c i j| ≤ 5 / 10 ^ 10) :
    ∀ i < 11, ∀ j < 11, t i j = t' i j := by
  have sy : ∀ (x : ℕ → ℕ → ℝ) (m : ℝ), Sym x → (∀ i < 11, ∀ j < 11, i < j → |x i j| ≤ m) → ∀ i < 11, ∀ j < 11, i ≠ j → |x i j| ≤ m := by
    intro x m hx h i hi j hj hij
    rcases lt_or_gt_of_ne hij with g | g
    · exact h i hi j hj g
    · rw [hx]; exact h j hj i hi g
  have n1 := sy (fun i j => t i j - c i j) _ (fun i j => by dsimp only; rw [ht i j, H.hc i j]) hn
  have n1' := sy (fun i j => t' i j - c i j) _ (fun i j => by dsimp only; rw [ht' i j, H.hc i j]) hn'
  obtain ⟨p, hp, hmax⟩ := exists_max_image (Ed 11) (fun e => |t e.1 e.2 - t' e.1 e.2|) ⟨(0, 1), by decide⟩
  obtain ⟨M, hM⟩ : ∃ M, M = |t p.1 p.2 - t' p.1 p.2| := ⟨_, rfl⟩
  have M0 : 0 ≤ M := hM ▸ abs_nonneg _
  have bd := sy (fun i j => t i j - t' i j) M (fun i j => by dsimp only; rw [ht i j, ht' i j]) fun i hi j hj hij => by rw [hM]; exact hmax (i, j) (mem_Ed hi hj hij)
  have hp' := hp
  rw [Ed, mem_filter, mem_product, mem_range, mem_range] at hp'
  have r1 := H.row hc1 (H.κ1 p hp) ht ht' h1 h1' hb hb' n1 n1' (T := Th S p)
    ((single_le_sum (f := fun o => SE 11 fun i j => (Op 11 (eL 11 (κ o) c P) (fun i j k => fL (κ o) P i k j) (fun _ _ => 1) i j - Th S o i j) ^ 2)
      (fun _ _ => SE_nonneg fun _ _ => sq_nonneg _) hp).trans H.hard.lin) bd
  have r2 : ∀ m ∈ range 2, |SE 11 fun i j => (t i j - t' i j) * S m i j| ≤ 3 / 100 * M := fun m hm =>
    H.row hc1 (H.μ1 m (mem_range.1 hm)) ht ht' h1 h1' hb hb' n1 n1'
    ((single_le_sum (f := fun o => SE 11 fun i j => (Op 11 (eL 11 (μ o) c P) (fun i j k => fL (μ o) P i k j) (fun _ _ => 1) i j - S o i j) ^ 2)
      (fun _ _ => SE_nonneg fun _ _ => sq_nonneg _) hm).trans H.soft.lin) bd
  have e := SE_Th (S := S) (fun i j => t i j - t' i j) hp'.1.1 hp'.1.2 hp'.2
  rw [e] at r1
  have r3 : |∑ m ∈ range 2, SE 11 (fun a b => (t a b - t' a b) * S m a b) * S m p.1 p.2| ≤ 6 / 100 * M := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (3 / 100 * M) fun m hm => ?_).trans (le_of_eq (by rw [card_range, nsmul_eq_mul]; push_cast; ring))
    exact (abs_mul_le (r2 m hm) (H.S1 m _ _)).trans (le_of_eq (mul_one _))
  have r4 : M ≤ 9 / 100 * M := by
    have : t p.1 p.2 - t' p.1 p.2 = (t p.1 p.2 - t' p.1 p.2 - ∑ m ∈ range 2, SE 11 (fun a b => (t a b - t' a b) * S m a b) * S m p.1 p.2)
        + ∑ m ∈ range 2, SE 11 (fun a b => (t a b - t' a b) * S m a b) * S m p.1 p.2 := by ring
    calc M = _ := by rw [hM, this]
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  have M00 : M = 0 := by linarith
  intro i hi j hj
  by_cases hij : i = j
  · rw [hij, h1 j hj, h1' j hj]
  · have := bd i hi j hj hij
    rw [M00] at this
    exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

end

end HE.L11
