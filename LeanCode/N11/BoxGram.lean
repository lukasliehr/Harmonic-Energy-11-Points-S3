import N11.BoxRep

/-!
# The Gram matrices of the checker

`gram_spec`: whatever the data are, the digit `(r, s)` of `gram n x m` is `2 ^ 77 + ∑ q < m, v q r * v q s` with integers `v q r`.
-/

namespace HE.N11.Box

open CAP CAP.Wsos Finset

theorem sumN_eq (f : ℕ → ℕ) : ∀ n, sumN f n = ∑ q ∈ range n, f q
  | 0 => rfl
  | n + 1 => by
    show f n + sumN f n = _
    rw [sumN_eq f n, sum_range_succ, add_comm]

/-- a packed number with `n` digits in each of `m` rows -/
theorem packSum_two (w n : ℕ) (hn : 0 < n) (f : ℕ → ℕ → ℕ) :
    ∀ m, packSum w (n * m) (fun q => f (q % n) (q / n)) = ∑ s ∈ range m, ∑ r ∈ range n, f r s * 2 ^ (w * (r + n * s))
  | 0 => by simp
  | m + 1 => by
    have ih := packSum_two w n hn f m
    unfold packSum at *
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.mp hr
    show f ((n * m + r) % n) ((n * m + r) / n) * _ = _
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr', Nat.mul_add_div hn, Nat.div_eq_of_lt hr', add_zero, add_comm (n * m) r]

theorem slot_two {w n m : ℕ} {f : ℕ → ℕ → ℕ} (hf : ∀ r s, r < n → s < m → f r s < 2 ^ w) {r s : ℕ} (hr : r < n) (hs : s < m) :
    slot w (∑ s ∈ range m, ∑ r ∈ range n, f r s * 2 ^ (w * (r + n * s))) (r + n * s) = f r s := by
  have hn : 0 < n := by omega
  rw [← packSum_two w n hn f m, slot_packSum]
  · show f ((r + n * s) % n) ((r + n * s) / n) = _
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hr, zero_add]
  · intro j hj
    exact hf _ _ (Nat.mod_lt _ hn) (Nat.div_lt_of_lt_mul hj)
  · calc r + n * s < n + n * s := by omega
      _ = n * (s + 1) := by ring
      _ ≤ n * m := Nat.mul_le_mul_left _ hs

theorem gJ_eq (n : ℕ) : gJ n = ∑ r ∈ range n, 2 ^ (108 * r) := by
  unfold gJ; rw [sumN_eq]; exact sum_congr rfl fun r _ => Nat.one_shiftLeft _
theorem gJ'_eq (n : ℕ) : gJ' n = ∑ r ∈ range n, 2 ^ (108 * ((n + 1) * r)) := by
  unfold gJ'; rw [sumN_eq]; exact sum_congr rfl fun r _ => Nat.one_shiftLeft _
theorem gM_eq (n : ℕ) : gM n = ∑ r ∈ range n, 2 ^ (108 * (n * r)) := by
  unfold gM; rw [sumN_eq]; exact sum_congr rfl fun r _ => Nat.one_shiftLeft _

/-- the digits are moved from the places `r` to the places `(n + 1) r` -/
theorem spr_eq (n : ℕ) (d : ℕ → ℕ) (hd : ∀ r, r < n → d r < 2 ^ 108) :
    spr n (∑ r ∈ range n, d r * 2 ^ (108 * r)) = ∑ s ∈ range n, d s * 2 ^ (108 * ((n + 1) * s)) := by
  classical
  have e1 : (∑ r ∈ range n, d r * 2 ^ (108 * r)) * gM n = ∑ s ∈ range n, ∑ r ∈ range n, d r * 2 ^ (108 * (r + n * s)) := by
    rw [gM_eq, sum_mul_sum, sum_comm]
    refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => ?_
    rw [mul_assoc, ← pow_add]; congr 2; ring
  have inj : ∀ a ∈ range n, ∀ b ∈ range n, (n + 1) * a = (n + 1) * b → a = b := fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h
  have e2 : gK' n = mask 108 * ∑ p ∈ (range n).image (fun s => (n + 1) * s), 2 ^ (108 * p) := by
    unfold gK'
    rw [sum_image inj, bits_mask, gJ'_eq]; rfl
  show (_ * gM n) &&& gK' n = _
  rw [e1, e2, land_pos (m := n * n) le_rfl, sum_image inj]
  · refine sum_congr rfl fun s hs => ?_
    have hs' := mem_range.mp hs
    congr 1
    have h := slot_two (w := 108) (n := n) (m := n) (f := fun r _ => d r) (fun r _ hr _ => hd r hr) hs' hs'
    rw [show (n + 1) * s = s + n * s by ring]
    refine Eq.trans (congrArg (fun t => t &&& mask 108) h) ?_
    rw [mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hd s hs')]
  · intro p hp
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hp
    have hs' := mem_range.mp hs
    calc (n + 1) * s = s + n * s := by ring
      _ < n + n * s := by omega
      _ = n * (s + 1) := by ring
      _ ≤ n * n := Nat.mul_le_mul_left _ hs'

/-- a column of the data has digits of 36 bits -/
theorem gcol_eq (n x q : ℕ) : ∃ d : ℕ → ℕ, (∀ r, d r < 2 ^ 36) ∧ gcol n x q = ∑ r ∈ range n, d r * 2 ^ (108 * r) := by
  unfold gcol
  set y := Nat.shiftRight x (Nat.add (Nat.mul 36 (Nat.mod q 3)) (Nat.mul (Nat.mul 108 n) (Nat.div q 3)))
  refine ⟨fun r => slot 108 y r &&& mask 36, fun r => ?_, ?_⟩
  · refine lt_of_le_of_lt Nat.and_le_right ?_
    rw [mask_eq]; norm_num
  · rw [← land_pos (W := 108) (w := 36) (m := n) (by norm_num) (range n) (fun p hp => mem_range.mp hp)]
    show y &&& (bits 36 * gJ n) = _
    rw [bits_mask, gJ_eq]

theorem gram_spec' (n x m : ℕ) (hm : m ≤ 2 ^ 6) : ∃ v : ℕ → ℕ → ℤ, ∀ r s, r < n → s < n →
    |∑ q ∈ range m, v q r * v q s| ≤ 2 ^ 76 ∧ ((dg 108 (gram n x m) (108 * (r + (n + 1) * s)) : ℕ) : ℤ) = 2 ^ 77 + ∑ q ∈ range m, v q r * v q s := by
  classical
  choose d hd hcol using gcol_eq n x
  refine ⟨fun q r => (d q r : ℤ) - 2 ^ 35, fun r₀ s₀ hr₀ hs₀ => ?_⟩
  set σ : ℕ → ℕ := fun r => ∑ q ∈ range m, d q r with hσ
  have hσlt : ∀ r, σ r < 2 ^ 108 := fun r => by
    calc σ r ≤ ∑ _q ∈ range m, 2 ^ 36 := sum_le_sum fun q _ => (hd q r).le
      _ = m * 2 ^ 36 := by rw [sum_const, card_range, smul_eq_mul]
      _ ≤ 2 ^ 6 * 2 ^ 36 := Nat.mul_le_mul_right _ hm
      _ < 2 ^ 108 := by norm_num
  have hsum : gsum n x m = ∑ r ∈ range n, σ r * 2 ^ (108 * r) := by
    unfold gsum
    rw [sumN_eq, sum_congr rfl fun q _ => hcol q, sum_comm]
    exact sum_congr rfl fun r _ => (sum_mul _ _ _).symm
  -- the value of an entry with its offset
  set Y : ℕ → ℕ → ℕ := fun r s => 2 ^ (108 * (r + (n + 1) * s)) with hY
  set a : ℕ → ℕ → ℕ := fun r s => ∑ q ∈ range m, d q r * d q s + (m * 2 ^ 70 + 2 ^ 77) with ha
  set b : ℕ → ℕ → ℕ := fun r s => 2 ^ 35 * (σ s + σ r) with hb
  have hY' : ∀ r s, 2 ^ (108 * r) * 2 ^ (108 * ((n + 1) * s)) = Y r s := fun r s => by rw [hY, ← pow_add]; congr 1; ring
  have eA : sumN (fun q => gsq n (gcol n x q)) m + (m * 0x400000000000000000 + 0x20000000000000000000) * (gJ n * gJ' n) = ∑ s ∈ range n, ∑ r ∈ range n, a r s * Y r s := by
    have h1 : sumN (fun q => gsq n (gcol n x q)) m = ∑ s ∈ range n, ∑ r ∈ range n, (∑ q ∈ range m, d q r * d q s) * Y r s := by
      rw [sumN_eq]
      have h2 : ∀ q ∈ range m, gsq n (gcol n x q) = ∑ s ∈ range n, ∑ r ∈ range n, d q r * d q s * Y r s := fun q _ => by
        show gcol n x q * spr n (gcol n x q) = _
        rw [hcol q, spr_eq n _ (fun r _ => (hd q r).trans (by norm_num)), sum_mul_sum, sum_comm]
        refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => ?_
        rw [← hY']; ring
      rw [sum_congr rfl h2, sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun r _ => (sum_mul _ _ _).symm
    have h3 : gJ n * gJ' n = ∑ s ∈ range n, ∑ r ∈ range n, Y r s := by
      rw [gJ_eq, gJ'_eq, sum_mul_sum, sum_comm]
      exact sum_congr rfl fun s _ => sum_congr rfl fun r _ => hY' r s
    rw [h1, h3, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [ha]; ring
  have eB : 0x800000000 * (gJ n * spr n (gsum n x m) + gsum n x m * gJ' n) = ∑ s ∈ range n, ∑ r ∈ range n, b r s * Y r s := by
    rw [hsum, spr_eq n _ (fun r _ => hσlt r), gJ_eq, gJ'_eq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib, mul_sum]
    simp only [← sum_add_distrib, mul_sum]
    refine Eq.trans sum_comm ?_
    refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => ?_
    rw [hb]
    have := hY' r s
    simp only
    rw [← this]; ring
  have hg : ∀ r s, ((a r s : ℕ) : ℤ) - b r s = 2 ^ 77 + ∑ q ∈ range m, ((d q r : ℤ) - 2 ^ 35) * ((d q s : ℤ) - 2 ^ 35) := fun r s => by
    have h1 : ∑ q ∈ range m, ((d q r : ℤ) - 2 ^ 35) * ((d q s : ℤ) - 2 ^ 35)
        = ∑ q ∈ range m, (d q r : ℤ) * d q s - 2 ^ 35 * (∑ q ∈ range m, (d q s : ℤ) + ∑ q ∈ range m, (d q r : ℤ)) + m * 2 ^ 70 := by
      rw [mul_add, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, show (m : ℤ) * 2 ^ 70 = ∑ _q ∈ range m, (2 : ℤ) ^ 70 by
        rw [sum_const, card_range, nsmul_eq_mul], ← sum_add_distrib]
      exact sum_congr rfl fun q _ => by ring
    rw [h1, ha, hb, hσ]
    push_cast
    ring
  have habs : ∀ r s, |∑ q ∈ range m, ((d q r : ℤ) - 2 ^ 35) * ((d q s : ℤ) - 2 ^ 35)| ≤ 2 ^ 76 := fun r s => by
    have hone : ∀ q t, |(d q t : ℤ) - 2 ^ 35| ≤ 2 ^ 35 := fun q t => by
      have h1 : (d q t : ℤ) < 2 ^ 36 := by exact_mod_cast hd q t
      have h2 : (0 : ℤ) ≤ d q t := Int.natCast_nonneg _
      rw [abs_le]; constructor <;> linarith
    calc _ ≤ ∑ q ∈ range m, |((d q r : ℤ) - 2 ^ 35) * ((d q s : ℤ) - 2 ^ 35)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ range m, (2 : ℤ) ^ 70 := sum_le_sum fun q _ => by
        rw [abs_mul]
        calc _ ≤ (2 : ℤ) ^ 35 * 2 ^ 35 := mul_le_mul (hone q r) (hone q s) (abs_nonneg _) (by positivity)
          _ = 2 ^ 70 := by norm_num
      _ = m * 2 ^ 70 := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ 2 ^ 6 * 2 ^ 70 := by
        have : (m : ℤ) ≤ 2 ^ 6 := by exact_mod_cast hm
        exact mul_le_mul_of_nonneg_right this (by positivity)
      _ = 2 ^ 76 := by norm_num
  have hba : ∀ r s, b r s ≤ a r s := fun r s => by
    have h1 := hg r s
    have h2 := abs_le.mp (habs r s)
    have h3 : (0 : ℤ) ≤ ((a r s : ℕ) : ℤ) - b r s := by rw [h1]; linarith [h2.1]
    exact_mod_cast sub_nonneg.mp h3
  have hlt : ∀ r s, a r s - b r s < 2 ^ 108 := fun r s => by
    have h1 := hg r s
    have h2 := abs_le.mp (habs r s)
    have h3 : ((a r s - b r s : ℕ) : ℤ) < 2 ^ 108 := by rw [Nat.cast_sub (hba r s), h1]; linarith [h2.2]
    exact_mod_cast h3
  -- one more digit in every row
  set f : ℕ → ℕ → ℕ := fun r s => if r < n then a r s - b r s else 0 with hf
  have eG : gram n x m = ∑ s ∈ range n, ∑ r ∈ range (n + 1), f r s * 2 ^ (108 * (r + (n + 1) * s)) := by
    show (sumN (fun q => gsq n (gcol n x q)) m + (m * 0x400000000000000000 + 0x20000000000000000000) * (gJ n * gJ' n))
      - 0x800000000 * (gJ n * spr n (gsum n x m) + gsum n x m * gJ' n) = _
    rw [eA, eB, ← sum_tsub_distrib _ fun s _ => sum_le_sum fun r _ => Nat.mul_le_mul_right _ (hba r s)]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_tsub_distrib _ fun r _ => Nat.mul_le_mul_right _ (hba r s), sum_range_succ]
    have : f n s = 0 := by rw [hf]; simp
    rw [this, zero_mul, add_zero]
    refine sum_congr rfl fun r hr => ?_
    rw [hf]
    simp only
    rw [if_pos (mem_range.mp hr), Nat.sub_mul]
  have hfl : ∀ r s, r < n + 1 → s < n → f r s < 2 ^ 108 := fun r s _ _ => by
    rw [hf]; simp only; split_ifs
    · exact hlt r s
    · norm_num
  refine ⟨habs r₀ s₀, ?_⟩
  have h := slot_two (w := 108) hfl (Nat.lt_succ_of_lt hr₀) hs₀
  have e : dg 108 (gram n x m) (108 * (r₀ + (n + 1) * s₀)) = f r₀ s₀ := by
    rw [eG, ← h, ← slot_and_mask (W := 108) le_rfl, h, mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hfl _ _ (Nat.lt_succ_of_lt hr₀) hs₀)]
  rw [e, hf]
  simp only
  rw [if_pos hr₀, Nat.cast_sub (hba _ _), hg]

theorem dg_dg {w w' : ℕ} (h : w ≤ w') (x s : ℕ) (hd : dg w' x s < 2 ^ w) : dg w x s = dg w' x s := by
  have e : ∀ n, dg n x s = (x >>> s) % 2 ^ n := fun n => by
    show x >>> s &&& bits n = _
    rw [show bits n = 2 ^ n - 1 by unfold bits; rw [show Nat.shiftLeft 1 n = 2 ^ n from Nat.one_shiftLeft n]; rfl, Nat.and_two_pow_sub_one_eq_mod]
  rw [e] at hd ⊢
  rw [e w', ← Nat.mod_mod_of_dvd (x >>> s) (pow_dvd_pow 2 h), Nat.mod_eq_of_lt hd]

/-- the digits have 78 bits -/
theorem gram_spec (n x m : ℕ) (hm : m ≤ 2 ^ 6) : ∃ v : ℕ → ℕ → ℤ, ∀ r s, r < n → s < n →
    ((dg 78 (gram n x m) (108 * (r + (n + 1) * s)) : ℕ) : ℤ) = 2 ^ 77 + ∑ q ∈ range m, v q r * v q s := by
  obtain ⟨v, h⟩ := gram_spec' n x m hm
  refine ⟨v, fun r s hr hs => ?_⟩
  obtain ⟨h1, h2⟩ := h r s hr hs
  rw [dg_dg (by norm_num : 78 ≤ 108), h2]
  have h3 := (abs_le.mp h1).2
  have h4 : ((dg 108 (gram n x m) (108 * (r + (n + 1) * s)) : ℕ) : ℤ) < 2 ^ 78 := by rw [h2]; linarith
  exact_mod_cast h4

end HE.N11.Box
