import N11.BoxGram
import N11.FormKernel

/-!
# The coefficients of the forms M1, M2, M3

`ZG_eq`: the number `ZG G p q r s` is `3 nq 2^130 + Sg p q r s`, where `Sg` is the coefficient that belongs to the rows `v r c` (signed digits of 64 bits), whatever the data are.
-/

namespace HE.N11.Box

open CAP CAP.Wsos Finset

/-- the digit `j` of the product of a row and a reversed row -/
def cv (n : ℕ) (a b : ℕ → ℕ) (j : ℕ) : ℕ := ∑ q ∈ range n, ∑ q' ∈ range n, if q + (n - 1 - q') = j then a q * b q' else 0

theorem cv_mul (W n : ℕ) (a b : ℕ → ℕ) :
    (∑ q ∈ range n, a q * 2 ^ (W * q)) * (∑ q ∈ range n, b q * 2 ^ (W * (n - 1 - q))) = packSum W (2 * n) (cv n a b) := by
  unfold packSum cv
  rw [sum_mul_sum]
  symm
  simp only [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q' hq' => ?_
  have h1 := mem_range.mp hq
  have h2 := mem_range.mp hq'
  simp only [ite_mul, zero_mul]
  rw [sum_ite_eq, if_pos (mem_range.mpr (by omega)), mul_add, pow_add]
  ring

theorem cv_mid {n : ℕ} (a b : ℕ → ℕ) : cv n a b (n - 1) = ∑ q ∈ range n, a q * b q := by
  unfold cv
  refine sum_congr rfl fun q hq => ?_
  have h1 := mem_range.mp hq
  rw [sum_eq_single q]
  · rw [if_pos (by omega)]
  · intro q' hq' hne
    have h2 := mem_range.mp hq'
    rw [if_neg (by omega)]
  · intro h; exact absurd hq h

theorem cv_le {n A B : ℕ} {a b : ℕ → ℕ} (ha : ∀ q, a q ≤ A) (hb : ∀ q, b q ≤ B) (j : ℕ) : cv n a b j ≤ n * (A * B) := by
  unfold cv
  calc _ ≤ ∑ _q ∈ range n, A * B := sum_le_sum fun q hq => ?_
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]
  rw [← sum_filter]
  have hc : ((range n).filter fun q' => q + (n - 1 - q') = j).card ≤ 1 := card_le_one.mpr fun x hx y hy => by
    have h1 := mem_filter.mp hx; have h2 := mem_filter.mp hy
    have h3 := mem_range.mp h1.1; have h4 := mem_range.mp h2.1
    omega
  calc _ ≤ ((range n).filter fun q' => q + (n - 1 - q') = j).card • (A * B) := sum_le_card_nsmul _ _ _ fun q' _ => Nat.mul_le_mul (ha q) (hb q')
    _ ≤ 1 • (A * B) := Nat.mul_le_mul_right _ hc
    _ = _ := one_smul _ _

variable (G : GForm)

/-- the digits of the rows -/
def gd (r q : ℕ) : ℕ := dg 64 (rwG G r) (64 * q)
theorem gd_lt (r q : ℕ) : gd G r q < 2 ^ 64 := dg_lt _ _ _

theorem fwG_eq (r : ℕ) : fwG G r = ∑ q ∈ range G.nq, gd G r q * 2 ^ (144 * q) := by
  unfold fwG; rw [sumN_eq]; exact sum_congr rfl fun q _ => Nat.shiftLeft_eq _ _
theorem bwG_eq (r : ℕ) : bwG G r = ∑ q ∈ range G.nq, gd G r q * 2 ^ (144 * (G.nq - 1 - q)) := by
  unfold bwG; rw [sumN_eq]; exact sum_congr rfl fun q _ => Nat.shiftLeft_eq _ _
theorem JG_fw : JG G = ∑ q ∈ range G.nq, 2 ^ 64 * 2 ^ (144 * q) := by
  unfold JG; rw [sumN_eq]
  exact sum_congr rfl fun q _ => by rw [← pow_add, add_comm]; exact Nat.one_shiftLeft _
theorem JG_bw : JG G = ∑ q ∈ range G.nq, 2 ^ 64 * 2 ^ (144 * (G.nq - 1 - q)) := by
  rw [JG_fw, ← sum_range_reflect]

theorem sub_row {n A : ℕ} {a : ℕ → ℕ} (ha : ∀ q, a q ≤ A) (e : ℕ → ℕ) :
    (∑ q ∈ range n, A * 2 ^ e q) - ∑ q ∈ range n, a q * 2 ^ e q = ∑ q ∈ range n, (A - a q) * 2 ^ e q := by
  rw [← sum_tsub_distrib _ fun q _ => Nat.mul_le_mul_right _ (ha q)]
  exact sum_congr rfl fun q _ => (Nat.sub_mul _ _ _).symm

/-- the product of the rows `r, r'` with complements -/
theorem d2_eq (r r' : ℕ) : d2 (JG G) (fwG G r) (bwG G r') =
    packSum 144 (2 * G.nq) fun j => cv G.nq (gd G r) (gd G r') j + cv G.nq (fun q => 2 ^ 64 - gd G r q) (fun q => 2 ^ 64 - gd G r' q) j := by
  have e : packSum 144 (2 * G.nq) (fun j => cv G.nq (gd G r) (gd G r') j + cv G.nq (fun q => 2 ^ 64 - gd G r q) (fun q => 2 ^ 64 - gd G r' q) j)
      = packSum 144 (2 * G.nq) (cv G.nq (gd G r) (gd G r')) + packSum 144 (2 * G.nq) (cv G.nq (fun q => 2 ^ 64 - gd G r q) (fun q => 2 ^ 64 - gd G r' q)) := by
    unfold packSum; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => add_mul _ _ _
  rw [e, ← cv_mul, ← cv_mul]
  show fwG G r * bwG G r' + (JG G - fwG G r) * (JG G - bwG G r') = _
  congr 1
  · rw [fwG_eq, bwG_eq]
  · congr 1
    · rw [fwG_eq, JG_fw, sub_row fun q => (gd_lt G r q).le]
    · rw [bwG_eq, JG_bw, sub_row fun q => (gd_lt G r' q).le]

theorem dm_eq (r₁ r₂ r₃ r₄ : ℕ) : dm (Nat.shiftLeft (JG G) 1) (Nat.add (fwG G r₁) (fwG G r₂)) (Nat.add (bwG G r₃) (bwG G r₄)) =
    packSum 144 (2 * G.nq) fun j => cv G.nq (fun q => gd G r₁ q + gd G r₂ q) (fun q => 2 ^ 65 - (gd G r₃ q + gd G r₄ q)) j
      + cv G.nq (fun q => 2 ^ 65 - (gd G r₁ q + gd G r₂ q)) (fun q => gd G r₃ q + gd G r₄ q) j := by
  have h65 : ∀ r r' q, gd G r q + gd G r' q ≤ 2 ^ 65 := fun r r' q => by have := gd_lt G r q; have := gd_lt G r' q; omega
  have e : ∀ f g : ℕ → ℕ, packSum 144 (2 * G.nq) (fun j => f j + g j) = packSum 144 (2 * G.nq) f + packSum 144 (2 * G.nq) g := fun f g => by
    unfold packSum; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => add_mul _ _ _
  have a1 : fwG G r₁ + fwG G r₂ = ∑ q ∈ range G.nq, (gd G r₁ q + gd G r₂ q) * 2 ^ (144 * q) := by
    rw [fwG_eq, fwG_eq, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => (add_mul _ _ _).symm
  have a2 : bwG G r₃ + bwG G r₄ = ∑ q ∈ range G.nq, (gd G r₃ q + gd G r₄ q) * 2 ^ (144 * (G.nq - 1 - q)) := by
    rw [bwG_eq, bwG_eq, ← sum_add_distrib]; exact sum_congr rfl fun _ _ => (add_mul _ _ _).symm
  have j1 : Nat.shiftLeft (JG G) 1 = ∑ q ∈ range G.nq, 2 ^ 65 * 2 ^ (144 * q) := by
    rw [show Nat.shiftLeft (JG G) 1 = JG G * 2 ^ 1 from Nat.shiftLeft_eq _ _, JG_fw, sum_mul]; exact sum_congr rfl fun _ _ => by ring
  have j2 : Nat.shiftLeft (JG G) 1 = ∑ q ∈ range G.nq, 2 ^ 65 * 2 ^ (144 * (G.nq - 1 - q)) := by
    rw [show Nat.shiftLeft (JG G) 1 = JG G * 2 ^ 1 from Nat.shiftLeft_eq _ _, JG_bw, sum_mul]; exact sum_congr rfl fun _ _ => by ring
  rw [e, ← cv_mul, ← cv_mul]
  show (fwG G r₁ + fwG G r₂) * (Nat.shiftLeft (JG G) 1 - (bwG G r₃ + bwG G r₄)) + (Nat.shiftLeft (JG G) 1 - (fwG G r₁ + fwG G r₂)) * (bwG G r₃ + bwG G r₄) = _
  rw [a1, a2]
  congr 2
  · rw [j2, sub_row fun q => h65 r₃ r₄ q]
  · rw [j1, sub_row fun q => h65 r₁ r₂ q]

/-- the signed digits -/
def gv (r q : ℕ) : ℤ := (gd G r q : ℤ) - 2 ^ 63
/-- the entry `(p, q)` of the matrix number `c`, and of the symmetric matrix number `c` -/
def wv (p q c : ℕ) : ℤ := gv G (ix p q) c
def mv (p q c : ℕ) : ℤ := if p ≤ q then gv G (iy p q) c else gv G (iy q p) c
/-- four times the coefficient of `T p q * T r s` in the symmetric form -/
def Sg (p q r s : ℕ) : ℤ := ∑ c ∈ range G.nq, (8 * (wv G p r c * wv G q s c + wv G q r c * wv G p s c + (wv G r p c * wv G s q c + wv G s p c * wv G r q c))
  - 2 * ((wv G p q c + wv G q p c) * (wv G r s c + wv G s r c)) + 8 * (mv G p q c * mv G r s c))

theorem ZG_eq (h1 : 1 ≤ G.nq) (h2 : G.nq ≤ 66) {p q r s : ℕ} (hp : p ≤ q) (hr : r ≤ s) : ((ZG G p q r s : ℕ) : ℤ) = 3 * G.nq * 2 ^ 130 + Sg G p q r s := by
  set dd : ℕ → ℕ → ℕ → ℕ := fun r r' j => cv G.nq (gd G r) (gd G r') j + cv G.nq (fun q => 2 ^ 64 - gd G r q) (fun q => 2 ^ 64 - gd G r' q) j with hdd
  set mm' : ℕ → ℕ := fun j => cv G.nq (fun c => gd G (ix p q) c + gd G (ix q p) c) (fun c => 2 ^ 65 - (gd G (ix r s) c + gd G (ix s r) c)) j
      + cv G.nq (fun c => 2 ^ 65 - (gd G (ix p q) c + gd G (ix q p) c)) (fun c => gd G (ix r s) c + gd G (ix s r) c) j with hmm'
  set f : ℕ → ℕ := fun j => ((dd (ix p r) (ix q s) j + dd (ix q r) (ix p s) j + (dd (ix r p) (ix s q) j + dd (ix s p) (ix r q) j)) * 4 + mm' j) + dd (iy p q) (iy r s) j * 4 with hf
  have e1 : ZG G p q r s = dg 144 (packSum 144 (2 * G.nq) f) (144 * (G.nq - 1)) := by
    have k : ∀ a b : ℕ, Nat.shiftLeft a b = a * 2 ^ b := fun a b => Nat.shiftLeft_eq a b
    unfold ZG dw
    rw [d2_eq, d2_eq, d2_eq, d2_eq, d2_eq, dm_eq, k, k]
    show dg 144 (((packSum 144 _ _ + packSum 144 _ _ + (packSum 144 _ _ + packSum 144 _ _)) * 2 ^ 2 + packSum 144 _ _) + packSum 144 _ _ * 2 ^ 2) _ = _
    congr 1
    unfold packSum
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, sum_mul, ← sum_add_distrib, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hf]; simp only [hdd, hmm']; ring
  have b64 : ∀ r q, gd G r q ≤ 2 ^ 64 := fun r q => (gd_lt G r q).le
  have b65 : ∀ r r' q, gd G r q + gd G r' q ≤ 2 ^ 65 := fun r r' q => by have := b64 r q; have := b64 r' q; omega
  have hddl : ∀ r r' j, dd r r' j ≤ 2 * (66 * (2 ^ 64 * 2 ^ 64)) := fun r r' j => by
    have a1 := cv_le (n := G.nq) (b64 r) (b64 r') j
    have a2 := cv_le (n := G.nq) (A := 2 ^ 64) (B := 2 ^ 64) (a := fun q => 2 ^ 64 - gd G r q) (b := fun q => 2 ^ 64 - gd G r' q) (fun q => Nat.sub_le _ _) (fun q => Nat.sub_le _ _) j
    have a3 : G.nq * (2 ^ 64 * 2 ^ 64) ≤ 66 * (2 ^ 64 * 2 ^ 64) := Nat.mul_le_mul_right _ h2
    simp only [hdd]; omega
  have hmml : ∀ j, mm' j ≤ 2 * (66 * (2 ^ 65 * 2 ^ 65)) := fun j => by
    have a1 := cv_le (n := G.nq) (A := 2 ^ 65) (B := 2 ^ 65) (a := fun c => gd G (ix p q) c + gd G (ix q p) c) (b := fun c => 2 ^ 65 - (gd G (ix r s) c + gd G (ix s r) c)) (fun c => b65 _ _ c) (fun c => Nat.sub_le _ _) j
    have a2 := cv_le (n := G.nq) (A := 2 ^ 65) (B := 2 ^ 65) (a := fun c => 2 ^ 65 - (gd G (ix p q) c + gd G (ix q p) c)) (b := fun c => gd G (ix r s) c + gd G (ix s r) c) (fun c => Nat.sub_le _ _) (fun c => b65 _ _ c) j
    have a3 : G.nq * (2 ^ 65 * 2 ^ 65) ≤ 66 * (2 ^ 65 * 2 ^ 65) := Nat.mul_le_mul_right _ h2
    simp only [hmm']; omega
  have hfl : ∀ j, f j < 2 ^ 144 := fun j => by
    have a1 := hddl (ix p r) (ix q s) j; have a2 := hddl (ix q r) (ix p s) j; have a3 := hddl (ix r p) (ix s q) j; have a4 := hddl (ix s p) (ix r q) j
    have a5 := hddl (iy p q) (iy r s) j; have a6 := hmml j
    simp only [hf]; norm_num at a1 a2 a3 a4 a5 a6 ⊢; omega
  have e2 : ZG G p q r s = f (G.nq - 1) := by
    rw [e1, ← slot_and_mask (W := 144) le_rfl, slot_packSum 144 (2 * G.nq) f (fun j _ => hfl j) (G.nq - 1) (by omega), mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hfl _)]
  have cs : ∀ r q, ((2 ^ 64 - gd G r q : ℕ) : ℤ) = 2 ^ 63 - gv G r q := fun r q => by rw [Nat.cast_sub (b64 r q)]; unfold gv; push_cast; ring
  have cs2 : ∀ r r' q, ((2 ^ 65 - (gd G r q + gd G r' q) : ℕ) : ℤ) = 2 ^ 64 - (gv G r q + gv G r' q) := fun r r' q => by rw [Nat.cast_sub (b65 r r' q)]; unfold gv; push_cast; ring
  have cp : ∀ r q, ((gd G r q : ℕ) : ℤ) = 2 ^ 63 + gv G r q := fun r q => by unfold gv; ring
  have em : ∀ c, mv G p q c * mv G r s c = gv G (iy p q) c * gv G (iy r s) c := fun c => by unfold mv; rw [if_pos hp, if_pos hr]
  rw [e2]
  simp only [hf, hdd, hmm', cv_mid]
  unfold Sg
  simp only [em]
  rw [show (3 * (G.nq : ℤ) * 2 ^ 130) = ∑ _c ∈ range G.nq, (3 * 2 ^ 130 : ℤ) by rw [sum_const, card_range, nsmul_eq_mul]; ring, ← sum_add_distrib]
  simp only [← sum_add_distrib, sum_mul]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat, cs, cs2, cp]
  refine sum_congr rfl fun c _ => ?_
  unfold wv
  ring

theorem Sg_swap (p q r s : ℕ) : Sg G p q r s = Sg G q p r s := by
  unfold Sg
  refine sum_congr rfl fun c _ => ?_
  have : mv G p q c = mv G q p c := by
    unfold mv
    rcases lt_trichotomy p q with h | h | h
    · rw [if_pos h.le, if_neg (by omega)]
    · rw [h]
    · rw [if_neg (by omega), if_pos h.le]
  rw [this]; ring
theorem Sg_comm (p q r s : ℕ) : Sg G p q r s = Sg G r s p q := by
  unfold Sg
  exact sum_congr rfl fun c _ => by ring
theorem Sg_swap' (p q r s : ℕ) : Sg G p q r s = Sg G p q s r := by rw [Sg_comm, Sg_swap, Sg_comm]

end HE.N11.Box
