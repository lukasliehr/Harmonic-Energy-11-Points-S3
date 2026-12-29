import N11.TypedKernel
import HE.FourPointDigits
import CAP.Wsos.Kron
import CAP.Wsos.Layout

/-!
# Typed three-point certificates: the kernel program computes with polynomials

`sem e`: the polynomial of an expression. `ek_eq`: the kernel computes its value at the point of the layout. `bd_sem`: the bounds for the coefficients and the degree.
`coeff_small`: if the digits of the value are small, then the coefficients of the polynomial are these digits. `patOk_sound`: the difference of `cleared` and the squares is tiny
on the cube.
-/

namespace HE.N11.Ty

open MvPolynomial Finset
open CAP.Wsos (Poly Bd Params LayoutInj)

theorem an_iff {a b : Bool} : an a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide

/-! ## Polynomials -/

def vi : ℕ → Fin 3
  | 0 => 0
  | 1 => 1
  | _ + 2 => 2

/-- a digit with its sign -/
noncomputable def dz (w h i : ℕ) : ℤ := (dgt w h i : ℤ) - 2 ^ (w - 1)

noncomputable def mon (m : Mon) : Poly := X 0 ^ m.a * X 1 ^ m.b * X 2 ^ m.c

noncomputable def pol (ms : List Mon) (w h : ℕ) : Poly := (ms.map fun m => MvPolynomial.C (dz w h m.i) * mon m).sum

noncomputable def sem : Ex → Poly
  | .cst z => MvPolynomial.C z
  | .var v => X (vi v)
  | .add a b => sem a + sem b
  | .sub a b => sem a - sem b
  | .mul a b => sem a * sem b
  | .p1 v w n h => ∑ i ∈ range n, MvPolynomial.C (dz w h i) * X (vi v) ^ i
  | .sqs ms w hs => (hs.map fun h => pol ms w h ^ 2).sum

/-! ## The value -/

/-- the point of the layout -/
def kp (L : Lay) : Fin 3 → ℤ := ![2 ^ L.W, 2 ^ (L.W * L.k1), 2 ^ (L.W * L.k2)]

theorem e_eq (L : Lay) (v : ℕ) : (2 : ℤ) ^ L.e v = kp L (vi v) := by
  match v with
  | 0 => show (2 : ℤ) ^ (L.W * 1) = 2 ^ L.W; rw [mul_one]
  | 1 => rfl
  | _ + 2 => rfl

theorem m_eq (L : Lay) (m : Mon) : (2 : ℤ) ^ L.m m = eval (kp L) (mon m) := by
  show (2 : ℤ) ^ (L.W * (m.a + (L.k1 * m.b + L.k2 * m.c))) = _
  simp only [mon, map_mul, map_pow, eval_X]
  show _ = ((2 : ℤ) ^ L.W) ^ m.a * (2 ^ (L.W * L.k1)) ^ m.b * (2 ^ (L.W * L.k2)) ^ m.c
  rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1; ring

theorem sl_cast (a s : ℕ) : ((Nat.shiftLeft a s : ℕ) : ℤ) = a * 2 ^ s := by
  show ((a <<< s : ℕ) : ℤ) = _
  rw [Nat.shiftLeft_eq]; push_cast; rfl
theorem bias_cast (w : ℕ) : ((Nat.shiftLeft 1 (Nat.pred w) : ℕ) : ℤ) = 2 ^ (w - 1) := by rw [sl_cast, Nat.cast_one, one_mul]; rfl

theorem up_eq (s w h : ℕ) : ∀ n, ((up s w h n : ℕ) : ℤ) = ∑ i ∈ range n, (dgt w h i : ℤ) * (2 ^ s) ^ i
  | 0 => by simp [up]
  | n + 1 => by
    have e : up s w h (n + 1) = up s w h n + Nat.shiftLeft (dgt w h n) (s * n) := rfl
    rw [e, Nat.cast_add, up_eq s w h n, sl_cast, sum_range_succ, pow_mul]
theorem bi_eq (s w : ℕ) : ∀ n, ((bi s w n : ℕ) : ℤ) = ∑ i ∈ range n, (2 : ℤ) ^ (w - 1) * (2 ^ s) ^ i
  | 0 => by simp [bi]
  | n + 1 => by
    have e : bi s w (n + 1) = bi s w n + Nat.shiftLeft (Nat.shiftLeft 1 (Nat.pred w)) (s * n) := rfl
    rw [e, Nat.cast_add, bi_eq s w n, sl_cast, bias_cast, sum_range_succ, pow_mul]

theorem up3_eq (L : Lay) (w h : ℕ) : ∀ ms : List Mon, ((up3 L w h ms : ℕ) : ℤ) = (ms.map fun m => (dgt w h m.i : ℤ) * eval (kp L) (mon m)).sum
  | [] => by simp [up3]
  | m :: ms => by
    have e : up3 L w h (m :: ms) = Nat.shiftLeft (dgt w h m.i) (L.m m) + up3 L w h ms := rfl
    rw [e, Nat.cast_add, up3_eq L w h ms, sl_cast, List.map_cons, List.sum_cons, m_eq]
theorem bi3_eq (L : Lay) (w : ℕ) : ∀ ms : List Mon, ((bi3 L w ms : ℕ) : ℤ) = (ms.map fun m => (2 : ℤ) ^ (w - 1) * eval (kp L) (mon m)).sum
  | [] => by simp [bi3]
  | m :: ms => by
    have e : bi3 L w (m :: ms) = Nat.shiftLeft (Nat.shiftLeft 1 (Nat.pred w)) (L.m m) + bi3 L w ms := rfl
    rw [e, Nat.cast_add, bi3_eq L w ms, sl_cast, bias_cast, List.map_cons, List.sum_cons, m_eq]

theorem pol_eq (L : Lay) (w h : ℕ) (ms : List Mon) : (up3 L w h ms : ℤ) - bi3 L w ms = eval (kp L) (pol ms w h) := by
  rw [up3_eq, bi3_eq]
  induction ms with
  | nil => simp [pol]
  | cons m ms ih =>
    have e : pol (m :: ms) w h = MvPolynomial.C (dz w h m.i) * mon m + pol ms w h := by simp [pol]
    rw [e, map_add, ← ih, map_mul, eval_C, dz]
    simp only [List.map_cons, List.sum_cons]
    ring

theorem fc_eq (x : ℕ) (f : ℕ → ℕ) : fc x f = f x := by cases x <;> rfl

theorem sq1_eq (p b : ℕ) : ((sq1 p b : ℕ) : ℤ) = ((p : ℤ) - b) ^ 2 := by
  have e : sq1 p b = (p - b + (b - p)) * (p - b + (b - p)) := by unfold sq1; rw [fc_eq, fc_eq]; rfl
  rw [e]
  rcases le_total p b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_mul, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_mul, Nat.cast_sub h]; ring

theorem sqsum_eq (L : Lay) (w : ℕ) (ms : List Mon) (hs : List ℕ) : ((sqsum L w ms hs : ℕ) : ℤ) = eval (kp L) (hs.map fun h => pol ms w h ^ 2).sum := by
  unfold sqsum
  rw [fc_eq]
  induction hs with
  | nil => simp
  | cons h hs ih =>
    show ((sq1 (up3 L w h ms) (bi3 L w ms) + _ : ℕ) : ℤ) = _
    rw [Nat.cast_add, ih, sq1_eq, pol_eq, List.map_cons, List.sum_cons, map_add, map_pow]

/-- **The kernel computes the value of the polynomial.** -/
theorem ek_eq (L : Lay) : ∀ e : Ex, ek L e = eval (kp L) (sem e)
  | .cst z => by simp only [sem, eval_C]; rfl
  | .var v => by
    show Int.ofNat (Nat.shiftLeft 1 (L.e v)) = _
    rw [Int.ofNat_eq_natCast, sl_cast, e_eq, Nat.cast_one, one_mul, sem, eval_X]
  | .add a b => by
    show ek L a + ek L b = _
    rw [ek_eq L a, ek_eq L b, sem, map_add]
  | .sub a b => by
    show ek L a - ek L b = _
    rw [ek_eq L a, ek_eq L b, sem, map_sub]
  | .mul a b => by
    show ek L a * ek L b = _
    rw [ek_eq L a, ek_eq L b, sem, map_mul]
  | .p1 v w n h => by
    show Int.subNatNat (up (L.e v) w h n) (bi (L.e v) w n) = _
    rw [Int.subNatNat_eq_coe, up_eq, bi_eq, ← sum_sub_distrib, sem, map_sum, e_eq]
    exact sum_congr rfl fun i _ => by rw [map_mul, eval_C, map_pow, eval_X, dz]; ring
  | .sqs ms w hs => by
    show Int.ofNat (sqsum L w ms hs) = _
    rw [Int.ofNat_eq_natCast, sqsum_eq, sem]

/-! ## The bounds -/

theorem dz_abs (w h i : ℕ) : |dz w h i| ≤ ((Nat.shiftLeft 1 (Nat.pred w) : ℕ) : ℤ) ∨ w = 0 := by
  rcases Nat.eq_zero_or_pos w with g | g
  · exact Or.inr g
  · left
    rw [bias_cast]
    have h1 : dgt w h i < 2 ^ w := by
      show _ % (1 <<< w) < _
      rw [Nat.one_shiftLeft]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have h2 : (2 : ℕ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
    have h3 : (dgt w h i : ℤ) < 2 * 2 ^ (w - 1) := by rw [h2] at h1; exact_mod_cast h1
    have h4 : (0 : ℤ) ≤ dgt w h i := Int.natCast_nonneg _
    unfold dz
    rw [abs_le]; constructor <;> linarith

theorem dz_bd (w h i : ℕ) : |dz w h i| ≤ ((Nat.shiftLeft 1 (Nat.pred w) : ℕ) : ℤ) := by
  rcases dz_abs w h i with g | rfl
  · exact g
  · have : dgt 0 h i = 0 := by
      show _ % (1 <<< 0) = 0
      rw [Nat.shiftLeft_zero, Nat.mod_one]
    rw [dz, this, bias_cast]; simp

theorem bd_sum {ι : Type} (s : Finset ι) (f : ι → Poly) (B d : ℕ) (h : ∀ i ∈ s, Bd (f i) B d) : Bd (∑ i ∈ s, f i) (s.card * B) d := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, card_empty, Nat.zero_mul]; exact Bd.zero.mono le_rfl (Nat.zero_le _)
  | insert a s ha ih =>
    rw [sum_insert ha, card_insert_of_notMem ha]
    refine ((h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))).mono (le_of_eq (by ring)) le_rfl

theorem bd_list {α : Type} (l : List α) (f : α → Poly) (B d : ℕ) (h : ∀ x ∈ l, Bd (f x) B d) : Bd (l.map f).sum (len l * B) d := by
  induction l with
  | nil => rw [List.map_nil, List.sum_nil]; exact Bd.zero.mono (Nat.zero_le _) (Nat.zero_le _)
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    have e : len (a :: l) = len l + 1 := rfl
    rw [e]
    exact ((h a List.mem_cons_self).add (ih fun x hx => h x (List.mem_cons_of_mem _ hx))).mono (le_of_eq (by ring)) le_rfl

theorem bd_mon (m : Mon) : Bd (mon m) 1 (m.a + (m.b + m.c)) := by
  have := (((Bd.X 0).pow m.a).mul ((Bd.X 1).pow m.b)).mul ((Bd.X 2).pow m.c)
  exact this.mono (by simp) (by omega)

theorem mdg_le : ∀ (ms : List Mon), ∀ m ∈ ms, m.a + (m.b + m.c) ≤ mdg ms
  | [], _, h => absurd h List.not_mem_nil
  | m :: ms, x, h => by
    have e : mdg (m :: ms) = max (m.a + (m.b + m.c)) (mdg ms) := rfl
    rw [e]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (mdg_le ms x h).trans (le_max_right _ _)

theorem bd_pol (ms : List Mon) (w h : ℕ) : Bd (pol ms w h) (len ms * Nat.shiftLeft 1 (Nat.pred w)) (mdg ms) := by
  refine bd_list ms _ _ _ fun m hm => ?_
  exact ((Bd.C (dz_bd w h m.i)).mul (bd_mon m)).mono (le_of_eq (Nat.mul_one _)) (by rw [Nat.zero_add]; exact mdg_le ms m hm)

theorem bd_sem : ∀ e : Ex, Bd (sem e) (nb e) (dg e)
  | .cst z => Bd.C (le_of_eq (Int.natCast_natAbs z).symm)
  | .var v => Bd.X (vi v)
  | .add a b => by
    have h : Bd (sem a + sem b) (nb a + nb b) (max (dg a) (dg b)) := ((bd_sem a).mono le_rfl (le_max_left _ _)).add ((bd_sem b).mono le_rfl (le_max_right _ _))
    exact h
  | .sub a b => by
    have h : Bd (sem a - sem b) (nb a + nb b) (max (dg a) (dg b)) := ((bd_sem a).mono le_rfl (le_max_left _ _)).sub ((bd_sem b).mono le_rfl (le_max_right _ _))
    exact h
  | .mul a b => (bd_sem a).mul (bd_sem b)
  | .p1 v w n h => by
    have h : Bd (∑ i ∈ range n, MvPolynomial.C (dz w h i) * X (vi v) ^ i) (n * Nat.shiftLeft 1 (Nat.pred w)) (n - 1) := by
      have := bd_sum (range n) (fun i => MvPolynomial.C (dz w h i) * X (vi v) ^ i : ℕ → Poly) (Nat.shiftLeft 1 (Nat.pred w)) (n - 1) fun i hi => by
        have hi := mem_range.1 hi
        exact ((Bd.C (dz_bd w h i)).mul ((Bd.X (vi v)).pow i)).mono (by simp) (by omega)
      rwa [card_range] at this
    exact h
  | .sqs ms w hs => by
    have h : Bd (hs.map fun h => pol ms w h ^ 2).sum (len hs * (len ms * Nat.shiftLeft 1 (Nat.pred w)) ^ 2) (mdg ms * 2) :=
      bd_list hs _ _ _ fun h _ => (bd_pol ms w h).pow 2
    exact h

/-! ## The digits are the coefficients -/

open CAP (slot packSum) in
theorem slot_and (w a b j : ℕ) : slot w (a &&& b) j = slot w a j &&& slot w b j := by
  show ((a &&& b) >>> (w * j)) &&& CAP.mask w = ((a >>> (w * j)) &&& CAP.mask w) &&& ((b >>> (w * j)) &&& CAP.mask w)
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_and, Nat.testBit_shiftRight]
  cases a.testBit (w * j + i) <;> cases b.testBit (w * j + i) <;> cases (CAP.mask w).testBit i <;> rfl

theorem lt_of_and {x W e : ℕ} (he : e ≤ W) (hx : x < 2 ^ W) (h : x &&& (2 ^ W - 2 ^ e) = 0) : x < 2 ^ e := by
  by_contra hc
  obtain ⟨i, hi, hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (not_lt.1 hc)
  have hiW : i < W := by
    by_contra h'
    have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 h')))
    rw [this] at hb; exact absurd hb (by decide)
  have e1 : 2 ^ W - 2 ^ e = 2 ^ e * (2 ^ (W - e) - 1) := by
    rw [Nat.mul_sub, ← pow_add, mul_one]; congr 2; omega
  have h2 : (x &&& (2 ^ W - 2 ^ e)).testBit i = true := by
    rw [Nat.testBit_and, hb, e1, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
    simp; omega
  rw [h] at h2; simp at h2

theorem ones_eq {W : ℕ} (hW : 1 ≤ W) (n : ℕ) : ones W n = ∑ j ∈ range n, 2 ^ (W * j) := by
  have h2 : 2 ≤ 2 ^ W := by calc 2 = 2 ^ 1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hW
  have h := Nat.geomSum_eq h2 n
  show ((1 <<< (W * n)) - 1) / ((1 <<< W) - 1) = _
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, pow_mul, ← h]
  exact sum_congr rfl fun j _ => (pow_mul _ _ _).symm

open CAP (slot packSum) in
theorem small_sound {W n d : ℕ} (hd : d < W) {v : ℤ} (h : small W n d v = true) :
    ∃ f : ℕ → ℤ, (∀ j, |f j| ≤ 2 ^ d) ∧ v = ∑ j ∈ range n, f j * (2 ^ W) ^ j := by
  have hW : 1 ≤ W := by omega
  obtain ⟨t, ht, h1⟩ : ∃ t : ℕ, v + ((ones W n * 2 ^ d : ℕ) : ℤ) = t ∧
      an (Nat.blt t (Nat.shiftLeft 1 (Nat.mul W n))) (Nat.beq (Nat.land t (Nat.mul (ones W n) (Nat.sub (Nat.shiftLeft 1 W) (Nat.shiftLeft 1 (Nat.succ d))))) 0) = true := by
    unfold small at h
    have e : Int.add v (Int.ofNat (Nat.shiftLeft (ones W n) d)) = v + ((ones W n * 2 ^ d : ℕ) : ℤ) := by
      show v + ((ones W n <<< d : ℕ) : ℤ) = _
      rw [Nat.shiftLeft_eq]
    rw [e] at h
    rcases hc : v + ((ones W n * 2 ^ d : ℕ) : ℤ) with t | t
    · rw [hc] at h; exact ⟨t, rfl, h⟩
    · rw [hc] at h; exact absurd (show false = true from h) Bool.false_ne_true
  rw [an_iff, Nat.blt_eq] at h1
  obtain ⟨h1, h2⟩ := h1
  have h1 : t < 2 ^ (W * n) := by
    have : t < 1 <<< (W * n) := h1
    rwa [Nat.one_shiftLeft] at this
  have h2 : t &&& (ones W n * (2 ^ W - 2 ^ (d + 1))) = 0 := by
    have : t &&& (ones W n * (1 <<< W - 1 <<< (d + 1))) = 0 := Nat.eq_of_beq_eq_true h2
    rwa [Nat.one_shiftLeft, Nat.one_shiftLeft] at this
  have hc : 2 ^ W - 2 ^ (d + 1) < 2 ^ W := Nat.sub_lt (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have e3 : ones W n * (2 ^ W - 2 ^ (d + 1)) = packSum W n fun _ => 2 ^ W - 2 ^ (d + 1) := by
    unfold packSum
    rw [ones_eq hW, sum_mul]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have h4 : ∀ j < n, slot W t j < 2 ^ (d + 1) := fun j hj => by
    refine lt_of_and (W := W) hd (CAP.slot_lt W t j) ?_
    have := slot_and W t (ones W n * (2 ^ W - 2 ^ (d + 1))) j
    rw [h2, e3, CAP.slot_packSum W n _ (fun _ _ => hc) j hj, CAP.slot_eq] at this
    simpa using this.symm
  refine ⟨fun j => if j < n then (slot W t j : ℤ) - 2 ^ d else 0, fun j => ?_, ?_⟩
  · dsimp only
    split_ifs with hj
    · have h5 := h4 j hj
      have h6 : (slot W t j : ℤ) < 2 * 2 ^ d := by rw [pow_succ'] at h5; exact_mod_cast h5
      have h7 : (0 : ℤ) ≤ slot W t j := Int.natCast_nonneg _
      rw [abs_le]; constructor <;> linarith
    · simp
  · have h5 : (t : ℤ) = ∑ j ∈ range n, (slot W t j : ℤ) * (2 ^ W) ^ j := by
      conv_lhs => rw [← CAP.packSum_slot W n t h1]
      unfold packSum
      push_cast
      exact sum_congr rfl fun j _ => by rw [pow_mul]
    have h6 : ((ones W n * 2 ^ d : ℕ) : ℤ) = ∑ j ∈ range n, 2 ^ d * (2 ^ W) ^ j := by
      rw [ones_eq hW]
      push_cast
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by rw [pow_mul]; ring
    have h7 : v = t - ((ones W n * 2 ^ d : ℕ) : ℤ) := by linarith
    rw [h7, h5, h6, ← sum_sub_distrib]
    exact sum_congr rfl fun j hj => by dsimp only; rw [if_pos (mem_range.1 hj)]; ring

/-- the parameters for the lemmas on layouts -/
def pa (W k1 k2 G : ℕ) : Params := ⟨W, k1, k2, k2 * G + 1, G, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

theorem coeff_small {W k1 k2 G d : ℕ} (hd : d < W) (hL : LayoutInj G k1 k2) (hk1 : 1 ≤ k1) (hk : k1 ≤ k2) {F : Poly} {B : ℕ} (hB : Bd F B G) (hW : B < 2 ^ (W - 1))
    (h : small W (k2 * G + 1) d (eval (kp ⟨W, k1, k2⟩) F) = true) : ∀ m, |coeff m F| ≤ 2 ^ d := by
  classical
  obtain ⟨f, hf, e⟩ := small_sound hd h
  have hdeg : ∀ m ∈ F.support, m 0 + m 1 + m 2 ≤ G := fun m hm => CAP.Wsos.degree_le hB.totalDegree_le hm
  have hpos : ∀ m ∈ F.support, CAP.Wsos.pos (pa W k1 k2 G) m < k2 * G + 1 := fun m hm =>
    Nat.lt_succ_of_le ((CAP.Wsos.pos_le (pa W k1 k2 G) hk1 hk m).trans (Nat.mul_le_mul_left _ (hdeg m hm)))
  have hinj : ∀ m ∈ F.support, ∀ m' ∈ F.support, CAP.Wsos.pos (pa W k1 k2 G) m = CAP.Wsos.pos (pa W k1 k2 G) m' → m = m' := fun m hm m' hm' e =>
    CAP.Wsos.eq_of_pos_eq (P := pa W k1 k2 G) hL (hdeg m hm) (hdeg m' hm') e
  have e1 : eval (kp ⟨W, k1, k2⟩) F = ∑ j ∈ range (k2 * G + 1), (∑ m ∈ F.support with CAP.Wsos.pos (pa W k1 k2 G) m = j, coeff m F) * (2 ^ W) ^ j := by
    have := CAP.Wsos.ev_eq (pa W k1 k2 G) F
    have e2 : CAP.Wsos.ev (pa W k1 k2 G) F = eval (kp ⟨W, k1, k2⟩) F := rfl
    rw [← e2, this, ← sum_fiberwise_of_maps_to (g := CAP.Wsos.pos (pa W k1 k2 G)) (t := range (k2 * G + 1)) fun m hm => mem_range.2 (hpos m hm)]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun m hm => ?_
    rw [(mem_filter.1 hm).2, ← pow_mul]; rfl
  have fib : ∀ m ∈ F.support, ∑ m' ∈ F.support with CAP.Wsos.pos (pa W k1 k2 G) m' = CAP.Wsos.pos (pa W k1 k2 G) m, coeff m' F = coeff m F := fun m hm =>
    sum_eq_single_of_mem m (mem_filter.2 ⟨hm, rfl⟩) fun b hb hne => absurd (hinj b (mem_filter.1 hb).1 m hm (mem_filter.1 hb).2) hne
  have hW2 : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by rw [← pow_succ']; congr 1; omega
  have hB' : (B : ℤ) < 2 ^ (W - 1) := by exact_mod_cast hW
  have hd' : (2 : ℤ) ^ d ≤ 2 ^ (W - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have fb : ∀ j, |∑ m ∈ F.support with CAP.Wsos.pos (pa W k1 k2 G) m = j, coeff m F| ≤ B := fun j => by
    by_cases hne : (F.support.filter fun m => CAP.Wsos.pos (pa W k1 k2 G) m = j).Nonempty
    · obtain ⟨m, hm⟩ := hne
      rw [← (mem_filter.1 hm).2, fib m (mem_filter.1 hm).1]
      exact hB.coeff_le m
    · rw [not_nonempty_iff_eq_empty.1 hne, sum_empty, abs_zero]; exact Int.natCast_nonneg _
  have key := HE.FP.digits_unique (2 ^ W) (k2 * G + 1) (fun j => (∑ m ∈ F.support with CAP.Wsos.pos (pa W k1 k2 G) m = j, coeff m F) - f j) (fun j => by
      refine (abs_sub _ _).trans_lt ?_
      have := fb j; have := hf j
      linarith) (by
      rw [← sub_eq_zero.2 (e1.symm.trans e), ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by ring)
  intro m
  by_cases hm : m ∈ F.support
  · have := key _ (hpos m hm)
    rw [fib m hm, sub_eq_zero] at this
    rw [this]; exact hf _
  · rw [notMem_support_iff.1 hm, abs_zero]; positivity

/-! ## Real numbers -/

/-- the value of an expression at a real point -/
noncomputable def er (x : Fin 3 → ℝ) (e : Ex) : ℝ := aeval x (sem e)

variable {x : Fin 3 → ℝ}

theorem er_cst (z : ℤ) : er x (.cst z) = z := by simp [er, sem]
theorem er_var (v : ℕ) : er x (.var v) = x (vi v) := by simp [er, sem]
theorem er_add (a b : Ex) : er x (.add a b) = er x a + er x b := by simp [er, sem]
theorem er_sub (a b : Ex) : er x (.sub a b) = er x a - er x b := by simp [er, sem]
theorem er_mul (a b : Ex) : er x (.mul a b) = er x a * er x b := by simp [er, sem]
theorem er_p1 (v w n h : ℕ) : er x (.p1 v w n h) = ∑ i ∈ range n, (dz w h i : ℝ) * x (vi v) ^ i := by simp [er, sem]
theorem er_sqs (ms : List Mon) (w : ℕ) (hs : List ℕ) : 0 ≤ er x (.sqs ms w hs) := by
  simp only [er, sem, map_list_sum]
  refine List.sum_nonneg fun y hy => ?_
  simp only [List.map_map, List.mem_map, Function.comp] at hy
  obtain ⟨h, -, rfl⟩ := hy
  rw [map_pow]; exact sq_nonneg _

theorem abs_le_of_coeff {W k1 k2 G d : ℕ} (hL : LayoutInj G k1 k2) (hk1 : 1 ≤ k1) (hk : k1 ≤ k2) {F : Poly} (hG : F.totalDegree ≤ G) (h : ∀ m, |coeff m F| ≤ 2 ^ d)
    (hx : ∀ i, |x i| ≤ 1) : |aeval x F| ≤ ((k2 * G + 1 : ℕ) : ℝ) * 2 ^ d := by
  have hdeg : ∀ m ∈ F.support, m 0 + m 1 + m 2 ≤ G := fun m hm => CAP.Wsos.degree_le hG hm
  have hc : F.support.card ≤ k2 * G + 1 := by
    rw [← card_range (k2 * G + 1)]
    exact card_le_card_of_injOn (CAP.Wsos.pos (pa W k1 k2 G)) (fun m hm => mem_coe.2 (mem_range.2 (Nat.lt_succ_of_le ((CAP.Wsos.pos_le (pa W k1 k2 G) hk1 hk m).trans
      (Nat.mul_le_mul_left _ (hdeg m hm)))))) fun m hm m' hm' e => CAP.Wsos.eq_of_pos_eq (P := pa W k1 k2 G) hL (hdeg m hm) (hdeg m' hm') e
  rw [aeval_def, eval₂_eq']
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ m ∈ F.support, |algebraMap ℤ ℝ (coeff m F) * ∏ i, x i ^ m i| ≤ 2 ^ d := fun m _ => by
    rw [abs_mul]
    have h2 : |∏ i, x i ^ m i| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one (fun i _ => abs_nonneg _) fun i _ => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i)
    have h3 : |algebraMap ℤ ℝ (coeff m F)| ≤ 2 ^ d := by
      rw [eq_intCast]
      have := h m
      rw [← Int.cast_abs]
      exact_mod_cast this
    calc _ ≤ (2 : ℝ) ^ d * 1 := mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  refine (sum_le_sum h1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

/-- **The test of a pattern**: `cleared` and the weighted sums of squares are almost equal on the cube. -/
theorem patOk_sound {C : Cert} {W G k1 k2 : ℕ} {P : Pat} (hd : P.d < W) (hL : LayoutInj G k1 k2) (hk1 : 1 ≤ k1) (hk : k1 ≤ k2) (h : patOk C W G k1 k2 P = true)
    (hx : ∀ i, |x i| ≤ 1) : |er x (C.cleared P.d1 P.d2 P.d3 P.lam) - er x (C.squares P)| ≤ ((k2 * G + 1 : ℕ) : ℝ) * 2 ^ P.d := by
  obtain ⟨e, he⟩ : ∃ e : Ex, e = .sub (C.cleared P.d1 P.d2 P.d3 P.lam) (C.squares P) := ⟨_, rfl⟩
  have h' : an (Nat.ble (dg e) G) (an (Nat.blt (nb e) (Nat.shiftLeft 1 (Nat.pred W))) (small W (Nat.succ (Nat.mul k2 G)) P.d (ek ⟨W, k1, k2⟩ e))) = true := by rw [he]; exact h
  rw [an_iff, an_iff, Nat.blt_eq, ek_eq] at h'
  obtain ⟨h1, h2, h3⟩ := h'
  have hB : Bd (sem e) (nb e) G := (bd_sem e).mono le_rfl (Nat.le_of_ble_eq_true h1)
  have h2 : nb e < 2 ^ (W - 1) := by
    have : nb e < 1 <<< (W - 1) := h2
    rwa [Nat.one_shiftLeft] at this
  have h4 := abs_le_of_coeff (W := W) (x := x) hL hk1 hk hB.totalDegree_le (coeff_small hd hL hk1 hk hB h2 h3) hx
  rw [← er_sub, ← he]
  exact h4

end HE.N11.Ty
