import N11.BoxPoly

/-!
# The parts with `p = 1 / (1 - t)` of a triple

`pair_spec`: the numbers `pp0`, `part1`, `part2` (M12 and M13 of one pair) denote functions `f0, f1, f2` with `f0 + p f1 + p^2 f2 ≥ 0` on the cube.
`bal1_den`, `bal2_den`: the parts of the balance equations in `F1` and `F2`.
-/

namespace HE.N11.Box

open CAP CAP.Wsos MvPolynomial Finset

/-- the numbers of the two other pairs -/
def o1 (r : Fin 3) : Fin 3 := ![1, 0, 0] r
def o2 (r : Fin 3) : Fin 3 := ![2, 2, 1] r
def othL (r : Fin 3) : List (ℕ × ℕ × ℕ) := [(0, 0, 0), ex (o1 r), ex (o2 r)]
theorem oth_eq (r : Fin 3) : oth r = (othL r).map (sl PT) := by fin_cases r <;> decide

/-- the size of the parameters -/
structure Par (C : Cert) : Prop where
  na : C.na ≤ 64
  nc : C.nc ≤ 64
  nd : C.nd ≤ 64
  s9 : C.s9 ≤ 90
  b1 : 1 ≤ C.b12
  b2 : C.b12 ≤ 64
  s12 : 2 * C.b12 + C.s12 ≤ 133
  s13 : 2 * C.b12 + C.s13 ≤ 133
  k0 : C.k0 ≤ 182
  k1 : C.k1 ≤ 182
  k2 : C.k2 ≤ 182

variable {C : Cert}

/-- the size of an entry of a column -/
def VB (C : Cert) : ℕ := 3 * 2 ^ (C.b12 - 1)
def UB (C : Cert) : ℕ := 2 ^ (2 * C.b12)

theorem VB_sq (hC : Par C) : VB C * VB C ≤ 3 * UB C := by
  unfold VB UB
  obtain ⟨b, hb⟩ : ∃ b, C.b12 = b + 1 := ⟨C.b12 - 1, by have := hC.b1; omega⟩
  rw [hb, Nat.add_sub_cancel, show 2 * (b + 1) = 2 * b + 2 by ring, pow_add]
  have e : 3 * 2 ^ b * (3 * 2 ^ b) = 9 * 2 ^ (2 * b) := by rw [two_mul, pow_add]; ring
  rw [e]
  omega

theorem U12 (hC : Par C) : 2 ^ C.s12 * UB C ≤ 2 ^ 133 := by
  unfold UB; rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by have := hC.s12; omega)
theorem U13 (hC : Par C) : 2 ^ C.s13 * UB C ≤ 2 ^ 133 := by
  unfold UB; rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by have := hC.s13; omega)

theorem col_b (hC : Par C) (r : Fin 3) (x : ℕ) : ∃ f, Den PT (col C.b12 (oth r) x) (VB C) 1 f := by
  have h := colT (w := C.b12) hC.b1 (hC.b2.trans (by norm_num)) (L := othL r) (by fin_cases r <;> decide) (Nat.mul x (onesm C.b12 (oth r) 0)) (D := 1)
    (by fin_cases r <;> decide) (by
      refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (show C.b12 - 1 ≤ 64 by have := hC.b2; omega))).trans ?_
      fin_cases r <;> decide +kernel)
  rw [← oth_eq] at h
  exact h

theorem n12_le (i j k r : ℕ) : n12 C i j k r ≤ 3 := Nat.le_of_lt_succ (dg_lt 2 _ _)
theorem n13_le (i j k r : ℕ) : n13 C i j k r ≤ 3 := Nat.le_of_lt_succ (dg_lt 2 _ _)

theorem sum_le {n c B B' : ℕ} (h : n ≤ 3) (hB : B ≤ c * B') : n * B ≤ 3 * c * B' :=
  (Nat.mul_le_mul h hB).trans (by rw [Nat.mul_assoc])

/-- the first parts of `F1` and `F2` -/
noncomputable def part1 (C : Cert) (i j k r a b : ℕ) : ℕ :=
  Nat.add (Nat.shiftLeft (A01 C i j k r) (Nat.add C.s12 47)) (Nat.shiftLeft (Nat.add (Nat.mul (Nat.shiftLeft (ee C a b) 24) (B00 C i j k r)) (Nat.shiftLeft (Nat.mul (kk C a b) (B01 C i j k r)) 1)) C.s13)
noncomputable def part2 (C : Cert) (i j k r a b : ℕ) : ℕ :=
  Nat.add (Nat.shiftLeft (A00 C i j k r) (Nat.add C.s12 46)) (Nat.shiftLeft (Nat.mul (kk C a b) (B00 C i j k r)) C.s13)

theorem const_ee (a b : ℕ) : Den PT (ee C a b) (2 ^ 24) 0 (fun _ => (ee C a b : ℕ)) := (Den.const (ee C a b)).mono (Nat.sub_le _ _) le_rfl

theorem kk_den (a b : ℕ) : Den PT (kk C a b) (2 ^ 49) 0 (fun _ => (hh C a b : ℝ) ^ 2 - (ee C a b : ℝ) ^ 2) := by
  have e1 : ee C a b ≤ 2 ^ 24 := Nat.sub_le _ _
  have h1 : hh C a b ≤ 2 ^ 24 := (hh_lt C a b).le
  have h := subT (Den.const (P := PT) (sq (hh C a b))) (Den.const (P := PT) (sq (ee C a b)))
    (((Nat.mul_le_mul e1 e1).trans (by rw [← pow_add]; exact pow_le_pM (by norm_num))).trans (Nat.le_add_left _ _))
  refine (h.mono ?_ le_rfl).congr fun x => by unfold sq; simp only [Nat.mul_eq]; push_cast; ring
  exact (Nat.add_le_add (Nat.mul_le_mul h1 h1) (Nat.mul_le_mul e1 e1)).trans (by norm_num)

theorem sum_sq3 (n : ℕ) (u v w : ℕ → ℝ) (P g : ℝ) (hP : P * g = 2 ^ 23) :
    (2 ^ 47 * ∑ q ∈ range n, u q * w q + ∑ q ∈ range n, (2 ^ 23 * v q + w q * g) * (2 ^ 23 * v q + w q * g)) + P * (2 ^ 47 * ∑ q ∈ range n, u q * v q)
      + P ^ 2 * (2 ^ 46 * ∑ q ∈ range n, u q * u q) = ∑ q ∈ range n, (2 ^ 23 * (u q * P + v q) + w q * g) ^ 2 := by
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  linear_combination (-(2 ^ 24 * u q * w q)) * hP

theorem sum_sq2 (n : ℕ) (u v : ℕ → ℝ) (P : ℝ) :
    ∑ q ∈ range n, v q * v q + P * (2 * ∑ q ∈ range n, u q * v q) + P ^ 2 * ∑ q ∈ range n, u q * u q = ∑ q ∈ range n, (u q * P + v q) ^ 2 := by
  simp only [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun q _ => by ring

theorem gg_ee (a b : ℕ) (y : ℝ) : gg C a b y = (ee C a b : ℕ) - (hh C a b : ℕ) * y := by
  unfold gg
  rw [show ee C a b = 2 ^ 24 - cc C a b from rfl, Nat.cast_sub (cc_lt C a b).le]
  push_cast; ring

theorem pair_spec (hC : Par C) (i j k : ℕ) (r : Fin 3) {a b : ℕ} (hb : boxOk C a b) :
    ∃ f0 f1 f2, Den PT (pp0 C i j k r a b (sv r)) (2 ^ 188) 4 f0 ∧ Den PT (part1 C i j k r a b) (2 ^ 188) 2 f1 ∧ Den PT (part2 C i j k r a b) (2 ^ 188) 2 f2 ∧
      ∀ x : Fin 3 → ℝ, |x r| ≤ 1 → 0 < gg C a b (x r) → 0 ≤ f0 x + 2 ^ 23 / gg C a b (x r) * f1 x + (2 ^ 23 / gg C a b (x r)) ^ 2 * f2 x := by
  have hv : ∀ q l, ∃ f, Den PT (v12 C i j k r q l) (VB C) 1 f := fun q l => col_b hC r _
  have hw : ∀ q l, ∃ f, Den PT (v13 C i j k r q l) (VB C) 1 f := fun q l => col_b hC r _
  choose v v1 using hv
  choose w w1 using hw
  have hV := VB_sq hC
  have h2 := U12 hC
  have h3 := U13 hC
  have n2 := n12_le (C := C) i j k r
  have n3 := n13_le (C := C) i j k r
  have G := Gg_den hb r
  -- the sums
  have a00 : Den PT (A00 C i j k r) (9 * UB C) 2 _ := (sumN_den (fun q => (v1 q 0).mul (v1 q 0)) (n12 C i j k r)).mono (sum_le n2 hV) le_rfl
  have a01 : Den PT (A01 C i j k r) (9 * UB C) 2 _ := (sumN_den (fun q => (v1 q 0).mul (v1 q 1)) (n12 C i j k r)).mono (sum_le n2 hV) le_rfl
  have b00 : Den PT (B00 C i j k r) (9 * UB C) 2 _ := (sumN_den (fun q => (w1 q 0).mul (w1 q 0)) (n13 C i j k r)).land.mono (sum_le n3 hV) le_rfl
  have b01 : Den PT (B01 C i j k r) (9 * UB C) 2 _ := (sumN_den (fun q => (w1 q 0).mul (w1 q 1)) (n13 C i j k r)).land.mono (sum_le n3 hV) le_rfl
  have b11 : Den PT (B11 C i j k r) (9 * UB C) 2 _ := (sumN_den (fun q => (w1 q 1).mul (w1 q 1)) (n13 C i j k r)).land.mono (sum_le n3 hV) le_rfl
  have a11 : Den PT (A11 C i j k r (Gg C a b (sv r))) (3 * (3 * 2 ^ 50) * UB C) 4 _ :=
    (sumN_den (fun q => ((((v1 q 0).mul (v1 q 2)).shl 47).mono le_rfl (show _ ≤ 4 by norm_num)).add
      ((((v1 q 1).shl 23).mono le_rfl (show 1 ≤ 2 by norm_num)).add ((v1 q 2).mm G) |>.mul ((((v1 q 1).shl 23).mono le_rfl (show 1 ≤ 2 by norm_num)).add ((v1 q 2).mm G))))
      (n12 C i j k r)).mono (sum_le n2 (by
        calc _ = 2 ^ 47 * (VB C * VB C) + 9 * 2 ^ 46 * (VB C * VB C) := by ring
          _ ≤ 2 ^ 47 * (3 * UB C) + 9 * 2 ^ 46 * (3 * UB C) := Nat.add_le_add (Nat.mul_le_mul_left _ hV) (Nat.mul_le_mul_left _ hV)
          _ ≤ _ := by omega)) le_rfl
  -- the polynomial without `p`
  have H : Den PT (sq (hh C a b)) (2 ^ 48) 0 _ := ((Den.const (P := PT) (hh C a b)).mul (Den.const (hh C a b))).mono
    ((Nat.mul_le_mul (hh_lt C a b).le (hh_lt C a b).le).trans (by norm_num)) le_rfl
  have E := (const_ee (C := C) a b).mono (le_refl _) (Nat.zero_le 1) |>.add ((shx (Den.const (P := PT) (hh C a b)) r).mono (hh_lt C a b).le le_rfl)
  have nb := b00.negM (by
    show B00 C i j k r ≤ pM
    refine (Nat.and_le_right (m := mM)).trans ?_
    unfold mM pM bits; exact Nat.sub_le _ _)
  have p0 := (a11.shl C.s12).add ((((((H.mul (om_den r)).mul b11).mono le_rfl (show _ ≤ 4 by norm_num)).add (((b01.mul E).shl 24).mono le_rfl (show _ ≤ 4 by norm_num))).add
    ((nb.shl 46).mono le_rfl (show _ ≤ 4 by norm_num))).shl C.s13)
  have p1 := (a01.shl (Nat.add C.s12 47)).add (((((const_ee (C := C) a b).shl 24).mul b00).mono le_rfl (show _ ≤ 2 by norm_num)).add ((((kk_den (C := C) a b).mul b01).shl 1).mono le_rfl (show _ ≤ 2 by norm_num)) |>.shl C.s13)
  have p2 := (a00.shl (Nat.add C.s12 46)).add ((((kk_den (C := C) a b).mul b00).mono le_rfl (show _ ≤ 2 by norm_num)).shl C.s13)
  refine ⟨_, _, _, p0.mono ?_ le_rfl, p1.mono ?_ le_rfl, p2.mono ?_ le_rfl, fun x hx hg => ?_⟩
  · calc _ = 9 * 2 ^ 50 * (2 ^ C.s12 * UB C) + 9 * (2 ^ 50 + 2 ^ 46) * (2 ^ C.s13 * UB C) := by ring
      _ ≤ 9 * 2 ^ 50 * 2 ^ 133 + 9 * (2 ^ 50 + 2 ^ 46) * 2 ^ 133 := Nat.add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left _ h3)
      _ ≤ _ := by norm_num
  · calc _ = 9 * 2 ^ 47 * (2 ^ C.s12 * UB C) + 9 * (2 ^ 48 + 2 ^ 50) * (2 ^ C.s13 * UB C) := by rw [show Nat.add C.s12 47 = C.s12 + 47 from rfl, pow_add]; ring
      _ ≤ 9 * 2 ^ 47 * 2 ^ 133 + 9 * (2 ^ 48 + 2 ^ 50) * 2 ^ 133 := Nat.add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left _ h3)
      _ ≤ _ := by norm_num
  · calc _ = 9 * 2 ^ 46 * (2 ^ C.s12 * UB C) + 9 * 2 ^ 49 * (2 ^ C.s13 * UB C) := by rw [show Nat.add C.s12 46 = C.s12 + 46 from rfl, pow_add]; ring
      _ ≤ 9 * 2 ^ 46 * 2 ^ 133 + 9 * 2 ^ 49 * 2 ^ 133 := Nat.add_le_add (Nat.mul_le_mul_left _ h2) (Nat.mul_le_mul_left _ h3)
      _ ≤ _ := by norm_num
  · have hP : 2 ^ 23 / gg C a b (x r) * gg C a b (x r) = 2 ^ 23 := div_mul_cancel₀ _ hg.ne'
    set P := 2 ^ 23 / gg C a b (x r) with hPdef
    have k1 := sum_sq3 (n12 C i j k r) (fun q => v q 0 x) (fun q => v q 1 x) (fun q => v q 2 x) P _ hP
    have k2 := sum_sq2 (n13 C i j k r) (fun q => w q 0 x) (fun q => w q 1 x) P
    have l1 := (sum_nonneg fun q (_ : q ∈ range (n12 C i j k r)) => sq_nonneg (2 ^ 23 * (v q 0 x * P + v q 1 x) + v q 2 x * gg C a b (x r))).trans_eq k1.symm
    have l2 := (sum_nonneg fun q (_ : q ∈ range (n13 C i j k r)) => sq_nonneg (w q 0 x * P + w q 1 x)).trans_eq k2.symm
    have l3 := add_nonneg (mul_nonneg (pow_nonneg zero_le_two C.s12) l1) (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two C.s13) (mul_nonneg (sq_nonneg (hh C a b : ℝ)) (one_sub_sq hx))) l2)
    refine l3.trans_eq ?_
    simp only [sum_add_distrib, ← mul_sum]
    rw [gg_ee] at hP ⊢
    rw [show Nat.add C.s12 47 = C.s12 + 47 from rfl, show Nat.add C.s12 46 = C.s12 + 46 from rfl, pow_add, pow_add]
    generalize ∑ q ∈ range (n13 C i j k r), w q 0 x * w q 0 x = T00
    generalize ∑ q ∈ range (n13 C i j k r), w q 0 x * w q 1 x = T01
    generalize ∑ q ∈ range (n13 C i j k r), w q 1 x * w q 1 x = T11
    push_cast
    linear_combination (2 ^ C.s13 * (T00 * (2 * (ee C a b : ℝ) * P - P * ((ee C a b : ℝ) - hh C a b * x r) - 2 ^ 23) + T01 * (4 * (ee C a b : ℝ) - 2 * ((ee C a b : ℝ) - hh C a b * x r)))) * hP

/-! ## The balance equations -/

/-- the multiplier as a function of the box variable -/
noncomputable def mur (C : Cert) (i k : ℕ) (x : ℝ) : ℝ :=
  ((dg 56 C.be (Nat.mul 112 (Nat.add (Nat.mul 11 i) k)) : ℕ) : ℝ) - 2 ^ 55 + (((dg 56 C.be (Nat.add (Nat.mul 112 (Nat.add (Nat.mul 11 i) k)) 56) : ℕ) : ℝ) - 2 ^ 55) * x

theorem mu_den (i k : ℕ) (r : Fin 3) : Den PT (mu C i k (sv r)) (2 ^ 58) 1 (fun x => mur C i k (x r)) := by
  have one : Den PT 1 1 0 (fun _ => 1) := (Den.const (P := PT) 1).congr fun _ => by norm_num
  have a := ((Den.const (P := PT) (dg 56 C.be (Nat.mul 112 (Nat.add (Nat.mul 11 i) k)))).mono (dg_lt 56 _ _).le (Nat.zero_le 1)).add
    ((shx (Den.const (P := PT) (dg 56 C.be (Nat.add (Nat.mul 112 (Nat.add (Nat.mul 11 i) k)) 56))) r).mono (dg_lt 56 _ _).le le_rfl)
  have b := (((shx one r).add (one.mono (le_refl _) (Nat.zero_le 1))).shl 55).negM (by
    show (1 <<< sv r + 1) <<< 55 ≤ pM
    rw [Nat.shiftLeft_eq, Nat.one_shiftLeft]
    have h1 : 2 ^ sv r ≤ 2 ^ 2880 := Nat.pow_le_pow_right (by norm_num) (sv_le r)
    have h2 : 1 ≤ 2 ^ 2880 := Nat.one_le_two_pow
    calc (2 ^ sv r + 1) * 2 ^ 55 ≤ (2 ^ 2880 + 2 ^ 2880) * 2 ^ 55 := Nat.mul_le_mul_right _ (Nat.add_le_add h1 h2)
      _ = 2 ^ 2936 := by rw [← two_mul, ← pow_succ', ← pow_add]
      _ ≤ pM := pow_le_pM (by norm_num))
  exact ((a.add b).mono (by norm_num) le_rfl).congr fun x => by unfold mur; ring

theorem F1_den {i j k r a b d : ℕ} {ta tb : ℕ} {sa sb' : Fin 3} {f : (Fin 3 → ℝ) → ℝ} {ua ub : (Fin 3 → ℝ) → ℝ} (h : Den PT (part1 C i j k r a b) (2 ^ 188) 2 f)
    (ha : Den PT ta (2 ^ 23) 1 ua) (hb : Den PT tb (2 ^ 23) 1 ub) :
    Den PT (F1 C i j k r a b d ta tb (sv sa) (sv sb')) (2 ^ 189) 2 (fun x => f x + 2 ^ 79 * (mur C a d (x sa) * ua x + mur C b d (x sb') * ub x)) :=
  (h.add ((((mu_den a d sa).mul ha).add ((mu_den b d sb').mul hb)).shl 79)).mono (by norm_num) le_rfl

theorem F2_den {i j k r a b d : ℕ} {ta tb : ℕ} {sa sb' : Fin 3} {f : (Fin 3 → ℝ) → ℝ} {ua ub : (Fin 3 → ℝ) → ℝ} (h : Den PT (part2 C i j k r a b) (2 ^ 188) 2 f)
    (ha : Den PT ta (2 ^ 23) 1 ua) (hb : Den PT tb (2 ^ 23) 1 ub) :
    Den PT (F2 C i j k r a b d ta tb (sv sa) (sv sb')) (2 ^ 189) 2 (fun x => f x + 2 ^ 79 * ((mur C a d (x sa) - mur C b d (x sb')) * (ub x - ua x))) :=
  (h.add ((((mu_den a d sa).sb (mu_den b d sb')).mul (hb.sb ha)).shl 79)).mono (by norm_num) le_rfl

end HE.N11.Box
