import N11.BoxTriple

/-!
# What the test of a pair proves

`pair_test`: `pairOk` gives the inequality of the pair in one variable. All numbers stand for polynomials in the first variable of the layout `PN`.
-/

namespace HE.N11.Box

open CAP CAP.Wsos MvPolynomial Finset

variable {C : Cert}

theorem pN_eq : pN = 2 ^ Mb PN := by
  show 1 <<< 43264 = _
  rw [Nat.one_shiftLeft, show 43264 = Mb PN by decide]

theorem pow_le_pN {a : ℕ} (h : a ≤ 43264) : 2 ^ a ≤ pN := by
  show _ ≤ 1 <<< 43264
  rw [Nat.one_shiftLeft]
  exact Nat.pow_le_pow_right (by norm_num) h

theorem mN_eq : mN = bits (Mb PN) := by
  unfold mN
  rw [show 43264 = Mb PN by decide]

namespace Den
variable {n n' B B' d d' : ℕ} {f f' : (Fin 3 → ℝ) → ℝ}

theorem landN (h : Den PN n B d f) : Den PN (Nat.land n mN) B d f := by rw [mN_eq]; exact h.land

/-- `n + (2^M - n')` -/
theorem subN (h : Den PN n B d f) (h' : Den PN n' B' d f') (hn : n' ≤ pN) : Den PN (Nat.add n (Nat.sub pN n')) (B + B') d (fun x => f x - f' x) := by
  rw [pN_eq] at hn ⊢
  exact (h.add (h'.neg hn)).congr fun x => by ring

/-- `n + 2^M - n'` -/
theorem subN' (h : Den PN n B d f) (h' : Den PN n' B' d f') (hn : n' ≤ pN) : Den PN (Nat.sub (Nat.add n pN) n') (B + B') d (fun x => f x - f' x) := by
  rw [pN_eq] at hn ⊢
  exact h.sub h' (hn.trans (Nat.le_add_left _ _))

/-- a shift by the `a`-th power of the variable -/
theorem shN (h : Den PN n B d f) (a : ℕ) : Den PN (Nat.shiftLeft n (256 * a)) B (d + a) (fun x => f x * x 0 ^ a) := by
  have := h.shm (a, 0, 0)
  have e : sl PN (a, 0, 0) = 256 * a := by
    unfold sl
    show 256 * (a + 22 * 0 + 28 * 0) = _
    ring
  rw [e, show dgr (a, 0, 0) = a from rfl] at this
  exact this.congr fun x => by simp [mr]
end Den

theorem cN {c B : ℕ} (h : c ≤ B) (d : ℕ) : Den PN c B d (fun _ => (c : ℝ)) := (Den.const (P := PN) c).mono h (Nat.zero_le _)

theorem land_le_pN (n : ℕ) : Nat.land n mN ≤ pN := (Nat.and_le_right (m := mN)).trans (Nat.sub_le _ _)

/-! ## The box -/

theorem ge_den {i j : ℕ} (hb : boxOk C i j) : Den PN (ge C i j) (2 ^ 24) 1 (fun x => gg C i j (x 0)) := by
  have h := (cN (le_refl (ee C i j)) 1).subN' ((Den.const (P := PN) (hh C i j)).shN 1) (by
    show hh C i j <<< (256 * 1) ≤ pN
    rw [Nat.shiftLeft_eq]
    exact (Nat.mul_le_mul_right _ (hh_lt C i j).le).trans (by rw [← pow_add]; exact pow_le_pN (by norm_num)))
  refine (h.mono ?_ le_rfl).congr fun x => ?_
  · have h1 := hb.1; have h2 := cc_lt C i j
    have e : (ee C i j : ℕ) = 2 ^ 24 - cc C i j := rfl
    omega
  · rw [gg_ee, pow_one]

theorem te_den {i j : ℕ} : Den PN (te C i j) (2 ^ 26) 1 (fun x => tt C i j (x 0)) := by
  have h := ((cN (cc_lt C i j).le 1).subN (cN (le_refl 0x800000) 1) ((show 0x800000 = 2 ^ 23 by norm_num).le.trans (pow_le_pN (by norm_num)))).add
    (((Den.const (P := PN) (hh C i j)).shN 1).mono (hh_lt C i j).le le_rfl)
  refine (h.mono (by norm_num) le_rfl).congr fun x => ?_
  unfold tt; push_cast; ring

theorem qe_den {i j : ℕ} : Den PN (qe C i j) (2 ^ 53) 2 (fun x => 2 ^ 46 - tt C i j (x 0) ^ 2) := by
  have t := te_den (C := C) (i := i) (j := j)
  have h := (cN (le_refl 0x400000000000) 2).subN' ((t.mul t).landN) (land_le_pN _)
  exact (h.mono (by norm_num) le_rfl).congr fun x => by push_cast; ring

/-! ## The digits of the triples -/

/-- the function of the pair with the number `r` in a triple, from the digits of `e` -/
noncomputable def sh4r (e s : ℕ) (y : ℝ) : ℝ :=
  ((dg 184 e s : ℕ) : ℝ) * y + ((dg 184 e (Nat.mul 2 s) : ℕ) : ℝ) * y ^ 2 + (((dg 184 e (Nat.mul 3 s) : ℕ) : ℝ) * y ^ 3 + ((dg 184 e (Nat.mul 4 s) : ℕ) : ℝ) * y ^ 4)

theorem sh4_den (e s : ℕ) : Den PN (sh4 e s) (2 ^ 186) 4 (fun x => sh4r e s (x 0)) := by
  have h := fun s a (ha : a ≤ 4) => (((Den.const (P := PN) (dg 184 e s)).mono (dg_lt 184 _ _).le le_rfl).shN a).mono le_rfl (show 0 + a ≤ 4 by omega)
  have := ((h s 1 (by norm_num)).add (h (Nat.mul 2 s) 2 (by norm_num))).add ((h (Nat.mul 3 s) 3 (by norm_num)).add (h (Nat.mul 4 s) 4 (by norm_num)))
  exact (this.mono (by norm_num) le_rfl).congr fun x => by unfold sh4r; ring

/-- the summand of `third` -/
def thF {α : Type} (z : α) (f : ℕ → ℕ → ℕ → ℕ → α) (i j k : ℕ) : α := if k < i then f k i j 2 else if k = i then z else if k < j then f i k j 1 else if k = j then z else f i j k 0

theorem third_eq (f : ℕ → ℕ → ℕ → ℕ → ℕ) (i j : ℕ) : third f i j = sumN (thF 0 f i j) 11 := by
  unfold third
  congr 1
  funext k
  unfold thF
  have b1 : ∀ a b : ℕ, Nat.blt a b = decide (a < b) := fun a b => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    show Nat.ble (a + 1) b = true ↔ _
    rw [Nat.ble_eq]; exact Iff.rfl
  have b2 : ∀ a b : ℕ, Nat.beq a b = decide (a = b) := fun a b => by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; exact Nat.beq_refl b⟩
  simp only [b1, b2, Bool.cond_decide]

theorem third_den {f : ℕ → ℕ → ℕ → ℕ → ℕ} {F : ℕ → ℕ → ℕ → ℕ → (Fin 3 → ℝ) → ℝ} {B d : ℕ} (h : ∀ a b c r, Den PN (f a b c r) B d (F a b c r)) (i j : ℕ) :
    Den PN (third f i j) (11 * B) d (fun x => ∑ k ∈ range 11, thF 0 (fun a b c r => F a b c r x) i j k) := by
  rw [third_eq]
  refine sumN_den (f := fun k x => thF 0 (fun a b c r => F a b c r x) i j k) (fun k => ?_) 11
  unfold thF
  split_ifs
  · exact h _ _ _ _
  · exact (cN (Nat.zero_le B) d).congr fun x => by simp
  · exact h _ _ _ _
  · exact (cN (Nat.zero_le B) d).congr fun x => by simp
  · exact h _ _ _ _

/-- nine third points -/
theorem third_const {i j : ℕ} (h : i < j) (hj : j < 11) (c : ℝ) : ∑ k ∈ range 11, thF 0 (fun _ _ _ _ => c) i j k = 9 * c := by
  have e : ∀ k, thF 0 (fun _ _ _ _ => c) i j k = c - (if k = i then c else 0) - (if k = j then c else 0) := fun k => by
    unfold thF
    split_ifs <;> first | (exfalso; omega) | ring
  rw [sum_congr rfl fun k _ => e k, sum_sub_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq', if_pos (mem_range.mpr (h.trans hj)), if_pos (mem_range.mpr hj), sum_const, card_range]
  simp only [nsmul_eq_mul]; push_cast; ring

theorem third_add (f g : ℕ → ℕ → ℕ → ℕ → ℝ) (i j : ℕ) :
    ∑ k ∈ range 11, thF 0 f i j k + ∑ k ∈ range 11, thF 0 g i j k = ∑ k ∈ range 11, thF 0 (fun a b c r => f a b c r + g a b c r) i j k := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold thF
  split_ifs <;> simp

/-! ## The diagonal terms of the rooted forms -/

theorem g2_real {g m : ℕ} {v : ℕ → ℕ → ℤ} (h : GS 22 g m v) {r s : ℕ} (hr : r < 22) (hs : s < 22) : ((g2 g r s : ℕ) : ℝ) = 2 ^ 77 + gr m v r s := by
  have := h.real hr hs
  unfold gr
  rw [← this]
  unfold g2
  rw [show Nat.add (Nat.mul 108 r) (Nat.mul 2484 s) = 108 * (r + (22 + 1) * s) by show 108 * r + 2484 * s = _; ring]

theorem g2_lt (g r s : ℕ) : g2 g r s < 2 ^ 78 := dg_lt _ _ _

noncomputable def dAr (m : ℕ) (v : ℕ → ℕ → ℤ) (i j : ℕ) (y : ℝ) : ℝ :=
  2 * gr m v (2 * i) (2 * j) * y + (2 * gr m v (2 * i) (2 * j + 1) + gr m v (2 * j) (2 * j)) * y ^ 2 + (2 * gr m v (2 * j) (2 * j + 1) * y ^ 3 + gr m v (2 * j + 1) (2 * j + 1) * y ^ 4)
noncomputable def dCr (m : ℕ) (v : ℕ → ℕ → ℤ) (j : ℕ) (y : ℝ) : ℝ := gr m v (2 * j) (2 * j) + 2 * gr m v (2 * j) (2 * j + 1) * y + gr m v (2 * j + 1) (2 * j + 1) * y ^ 2

/-- a shift by `256 a + 1` -/
theorem sh1 {n B d : ℕ} {f : (Fin 3 → ℝ) → ℝ} (h : Den PN n B d f) (a : ℕ) : Den PN (Nat.shiftLeft n (1 + 256 * a)) (2 * B) (d + a) (fun x => 2 * f x * x 0 ^ a) := by
  have := (h.shl 1).shN a
  rw [show Nat.shiftLeft (Nat.shiftLeft n 1) (256 * a) = Nat.shiftLeft n (1 + 256 * a) from (Nat.shiftLeft_add _ _ _).symm] at this
  exact (this.mono (by norm_num) le_rfl).congr fun x => by ring

theorem dA_den {vA : ℕ → ℕ → ℕ → ℤ} (h : ∀ i, GS 22 (GA C i) C.na (vA i)) {i j : ℕ} (hi : i < 11) (hj : j < 11) :
    Den PN (dA C i j) (2 ^ 81) 4 (fun x => dAr C.na (vA i) i j (x 0) + 2 ^ 77 * (2 * x 0 + 3 * x 0 ^ 2 + (2 * x 0 ^ 3 + x 0 ^ 4))) := by
  have g := fun r s => (Den.const (P := PN) (g2 (GA C i) r s)).mono (g2_lt _ _ _).le le_rfl
  have a1 := (sh1 (g (2 * i) (2 * j)) 1).mono le_rfl (show 0 + 1 ≤ 4 by norm_num)
  have a2 := ((((g (2 * i) (2 * j + 1)).shl 1).add (g (2 * j) (2 * j))).shN 2).mono le_rfl (show 0 + 2 ≤ 4 by norm_num)
  have a3 := (sh1 (g (2 * j) (2 * j + 1)) 3).mono le_rfl (show 0 + 3 ≤ 4 by norm_num)
  have a4 := ((g (2 * j + 1) (2 * j + 1)).shN 4).mono le_rfl (show 0 + 4 ≤ 4 by norm_num)
  refine (((a1.add a2).add (a3.add a4)).mono (by norm_num) le_rfl).congr fun x => ?_
  have e := fun r s (hr : r < 22) (hs : s < 22) => g2_real (h i) hr hs
  rw [e _ _ (by omega) (by omega), e _ _ (by omega) (by omega), e _ _ (by omega) (by omega), e _ _ (by omega) (by omega), e _ _ (by omega) (by omega)]
  unfold dAr
  ring

theorem dC_den {vC : ℕ → ℕ → ℕ → ℤ} (h : ∀ i, GS 22 (GC C i) C.nc (vC i)) (i : ℕ) {j : ℕ} (hj : j < 11) :
    Den PN (dC C i j) (2 ^ 80) 2 (fun x => dCr C.nc (vC i) j (x 0) + 2 ^ 77 * (1 + 2 * x 0 + x 0 ^ 2)) := by
  have g := fun r s => (Den.const (P := PN) (g2 (GC C i) r s)).mono (g2_lt _ _ _).le le_rfl
  have a1 := (g (2 * j) (2 * j)).mono le_rfl (show 0 ≤ 2 by norm_num)
  have a2 := (sh1 (g (2 * j) (2 * j + 1)) 1).mono le_rfl (show 0 + 1 ≤ 2 by norm_num)
  have a3 := ((g (2 * j + 1) (2 * j + 1)).shN 2).mono le_rfl (show 0 + 2 ≤ 2 by norm_num)
  refine (((a1.add a2).add a3).mono (by norm_num) le_rfl).congr fun x => ?_
  have e := fun r s (hr : r < 22) (hs : s < 22) => g2_real (h i) hr hs
  rw [e _ _ (by omega) (by omega), e _ _ (by omega) (by omega), e _ _ (by omega) (by omega)]
  unfold dCr
  ring

theorem dD_den {vD : ℕ → ℕ → ℕ → ℤ} (h : ∀ i, GS 11 (GD C i) C.nd (vD i)) (i : ℕ) {j : ℕ} (hj : j < 11) :
    Den PN (dD C i j) (2 ^ 78) 0 (fun _ => gr C.nd (vD i) j j + 2 ^ 77) := by
  refine ((Den.const (P := PN) (dD C i j)).mono (dg_lt 78 _ _).le le_rfl).congr fun x => ?_
  have hd := (h i).real hj hj
  unfold gr
  rw [add_comm, ← hd]
  unfold dD at1
  rw [show Nat.add (Nat.mul 108 j) (Nat.mul 1296 j) = 108 * (j + (11 + 1) * j) by show 108 * j + 1296 * j = _; ring]

/-! ## The offsets -/

theorem one_den : Den PN 1 1 0 (fun _ => 1) := (Den.const (P := PN) 1).congr fun _ => by norm_num

theorem offX_den : ∃ n, offX = Nat.sub pN n ∧ n ≤ pN ∧ Den PN n (2 ^ 190) 4
    (fun x => 2 ^ 183 + 9 * 2 ^ 183 * (x 0 + x 0 ^ 2 + x 0 ^ 3 + x 0 ^ 4) + 2 ^ 170 * (2 * x 0 + 3 * x 0 ^ 2 + (2 * x 0 ^ 3 + x 0 ^ 4))) := by
  refine ⟨_, rfl, by decide +kernel, ?_⟩
  have p := fun c a (ha : a ≤ 4) => ((Den.const (P := PN) c).shN a).mono le_rfl (show 0 + a ≤ 4 by omega)
  have a1 := (one_den.shl 183).mono (le_refl _) (Nat.zero_le 4)
  have a2 := (p 1 1 (by norm_num)).add ((p 1 2 (by norm_num)).add ((p 1 3 (by norm_num)).add ((p 1 4 (by norm_num)).add (cN (le_refl 0) 4))))
  have a3 := (((Den.const (P := PN) 9).shl 183).mul a2).mono le_rfl (show 0 + 4 ≤ 4 by norm_num)
  have a4 := (((p 2 1 (by norm_num)).add (p 3 2 (by norm_num))).add ((p 2 3 (by norm_num)).add (p 1 4 (by norm_num)))).shl 170
  refine (((a1.add a3).add a4).mono (by norm_num) le_rfl).congr fun x => ?_
  push_cast; ring

theorem offC_den : ∃ n, offC = Nat.sub pN n ∧ n ≤ pN ∧ Den PN n (2 ^ 81) 2 (fun x => 2 ^ 78 * (1 + 2 * x 0 + x 0 ^ 2)) := by
  refine ⟨_, rfl, by decide +kernel, ?_⟩
  have p := fun c a (ha : a ≤ 2) => ((Den.const (P := PN) c).shN a).mono le_rfl (show 0 + a ≤ 2 by omega)
  have a1 := (((one_den.mono (le_refl _) (Nat.zero_le 2)).add (p 2 1 (by norm_num))).add (p 1 2 (by norm_num))).shl 78
  refine (a1.mono (by norm_num) le_rfl).congr fun x => ?_
  push_cast; ring

/-! ## The terms with and without `p` -/

/-- the part of the pair without `p` -/
noncomputable def XR (C : Cert) (vA vC vD : ℕ → ℕ → ℕ → ℤ) (gq : ℕ → ℕ → ℕ → ℕ) (Gl : ℝ → ℝ) (i j : ℕ) (y : ℝ) : ℝ :=
  ((cst C i j : ℕ) : ℝ) - 2 ^ 183 + ∑ k ∈ range 11, thF 0 (fun a b c r => sh4r (E0 C gq a b c) (sOf r) y - 2 ^ 183 * (y + y ^ 2 + y ^ 3 + y ^ 4)) i j k
    + 2 ^ 92 * (dAr C.na (vA i) i j y + dAr C.na (vA j) j i y) + Gl y
    + 2 ^ 46 * ((2 ^ 46 - tt C i j y ^ 2) * (dCr C.nc (vC i) j y + dCr C.nc (vC j) i y))
    + (2 ^ 46 - tt C i j y ^ 2) ^ 2 * (gr C.nd (vD i) j j + gr C.nd (vD j) i i)

theorem third_sub (f : ℕ → ℕ → ℕ → ℕ → ℝ) {i j : ℕ} (h : i < j) (hj : j < 11) (c : ℝ) :
    ∑ k ∈ range 11, thF 0 (fun a b e r => f a b e r - c) i j k = ∑ k ∈ range 11, thF 0 f i j k - 9 * c := by
  have := third_add (fun a b e r => f a b e r - c) (fun _ _ _ _ => c) i j
  rw [third_const h hj] at this
  simp only [sub_add_cancel] at this
  linarith

theorem Xe_den {vA vC vD : ℕ → ℕ → ℕ → ℤ} (hg : Gr C vA vC vD) (gq : ℕ → ℕ → ℕ → ℕ) {gl : ℕ → ℕ → ℕ} {Gl : ℝ → ℝ} {i j : ℕ} (h : i < j) (hj : j < 11)
    (hl : Den PN (gl i j) (2 ^ 184) 4 (fun x => Gl (x 0))) : Den PN (Xe C gq gl i j) (2 ^ 192) 4 (fun x => XR C vA vC vD gq Gl i j (x 0)) := by
  have hi := h.trans hj
  obtain ⟨oX, o1, o2, o3⟩ := offX_den
  obtain ⟨oC, u1, u2, u3⟩ := offC_den
  have q := qe_den (C := C) (i := i) (j := j)
  have a1 := (cN (dg_lt 184 C.pd (Nat.add (Nat.mul 576 (pr i j)) 392)).le 4).add (third_den (fun a b c r => sh4_den (E0 C gq a b c) (sOf r)) i j)
  have a2 := (((dA_den hg.ha hi hj).add (dA_den hg.ha hj hi)).shl 92).subN o3 o2
  have a3 := ((q.mul (((dC_den hg.hc i hj).add (dC_den hg.hc j hi)).add ((cN (le_refl 0) 2).subN u3 u2 |>.congr (f' := fun x => - (2 ^ 78 * (1 + 2 * x 0 + x 0 ^ 2))) fun x => by push_cast; ring))).shl 46)
  have a4 := (((q.mul q).landN).mul (((dD_den hg.hd i hj).add (dD_den hg.hd j hi)).subN (cN (le_refl 0x40000000000000000000) 0) ((show 0x40000000000000000000 = 2 ^ 78 by norm_num).le.trans (pow_le_pN (by norm_num)))))
  have b := (a1.add a2).add (hl.add (a3.add a4))
  have b' := (b.landN).mono (B' := 2 ^ 192) (by norm_num) le_rfl
  have e : Nat.land (Nat.add (Nat.add (Nat.add (dg 184 C.pd (Nat.add (Nat.mul 576 (pr i j)) 392)) (third (fun a b c r => sh4 (E0 C gq a b c) (sOf r)) i j))
      (Nat.add (Nat.shiftLeft (Nat.add (dA C i j) (dA C j i)) 92) (Nat.sub pN oX)))
      (Nat.add (gl i j) (Nat.add (Nat.shiftLeft (Nat.mul (qe C i j) (Nat.add (Nat.add (dC C i j) (dC C j i)) (Nat.add 0 (Nat.sub pN oC)))) 46)
        (Nat.mul (Nat.land (Nat.mul (qe C i j) (qe C i j)) mN) (Nat.add (Nat.add (dD C i j) (dD C j i)) (Nat.sub pN 0x40000000000000000000)))))) mN = Xe C gq gl i j := by
    rw [← o1, ← u1, show Nat.add 0 offC = offC from Nat.zero_add _]; rfl
  rw [e] at b'
  refine b'.congr fun x => ?_
  unfold XR
  rw [third_sub _ h hj]
  unfold cst
  push_cast
  ring

/-- the coefficients of `p`, `p^2` -/
noncomputable def QR (E : ℕ → ℕ → ℕ → ℕ → ℕ) (k0 i j : ℕ) : ℝ := ∑ k ∈ range 11, thF 0 (fun a b c r => dz (E a b c r) + 5 * 2 ^ k0) i j k

theorem Q_real (E : ℕ → ℕ → ℕ → ℕ → ℕ) {k0 : ℕ} (hk : k0 ≤ 182) {i j : ℕ} (h : i < j) (hj : j < 11) :
    Den PN (Nat.add (third (fun a b c r => dg 184 (E a b c r) 0) i j) (Nat.mul 45 (Nat.shiftLeft 1 k0))) (2 ^ 189) 0 (fun _ => QR E k0 i j + 9 * 2 ^ 183) := by
  have a := (third_den (fun a b c r => (Den.const (P := PN) (dg 184 (E a b c r) 0)).mono (dg_lt 184 _ _).le le_rfl) i j).add ((Den.const (P := PN) 45).mul (one_den.shl k0))
  refine (a.mono ?_ le_rfl).congr fun x => ?_
  · have : 2 ^ k0 ≤ 2 ^ 182 := Nat.pow_le_pow_right (by norm_num) hk
    calc _ ≤ 11 * 2 ^ 184 + 45 * (2 ^ 182 * 1) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)) _
      _ ≤ _ := by norm_num
  · unfold QR dz
    have e1 : ∀ d : ℕ → ℕ → ℕ → ℕ → ℝ, ∑ k ∈ range 11, thF 0 (fun a b c r => d a b c r - 2 ^ 183 + 5 * 2 ^ k0) i j k = ∑ k ∈ range 11, thF 0 d i j k - 9 * (2 ^ 183 - 5 * 2 ^ k0) := fun d => by
      rw [← third_sub _ h hj]
      refine sum_congr rfl fun k _ => ?_
      congr 1
      funext a b c r; ring
    rw [e1]
    push_cast; ring

theorem mue_den (i k : ℕ) : Den PN (mue C i k) (2 ^ 57) 1 (fun x => mur C i k (x 0) + 2 ^ 55 * (1 + x 0)) := by
  have a := (cN (dg_lt 56 C.be (Nat.mul 112 (Nat.add (Nat.mul 11 i) k))).le 1).add
    (((Den.const (P := PN) (dg 56 C.be (Nat.add (Nat.mul 112 (Nat.add (Nat.mul 11 i) k)) 56))).shN 1).mono (dg_lt 56 _ _).le le_rfl)
  exact (a.mono (by norm_num) le_rfl).congr fun x => by unfold mur; ring

theorem Ne_den (hC : Par C) {vA vC vD : ℕ → ℕ → ℕ → ℤ} (hg : Gr C vA vC vD) (gq : ℕ → ℕ → ℕ → ℕ) {gl : ℕ → ℕ → ℕ} {Gl : ℝ → ℝ} {i j : ℕ} (h : i < j) (hj : j < 11)
    (hb : boxOk C i j) (hl : Den PN (gl i j) (2 ^ 184) 4 (fun x => Gl (x 0))) :
    Den PN (Ne C gq gl i j) (2 ^ 241) 6 (fun x => gg C i j (x 0) ^ 2 * XR C vA vC vD gq Gl i j (x 0) + 2 ^ 23 * (gg C i j (x 0) * QR (E1 C) C.k1 i j) + 2 ^ 46 * QR (E2 C) C.k2 i j
      + 2 ^ 102 * ((2 ^ 46 - tt C i j (x 0) ^ 2) * (mur C i j (x 0) + mur C j i (x 0)))) := by
  have g := ge_den hb
  have q := qe_den (C := C) (i := i) (j := j)
  have X := Xe_den hg gq h hj hl
  have o9 : Den PN (Nat.shiftLeft 9 183) (2 ^ 187) 0 (fun _ => 9 * 2 ^ 183) := (((Den.const (P := PN) 9).shl 183).mono (by norm_num) le_rfl).congr fun x => by push_cast; ring
  have h9 : Nat.shiftLeft 9 183 ≤ pN := by decide +kernel
  have q1 := (Q_real (E1 C) hC.k1 h hj).subN o9 h9
  have q2 := (Q_real (E2 C) hC.k2 h hj).subN o9 h9
  have m := ((mue_den (C := C) i j).add (mue_den (C := C) j i)).subN (((one_den.shN 1).add (one_den.mono (le_refl _) (Nat.zero_le 1))).shl 56) (by decide +kernel)
  have a1 := ((g.mul g).landN).mul X
  have a2 := ((g.mul q1).shl 23).mono le_rfl (show _ ≤ 6 by norm_num)
  have a3 := (q2.shl 46).mono le_rfl (show 0 ≤ 6 by norm_num)
  have a4 := ((q.mul m).shl 102).mono le_rfl (show _ ≤ 6 by norm_num)
  refine (((a1.add a2).add (a3.add a4)).mono (by norm_num) le_rfl).congr fun x => ?_
  ring

/-! ## The test -/

theorem inj_PN : LayoutInj PN.D PN.k1 PN.k2 := layoutInj_of_ok (by decide +kernel)

/-- a column of a square, whatever the data are -/
theorem colP_den {L : List (ℕ × ℕ × ℕ)} (hL : okL PN L) {D : ℕ} (hD : ∀ e ∈ L, dgr e ≤ D) (hl : L.length ≤ 4) (hM : 2 ^ (56 - 1) * ones (L.map (sl PN)) ≤ pN) (z : ℕ) :
    ∃ f, Den PN (colP (L.map (sl PN)) z) (2 ^ 57) D f := by
  rw [pN_eq] at hM
  obtain ⟨f, hf⟩ := col_den (P := PN) (w := 56) (by decide) (by norm_num) (by decide) hL (Nat.mul z (onesm 56 (L.map (sl PN)) 0)) hD hM
  rw [← pN_eq, show Nat.mul (Nat.shiftLeft 1 (Nat.pred 56)) (ones (L.map (sl PN))) = Nat.shiftLeft (ones (L.map (sl PN))) 55 by
    show (1 <<< 55) * _ = _ <<< 55
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, Nat.mul_comm]] at hf
  exact ⟨f, hf.mono ((Nat.mul_le_mul_right _ hl).trans (by norm_num)) le_rfl⟩

theorem off_eq (a b o : ℕ) : Nat.add a (Nat.add b (Nat.shiftLeft o 152)) = Nat.add a b + (2 ^ (1 - 1) * ones ([].map (sl PN)) + 2 ^ 152 * o) := by
  show a + (b + o <<< 152) = (a + b) + (2 ^ (1 - 1) * 0 + 2 ^ 152 * o)
  rw [Nat.shiftLeft_eq, Nat.mul_zero, Nat.zero_add, Nat.mul_comm (2 ^ 152), Nat.add_assoc]

def J7e : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (5, 0, 0), (6, 0, 0)]

theorem pair_test (hC : Par C) {vA vC vD : ℕ → ℕ → ℕ → ℤ} (hg : Gr C vA vC vD) (gq : ℕ → ℕ → ℕ → ℕ) {gl : ℕ → ℕ → ℕ} {Gl : ℝ → ℝ} {i j : ℕ} (h : i < j) (hj : j < 11)
    (hb : boxOk C i j) (hl : Den PN (gl i j) (2 ^ 184) 4 (fun x => Gl (x 0))) (ht : pairOk C gq gl i j = true) {y : ℝ} (hy : |y| ≤ 1) :
    gg C i j y ^ 2 * XR C vA vC vD gq Gl i j y + 2 ^ 23 * (gg C i j y * QR (E1 C) C.k1 i j) + 2 ^ 46 * QR (E2 C) C.k2 i j
      + 2 ^ 102 * ((2 ^ 46 - tt C i j y ^ 2) * (mur C i j y + mur C j i y)) ≤ 2 ^ 164 * gg C i j y := by
  have hN := Ne_den hC hg gq h hj hb hl
  obtain ⟨fa, ha⟩ := colP_den (L := [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0)]) (by decide) (D := 3) (by decide) (by decide) (by decide +kernel) (dg 224 C.pd (Nat.mul 576 (pr i j)))
  rw [show [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0)].map (sl PN) = [0, 256, 512, 768] by decide] at ha
  obtain ⟨fb, hb'⟩ := colP_den (L := [(0, 0, 0), (1, 0, 0), (2, 0, 0)]) (by decide) (D := 2) (by decide) (by decide) (by decide +kernel) (dg 168 C.pd (Nat.add (Nat.mul 576 (pr i j)) 224))
  rw [show [(0, 0, 0), (1, 0, 0), (2, 0, 0)].map (sl PN) = [0, 256, 512] by decide] at hb'
  have a1 := (((ge_den hb).shl 164).mono le_rfl (show 1 ≤ 6 by norm_num)).add ((((cN (le_refl 0) 0).subN (one_den.shl 155) (by decide +kernel)).mono le_rfl (show 0 ≤ 6 by norm_num)))
  have w := (one_den.mono (le_refl _) (Nat.zero_le 2)).subN' (one_den.shN 2) (by decide +kernel)
  have a2 := ((hN.add ((ha.mul ha).shl 83)).add ((w.mul (hb'.mul hb')).shl 83)).landN
  have a3 := a1.add ((cN (le_refl 0) 6).subN a2 (land_le_pN _))
  have e1 : ∀ n, Nat.add 0 n = n := Nat.zero_add
  have e2 : Nat.sub (Nat.add 1 pN) (Nat.shiftLeft 1 (256 * 2)) = Nat.sub (Nat.succ pN) (Nat.shiftLeft 1 512) := by rw [show Nat.succ pN = Nat.add 1 pN from Nat.succ_eq_one_add _]
  rw [e1, e1, e2] at a3
  have key := small_den inj_PN (by decide) (by decide) (by decide) (by decide) (p := []) (m := J7e) (by decide) (by decide) (w := 1) (k := 152) (by norm_num) (by decide) (by decide) a3
    (e := Re C gq gl i j) (by
      rw [← mN_eq]
      unfold Re
      rw [show J7e.map (sl PN) = J7 by decide +kernel]
      exact congrArg (fun q => Nat.land q mN) (off_eq _ _ _))
    (by
      show (_ &&& (bits 1 * 0)) + (_ &&& (bits 153 * ones (J7e.map (sl PN)))) = _
      rw [show J7e.map (sl PN) = J7 by decide +kernel, Nat.mul_zero, Nat.and_zero, Nat.zero_add]
      exact Nat.eq_of_beq_eq_true ht)
    (by norm_num [J7e, PN]) (fun _ => y) (fun _ => hy)
  have k2 := (abs_le.mp key).1
  simp only [List.map_nil, List.sum_nil, sub_zero] at k2
  rw [show (J7e.length : ℝ) = 7 by norm_num [J7e]] at k2
  have s1 := mul_self_nonneg (fa fun _ => y)
  have s2 := mul_nonneg (one_sub_sq hy) (mul_self_nonneg (fb fun _ => y))
  push_cast at k2
  nlinarith [k2, s1, s2]

end HE.N11.Box
