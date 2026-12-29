import N11.Cover
import N11.FormRow
import N11.FormSum

/-!
# The theorem of the box checker with the forms M1, M2, M3

`form_bound`: if `check1 G C tgt = true`, then `tgt + pn ∑ (D (1 + t) - c)^2 ≤ 2^142 energy` for every minimizer in the box of `C`.
`Cov.cert1`: such a certificate covers its box, if its bound is above the energy of the minimizers.
-/

namespace HE.N11.Box

open CAP CAP.Wsos Finset HE CAP.ThreePoint

variable (G : GForm) (C : Cert)

/-! ## The form is nonnegative -/

/-- `D t` for all pairs of points -/
noncomputable def TT (x : Fin 11 → Fin 4 → ℝ) (p q : Fin 11) : ℝ := 2 ^ 23 * dt (x p) (x q)
theorem TT_comm (x : Fin 11 → Fin 4 → ℝ) (p q : Fin 11) : TT x p q = TT x q p := by unfold TT; rw [dt_comm]

theorem form_pos (x : Fin 11 → Fin 4 → ℝ) : 0 ≤ QS fun p q r s : Fin 11 => (Sg G p q r s : ℝ) * (TT x p q * TT x r s) := by
  have e : ∀ p q r s : Fin 11, (Sg G p q r s : ℝ) * (TT x p q * TT x r s) = ∑ c ∈ range G.nq, (8 * ((wv G p r c : ℝ) * wv G q s c + (wv G q r c : ℝ) * wv G p s c
      + ((wv G r p c : ℝ) * wv G s q c + (wv G s p c : ℝ) * wv G r q c)) - 2 * (((wv G p q c : ℝ) + wv G q p c) * ((wv G r s c : ℝ) + wv G s r c))
      + 8 * ((mv G p q c : ℝ) * mv G r s c)) * (TT x p q * TT x r s) := fun p q r s => by
    unfold Sg; push_cast; rw [sum_mul]
  rw [QS_congr e, QS_sum]
  refine sum_nonneg fun c _ => ?_
  set w : Fin 11 → Fin 11 → ℝ := fun p q => wv G p q c with hw
  set m : Fin 11 → Fin 11 → ℝ := fun p q => mv G p q c with hm
  set t : Fin 11 → Fin 11 → ℝ := fun p q => dt (x p) (x q) with ht
  have tc : ∀ p q, t p q = t q p := fun p q => dt_comm _ _
  set F : Fin 11 → Fin 11 → Fin 11 → Fin 11 → ℝ := fun p q r s => w p r * w q s * (t p q * t r s) with hF
  have k1 := frob_ge w x
  have k2 : QS (fun p q r s => (8 * ((wv G p r c : ℝ) * wv G q s c + (wv G q r c : ℝ) * wv G p s c
      + ((wv G r p c : ℝ) * wv G s q c + (wv G s p c : ℝ) * wv G r q c)) - 2 * (((wv G p q c : ℝ) + wv G q p c) * ((wv G r s c : ℝ) + wv G s r c))
      + 8 * ((mv G p q c : ℝ) * mv G r s c)) * (TT x p q * TT x r s))
      = 2 ^ 46 * (8 * ((QS F + QS fun p q r s => F q p r s) + (QS (fun p q r s => F r s p q) + QS fun p q r s => (fun p q r s => F q p r s) r s p q))
        + (-2) * ((∑ p, ∑ q, (w p q + w q p) * t p q) * ∑ p, ∑ q, (w p q + w q p) * t p q) + 8 * ((∑ p, ∑ q, m p q * t p q) * ∑ p, ∑ q, m p q * t p q)) := by
    rw [← QS_mul, ← QS_mul, ← QS_add, ← QS_add, ← QS_add, ← QS_smul, ← QS_smul, ← QS_smul, ← QS_add, ← QS_add, ← QS_smul]
    refine QS_congr fun p q r s => ?_
    simp only [hF, hw, hm]
    have a : ∀ p q : Fin 11, TT x p q = 2 ^ 23 * t p q := fun p q => rfl
    rw [a, a, tc q p, tc s r]
    ring
  rw [k2, QS_comm (fun p q r s => F q p r s), QS_comm F, QS_swap F]
  have k3 : ∑ p, ∑ q, (w p q + w q p) * t p q = 2 * ∑ p, ∑ q, w p q * t p q := by
    have b : ∑ p, ∑ q, w q p * t p q = ∑ p, ∑ q, w p q * t p q := by
      rw [sum_comm]; exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [tc q p]
    simp only [add_mul, sum_add_distrib]
    rw [b]; ring
  rw [k3]
  have k4 : (∑ p, ∑ q, w p q * t p q) ^ 2 ≤ 4 * QS F := k1
  have k5 := mul_self_nonneg (∑ p, ∑ q, m p q * t p q)
  nlinarith [k4, k5]

/-! ## The tests -/

theorem KG_eq : KG G = 3 * G.nq * 2 ^ 130 := Nat.shiftLeft_eq _ _
theorem one_sh (k : ℕ) : Nat.shiftLeft 1 k = 2 ^ k := Nat.one_shiftLeft k

variable {G}

theorem near_spec (h1 : 1 ≤ G.nq) (h2 : G.nq ≤ 66) {k p q r s : ℕ} (hp : p ≤ q) (hr : r ≤ s) (h : near G k p q r s = true) : |Sg G p q r s| ≤ 2 ^ k := by
  unfold near at h
  rw [Bool.and_eq_true, one_sh] at h
  have a1 : KG G ≤ ZG G p q r s + 2 ^ k := Nat.le_of_ble_eq_true h.1
  have a2 : ZG G p q r s ≤ KG G + 2 ^ k := Nat.le_of_ble_eq_true h.2
  have e := ZG_eq G h1 h2 hp hr
  have a1' : ((KG G : ℕ) : ℤ) ≤ ZG G p q r s + 2 ^ k := by exact_mod_cast a1
  have a2' : ((ZG G p q r s : ℕ) : ℤ) ≤ KG G + 2 ^ k := by exact_mod_cast a2
  have e2 : ((KG G : ℕ) : ℤ) = 3 * G.nq * 2 ^ 130 := by rw [KG_eq]; push_cast; ring
  rw [e, e2] at a1' a2'
  rw [abs_le]; constructor <;> linarith

theorem zt_spec (h1 : 1 ≤ G.nq) (h2 : G.nq ≤ 66) {p q r s : ℕ} (hp : p ≤ q) (hr : r ≤ s) (h : near G 128 p q r s = true) :
    ((zt G p q r s : ℕ) : ℝ) = Sg G p q r s + 2 ^ 128 ∧ zt G p q r s ≤ 2 ^ 129 := by
  have a := near_spec h1 h2 hp hr h
  unfold near at h
  rw [Bool.and_eq_true, one_sh] at h
  have a1 : KG G ≤ ZG G p q r s + 2 ^ 128 := Nat.le_of_ble_eq_true h.1
  have e := ZG_eq G h1 h2 hp hr
  have e2 : ((KG G : ℕ) : ℤ) = 3 * G.nq * 2 ^ 130 := by rw [KG_eq]; push_cast; ring
  have e3 : ((zt G p q r s : ℕ) : ℤ) = Sg G p q r s + 2 ^ 128 := by
    unfold zt
    rw [one_sh]
    simp only [Nat.sub_eq, Nat.add_eq]
    rw [Nat.cast_sub a1, Nat.cast_add, e, e2]; push_cast; ring
  refine ⟨by exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) e3, ?_⟩
  have : ((zt G p q r s : ℕ) : ℤ) ≤ 2 ^ 129 := by rw [e3]; linarith [(abs_le.mp a).2]
  exact_mod_cast this

/-- what the tests of the coefficients prove -/
structure Tst (G : GForm) : Prop where
  n1 : 1 ≤ G.nq
  n2 : G.nq ≤ 66
  kg : G.kg ≤ 128
  pn : G.pn ≤ 2 ^ 120
  d : ∀ r s, r < 11 → s < 11 → near G 128 r r s s = true
  e : ∀ i j, i < j → j < 11 → near G 128 i j i j = true ∧ ∀ r, r < 11 → near G 128 i j r r = true
  t : ∀ i j k, i < j → j < k → k < 11 → near G 128 i j i k = true ∧ near G 128 i j j k = true ∧ near G 128 i k j k = true
  f : ∀ p q r s, p < q → r < s → p < r → q ≠ r → q ≠ s → q < 11 → s < 11 → near G G.kg p q r s = true

theorem tst_of (h : gOk G = true) : Tst G := by
  unfold gOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, ⟨h5, h6⟩, h7, h8⟩ := h
  refine ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3, by rw [← one_sh]; exact Nat.le_of_ble_eq_true h4,
    fun r s hr hs => allN_iff _ _ (allN_iff _ _ h5 s hs) r hr, fun i j hij hj => ?_, fun i j k hij hjk hk => ?_, fun p q r s a b c d e hq hs => ?_⟩
  · have := allN_iff _ _ (allN_iff _ _ h6 j hj) i hij
    rw [Bool.and_eq_true] at this
    exact ⟨this.1, fun r hr => allN_iff _ _ this.2 r hr⟩
  · have := allN_iff _ _ (allN_iff _ _ (allN_iff _ _ h7 k hk) j hjk) i hij
    rw [Bool.and_eq_true, Bool.and_eq_true] at this
    exact this
  · have h9 := allN_iff _ _ (allN_iff _ _ (allN_iff _ _ h8 s hs) r b) q hq
    have n1 : Nat.beq q r = false := by rw [Bool.eq_false_iff]; exact fun h => d (Nat.eq_of_beq_eq_true h)
    have n2 : Nat.beq q s = false := by rw [Bool.eq_false_iff]; exact fun h => e (Nat.eq_of_beq_eq_true h)
    rw [n1, n2] at h9
    have h10 := allN_iff _ _ (show allN (fun p => cond (Nat.blt p r) (near G G.kg p q r s) true) q = true from h9) p a
    have n3 : Nat.blt p r = true := Nat.ble_eq_true_of_le c
    rw [n3, cond_true] at h10
    exact h10

/-- the coefficients of pairs without a common point are small -/
theorem dis_small (hT : Tst G) {p q r s : Fin 11} (h : Dis4 p q r s) : |Sg G p q r s| ≤ 2 ^ G.kg := by
  have key : ∀ p q r s : Fin 11, Dis4 p q r s → p < q → r < s → p < r → |Sg G p q r s| ≤ 2 ^ G.kg := fun p q r s h a b c =>
    near_spec hT.n1 hT.n2 (show (p : ℕ) ≤ q from a.le) (show (r : ℕ) ≤ s from b.le) (hT.f p q r s a b c (fun e => h.2.2.2.2.1 (Fin.ext e)) (fun e => h.2.2.2.2.2 (Fin.ext e)) q.2 s.2)
  have key2 : ∀ p q r s : Fin 11, Dis4 p q r s → p < q → r < s → |Sg G p q r s| ≤ 2 ^ G.kg := fun p q r s h a b => by
    rcases lt_or_gt_of_ne h.2.2.1 with c | c
    · exact key p q r s h a b c
    · rw [Sg_comm]; exact key r s p q ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.2.symm⟩ b a c
  have key3 : ∀ p q r s : Fin 11, Dis4 p q r s → p < q → |Sg G p q r s| ≤ 2 ^ G.kg := fun p q r s h a => by
    rcases lt_or_gt_of_ne h.2.1 with b | b
    · exact key2 p q r s h a b
    · rw [Sg_swap']; exact key2 p q s r ⟨h.1, h.2.1.symm, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩ a b
  rcases lt_or_gt_of_ne h.1 with a | a
  · exact key3 p q r s h a
  · rw [Sg_swap]; exact key3 q p r s ⟨h.1.symm, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2, h.2.2.1, h.2.2.2.1⟩ a

/-! ## The parts of the form -/

/-- the part of a triple -/
noncomputable def Gf (G : GForm) (C : Cert) (i j k : ℕ) (x : Fin 3 → ℝ) : ℝ :=
  4 * (Sg G i j i k * (tt C i j (x 0) * tt C i k (x 1)) + Sg G i j j k * (tt C i j (x 0) * tt C j k (x 2)) + Sg G i k j k * (tt C i k (x 1) * tt C j k (x 2)))
/-- the part of a pair, with the penalty -/
noncomputable def Glf (G : GForm) (C : Cert) (i j : ℕ) (y : ℝ) : ℝ :=
  2 * (Sg G i j i j * tt C i j y ^ 2 + 2 ^ 23 * ((∑ r ∈ range 11, (Sg G i j r r : ℝ)) * tt C i j y)) + G.pn * (hh C i j : ℝ) ^ 2 * y ^ 2

theorem zc_den (hT : Tst G) {p q r s : ℕ} (hp : p ≤ q) (hr : r ≤ s) (h : near G 128 p q r s = true) :
    Den PT (Nat.add (zt G p q r s) (Nat.sub pM (Nat.shiftLeft 1 128))) (2 ^ 130) 0 (fun _ => (Sg G p q r s : ℝ)) := by
  obtain ⟨e, b⟩ := zt_spec hT.n1 hT.n2 hp hr h
  have h1 := (Den.const (P := PT) (zt G p q r s)).mono b le_rfl
  have h2 := (Den.const (P := PT) (Nat.shiftLeft 1 128)).negM (by rw [one_sh]; exact pow_le_pM (by norm_num))
  refine ((h1.add h2).mono (by rw [one_sh]; norm_num) le_rfl).congr fun x => ?_
  rw [e, one_sh]; push_cast; ring

theorem gqG_den (hT : Tst G) {i j k : ℕ} (h1 : i < j) (h2 : j < k) (h3 : k < 11) (b1 : boxOk C i j) (b2 : boxOk C i k) (b3 : boxOk C j k) :
    Den PT (gqG G C i j k) (2 ^ 184) 4 (Gf G C i j k) := by
  obtain ⟨t1, t2, t3⟩ := hT.t i j k h1 h2 h3
  have h13 := h1.trans h2
  have d0 := T_den b1 0
  have d1 := T_den b2 1
  have d2 := T_den b3 2
  have c1 := (zc_den hT h1.le h13.le t1).mul (d0.mm d1)
  have c2 := (zc_den hT h1.le h2.le t2).mul (d0.mm d2)
  have c3 := (zc_den hT h13.le h2.le t3).mul (d1.mm d2)
  refine ((((c1.add c2).add c3).shl 2).mono (by norm_num) (by norm_num)).congr fun x => ?_
  unfold Gf
  ring

theorem glG_den (hT : Tst G) {i j : ℕ} (h1 : i < j) (h2 : j < 11) : Den PN (glG G C i j) (2 ^ 184) 4 (fun x => Glf G C i j (x 0)) := by
  obtain ⟨t1, t2⟩ := hT.e i j h1 h2
  obtain ⟨e1, b1⟩ := zt_spec hT.n1 hT.n2 h1.le h1.le t1
  have tT := te_den (C := C) (i := i) (j := j)
  have c1 := ((cN b1 0).subN (cN (c := Nat.shiftLeft 1 128) (B := 2 ^ 128) (by rw [one_sh]) 0) (by rw [one_sh]; exact pow_le_pN (by norm_num))).mul (tT.mul tT).landN
  have s1 : sumN (fun r => zt G i j r r) 11 ≤ 11 * 2 ^ 129 := by
    rw [sumN_eq]
    calc _ ≤ ∑ _r ∈ range 11, 2 ^ 129 := sum_le_sum fun r hr => (zt_spec hT.n1 hT.n2 h1.le le_rfl (t2 r (mem_range.mp hr))).2
      _ = _ := by simp
  have e2 : ((sumN (fun r => zt G i j r r) 11 : ℕ) : ℝ) = ∑ r ∈ range 11, (Sg G i j r r : ℝ) + 11 * 2 ^ 128 := by
    rw [sumN_eq]; push_cast
    rw [sum_congr rfl fun r hr => (zt_spec hT.n1 hT.n2 h1.le le_rfl (t2 r (mem_range.mp hr))).1, sum_add_distrib]
    simp
  have e11 : Nat.shiftLeft 11 128 = 11 * 2 ^ 128 := Nat.shiftLeft_eq _ _
  have c2 := (((cN s1 0).subN (cN (c := Nat.shiftLeft 11 128) (B := 11 * 2 ^ 128) (by rw [e11]) 0) (by
    rw [e11]; exact (show 11 * 2 ^ 128 ≤ 2 ^ 132 by norm_num).trans (pow_le_pN (by norm_num)))).mul tT).shl 23
  have hh2 : sq (hh C i j) ≤ 2 ^ 48 := (Nat.mul_le_mul (hh_lt C i j).le (hh_lt C i j).le).trans (by norm_num)
  have c3 := (cN (c := Nat.mul G.pn (sq (hh C i j))) (B := 2 ^ 168) ((Nat.mul_le_mul hT.pn hh2).trans (by norm_num)) 0).shN 2
  refine ((((c1.add (c2.mono (le_refl _) (by norm_num))).shl 1).add (c3.mono (le_refl _) (by norm_num))).mono (by norm_num) (by norm_num)).congr fun x => ?_
  unfold Glf
  rw [e1, e2, one_sh, e11]
  have : ((Nat.mul G.pn (sq (hh C i j)) : ℕ) : ℝ) = G.pn * (hh C i j : ℝ) ^ 2 := by
    show ((G.pn * (hh C i j * hh C i j) : ℕ) : ℝ) = _
    push_cast; ring
  rw [this]
  push_cast
  ring

theorem g0_real (hT : Tst G) : ((g0G G : ℕ) : ℝ) - 2 ^ 183 = 2 ^ 45 * ∑ r ∈ range 11, ∑ s ∈ range 11, (Sg G r r s s : ℝ) + 7321 * 2 ^ (G.kg + 46) := by
  have k : ∀ a b : ℕ, Nat.shiftLeft a b = a * 2 ^ b := fun a b => Nat.shiftLeft_eq a b
  have e1 : ((sumN (fun s => sumN (fun r => zt G r r s s) 11) 11 : ℕ) : ℝ) = ∑ r ∈ range 11, ∑ s ∈ range 11, (Sg G r r s s : ℝ) + 121 * 2 ^ 128 := by
    rw [sumN_eq, sum_congr rfl fun s _ => sumN_eq _ _]
    push_cast
    rw [sum_comm, sum_congr rfl fun r hr => sum_congr rfl fun s hs => (zt_spec hT.n1 hT.n2 le_rfl le_rfl (hT.d r s (mem_range.mp hr) (mem_range.mp hs))).1]
    simp only [sum_add_distrib]
    simp
    norm_num
  unfold g0G
  rw [k, k, k, k]
  set A := sumN (fun s => sumN (fun r => zt G r r s s) 11) 11
  simp only [Nat.sub_eq, Nat.add_eq]
  rw [Nat.cast_sub (by
    have : 121 * 2 ^ 173 ≤ 1 * 2 ^ 183 := by norm_num
    omega)]
  push_cast
  rw [e1]
  ring

/-! ## The theorem -/

theorem fin_lt_sum (f : ℕ → ℕ → ℝ) (g : Fin 11 → Fin 11 → ℝ) (h : ∀ i j : Fin 11, i < j → f i j = g i j) :
    ∑ i : Fin 11, ∑ j : Fin 11 with i < j, f i j = ∑ i, ∑ j with i < j, g i j :=
  sum_congr rfl fun i _ => sum_congr rfl fun j hj => h i j (mem_filter.mp hj).2

theorem form_main {tgt : ℕ} (hck : check1 G C tgt = true) {x : Fin 11 → Fin 4 → ℝ} {Y : Fin 11 → Fin 11 → ℝ} (hx : IsMinimizer x) (hY : InBox C x Y) :
    (tgt : ℝ) + G.pn * ∑ i, ∑ j with i < j, ((hh C (i : Fin 11) (j : Fin 11) : ℕ) * Y i j) ^ 2 ≤ 2 ^ 142 * energy x := by
  unfold check1 at hck
  rw [Bool.and_eq_true] at hck
  have hT := tst_of hck.1
  have hb := (par_of C ((Bool.and_eq_true _ _).mp (show (parOk C && _) = true from hck.2)).1).2
  have main := box_main C _ x Y hck.2 (Gf G C) (Glf G C) (fun i j k h1 h2 h3 => gqG_den C hT h1 h2 h3 (hb i j h1 (h2.trans h3)) (hb i k (h1.trans h2) h3) (hb j k h2 h3))
    (fun i j h1 h2 => glG_den C hT h1 h2) hx hY
  refine le_trans ?_ main
  set H : Fin 11 → Fin 11 → Fin 11 → Fin 11 → ℝ := fun p q r s => (Sg G p q r s : ℝ) * (TT x p q * TT x r s) with hH
  have q0 : 0 ≤ QS H := form_pos G x
  have q1 := quad_split H (fun p q r s => by simp only [hH]; rw [Sg_swap, TT_comm x p q]) (fun p q r s => by simp only [hH]; rw [Sg_comm]; ring)
  have q2 : ∑ p, ∑ q with p < q, ∑ r, ∑ s, (if Dis4 p q r s then H p q r s else 0) ≤ 7321 * (2 ^ G.kg * 2 ^ 46) := by
    refine quad_le H (fun p q r s h => ?_) (by positivity)
    have a1 := dis_small hT h
    have a2 : |(Sg G p q r s : ℝ)| ≤ 2 ^ G.kg := by exact_mod_cast a1
    have a3 : ∀ p q : Fin 11, |TT x p q| ≤ 2 ^ 23 := fun p q => by
      unfold TT
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 23)]
      have c := sum_mul_sq_le_sq_mul_sq univ (x p) (x q)
      have d : ∀ a, ∑ b, x a b ^ 2 = 1 := fun a => by rw [← dt_self hx.1 a]; unfold dt; exact sum_congr rfl fun b _ => by ring
      rw [d, d] at c
      have : |dt (x p) (x q)| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by unfold dt; nlinarith [c])
      linarith
    calc H p q r s ≤ |H p q r s| := le_abs_self _
      _ = |(Sg G p q r s : ℝ)| * (|TT x p q| * |TT x r s|) := by simp only [hH]; rw [abs_mul, abs_mul]
      _ ≤ 2 ^ G.kg * (2 ^ 23 * 2 ^ 23) := mul_le_mul a2 (mul_le_mul (a3 _ _) (a3 _ _) (abs_nonneg _) (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have t1 : ∀ i j : Fin 11, i < j → TT x i j = tt C i j (Y i j) := fun i j h => (hY.eq i j h).symm
  have tD : ∀ r : Fin 11, TT x r r = 2 ^ 23 := fun r => by unfold TT; rw [dt_self hx.1]; ring
  have q3 : ∑ i, ∑ j, ∑ k, inc (fun i j k : Fin 11 => Gf G C i j k ![Y i j, Y i k, Y j k]) i j k = 4 * ∑ i, ∑ j, ∑ k, inc (adjK H) i j k := by
    simp only [mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    unfold inc
    split_ifs with h
    · unfold Gf adjK
      simp only [hH, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [t1 i j h.1, t1 i k (h.1.trans h.2), t1 j k h.2]
    · simp
  have q4 : ∑ i, ∑ j with i < j, Glf G C (i : Fin 11) (j : Fin 11) (Y i j) = 2 * (∑ p, ∑ q with p < q, (∑ r, H p q r r + H p q p q))
      + G.pn * ∑ i, ∑ j with i < j, ((hh C (i : Fin 11) (j : Fin 11) : ℕ) * Y i j) ^ 2 := by
    simp only [mul_sum]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have hij := (mem_filter.mp hj).2
    have c1 : ∑ r, H i j r r = 2 ^ 23 * ((∑ r ∈ range 11, (Sg G i j r r : ℝ)) * tt C i j (Y i j)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun r => (Sg G i j r r : ℝ)) 11, sum_mul, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      simp only [hH]
      rw [tD, t1 i j hij]; ring
    rw [c1]
    unfold Glf
    simp only [hH]
    rw [t1 i j hij]
    ring
  have q5 : ∑ p, ∑ r, H p p r r = 2 ^ 46 * ∑ r ∈ range 11, ∑ s ∈ range 11, (Sg G r r s s : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun r => ∑ s ∈ range 11, (Sg G r r s s : ℝ)) 11, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun s => (Sg G p p s s : ℝ)) 11, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    simp only [hH]
    rw [tD, tD]; ring
  rw [q3, q4, g0_real hT]
  rw [q1, q5] at q0
  have q6 : (2 : ℝ) ^ (G.kg + 46) = 2 ^ G.kg * 2 ^ 46 := pow_add _ _ _
  rw [q6]
  linarith

/-- **A certificate with the forms M1, M2, M3** bounds the energy of the minimizers in its box; `pn` is the factor of the penalty. -/
theorem form_bound {tgt : ℕ} (hck : check1 G C tgt = true) {x : Fin 11 → Fin 4 → ℝ} (hx : IsMinimizer x) (hb : inBox C x) :
    (tgt : ℝ) + G.pn * ∑ i : Fin 11, ∑ j : Fin 11 with i < j, (2 ^ 23 * (1 + dt (x i) (x j)) - ((cc C i j : ℕ) : ℝ)) ^ 2 ≤ 2 ^ 142 * energy x := by
  obtain ⟨Y, hY⟩ := exists_InBox hb
  have h := form_main C hck hx hY
  have e : ∑ i : Fin 11, ∑ j : Fin 11 with i < j, (2 ^ 23 * (1 + dt (x i) (x j)) - ((cc C i j : ℕ) : ℝ)) ^ 2 = ∑ i, ∑ j with i < j, ((hh C (i : Fin 11) (j : Fin 11) : ℕ) * Y i j) ^ 2 :=
    sum_congr rfl fun i _ => sum_congr rfl fun j hj => by
      have := hY.eq i j (mem_filter.mp hj).2
      unfold tt at this
      congr 1
      linarith
  rw [e]
  exact h

end HE.N11.Box
