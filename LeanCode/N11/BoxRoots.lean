import N11.BoxGram

/-!
# The rooted forms of a triple

`T_den`, `Gg_den`, `Q_den`: the numbers of `D t`, `D (1 - t)`, `D^2 (1 - t^2)` as functions of the box variables.
`roots_den`: the number `roots C i j k` denotes the sum of the rooted forms at the three points of a triple.
-/

namespace HE.N11.Box

open CAP CAP.Wsos MvPolynomial Finset

theorem pM_eq : pM = 2 ^ Mb PT := Nat.one_shiftLeft _

namespace Den
variable {n n' B B' d d' : ℕ} {f f' : (Fin 3 → ℝ) → ℝ}

theorem mm (h : Den PT n B d f) (h' : Den PT n' B' d' f') : Den PT (Box.mm n n') (B * B') (d + d') (fun x => f x * f' x) := (h.mul h').land

theorem sb (h : Den PT n B d f) (h' : Den PT n' B' d f') : Den PT (Box.sb n n') (B + B') d (fun x => f x - f' x) := by
  have := h.subL h'
  rw [← pM_eq] at this
  exact this

/-- a shift by the place of a monomial -/
theorem shm {P : Params} (h : Den P n B d f) (e : ℕ × ℕ × ℕ) : Den P (Nat.shiftLeft n (sl P e)) B (d + dgr e) (fun x => f x * mr x e) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨F * mp e, ?_, ?_, fun x => by rw [map_mul, h3, rv_mp]⟩
  · have h4 : Rep P (2 ^ sl P e) (mp e) := by unfold Rep; rw [ev_mp]; push_cast; rfl
    have := h1.mul h4
    rwa [← Nat.shiftLeft_eq] at this
  · simpa using h2.mul (bd_mp e)

/-- `2^M - n` for a number -/
theorem negM (h : Den PT n B d f) (hn : n ≤ pM) : Den PT (Nat.sub pM n) B d (fun x => - f x) := by
  rw [pM_eq] at hn ⊢; exact h.neg hn
end Den

/-- the exponents and the place of the variable number `r` -/
def ex (r : Fin 3) : ℕ × ℕ × ℕ := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] r
def sv (r : Fin 3) : ℕ := ![192, 2112, 2880] r

theorem sl_ex (r : Fin 3) : sl PT (ex r) = sv r := by fin_cases r <;> rfl
theorem mr_ex (x : Fin 3 → ℝ) (r : Fin 3) : mr x (ex r) = x r := by fin_cases r <;> simp [ex, mr]
theorem dgr_ex (r : Fin 3) : dgr (ex r) = 1 := by fin_cases r <;> rfl
theorem sv_le (r : Fin 3) : sv r ≤ 2880 := by fin_cases r <;> simp [sv]

theorem shx {n B d : ℕ} {f : (Fin 3 → ℝ) → ℝ} (h : Den PT n B d f) (r : Fin 3) : Den PT (Nat.shiftLeft n (sv r)) B (d + 1) (fun x => f x * x r) := by
  have := h.shm (ex r)
  rw [sl_ex, dgr_ex] at this
  exact this.congr fun x => by rw [mr_ex]

theorem cc_lt (C : Cert) (i j : ℕ) : cc C i j < 2 ^ 24 := dg_lt _ _ _
theorem hh_lt (C : Cert) (i j : ℕ) : hh C i j < 2 ^ 24 := dg_lt _ _ _

/-- the interval of the pair is contained in `[-1, 1]` -/
def boxOk (C : Cert) (i j : ℕ) : Prop := hh C i j ≤ cc C i j ∧ cc C i j + hh C i j ≤ 2 ^ 24

/-- `D t`, `D (1 - t)` -/
noncomputable def tt (C : Cert) (i j : ℕ) (x : ℝ) : ℝ := (cc C i j : ℝ) - 2 ^ 23 + hh C i j * x
noncomputable def gg (C : Cert) (i j : ℕ) (x : ℝ) : ℝ := 2 ^ 24 - (cc C i j : ℝ) - hh C i j * x

theorem gg_eq (C : Cert) (i j : ℕ) (x : ℝ) : gg C i j x = 2 ^ 23 - tt C i j x := by unfold gg tt; ring

theorem T_den {C : Cert} {i j : ℕ} (hb : boxOk C i j) (r : Fin 3) : Den PT (T C i j (sv r)) (2 ^ 23) 1 (fun x => tt C i j (x r)) := by
  have h0 := (shx (Den.const (P := PT) (hh C i j)) r)
  obtain ⟨F, r1, _, r3⟩ := h0
  have r1' : Rep PT (Nat.shiftLeft (hh C i j) (sv r)) (MvPolynomial.C (hh C i j : ℤ) * mp (ex r)) := by
    unfold Rep
    rw [map_mul, ev_mp, sl_ex, show ev PT (MvPolynomial.C (hh C i j : ℤ)) = (hh C i j : ℤ) from eval_C _]
    show (((hh C i j) <<< sv r : ℕ) : ℤ) ≡ _ [ZMOD _]
    rw [Nat.shiftLeft_eq]; push_cast; rfl
  refine ⟨MvPolynomial.C ((cc C i j : ℤ) - 2 ^ 23) + MvPolynomial.C (hh C i j : ℤ) * mp (ex r), ?_, ?_, fun x => ?_⟩
  · refine Rep.add ?_ r1'
    unfold Rep
    rw [show ev PT (MvPolynomial.C ((cc C i j : ℤ) - 2 ^ 23)) = (cc C i j : ℤ) - 2 ^ 23 from eval_C _]
    show ((cc C i j + (pM - 0x800000) : ℕ) : ℤ) ≡ _ [ZMOD _]
    have h1 : 0x800000 ≤ pM := by
      rw [pM_eq]
      calc 0x800000 = 2 ^ 23 := by norm_num
        _ ≤ 2 ^ Mb PT := Nat.pow_le_pow_right (by norm_num) (by decide)
    rw [Nat.cast_add, Nat.cast_sub h1, pM_eq]
    push_cast
    have h2 : ((2 : ℤ) ^ Mb PT) ≡ 0 [ZMOD (2 : ℤ) ^ Mb PT] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have := (Int.ModEq.refl (cc C i j : ℤ)).add (h2.sub (Int.ModEq.refl (8388608 : ℤ)))
    refine this.trans ?_
    norm_num
    rfl
  · obtain ⟨u1, u2⟩ := hb
    have b1 : |(cc C i j : ℤ) - 2 ^ 23| ≤ ((2 ^ 23 - hh C i j : ℕ) : ℤ) := by
      have hle : hh C i j ≤ 2 ^ 23 := by omega
      rw [Nat.cast_sub hle, abs_le]
      push_cast
      have w1 : (hh C i j : ℤ) ≤ cc C i j := by exact_mod_cast u1
      have w2 : (cc C i j : ℤ) + hh C i j ≤ 2 ^ 24 := by exact_mod_cast u2
      constructor <;> linarith
    have b2 := (Bd.natCast (hh C i j)).mul (bd_mp (ex r))
    rw [dgr_ex] at b2
    refine (((Bd.C b1).mono le_rfl (Nat.zero_le 1)).add (b2.mono le_rfl (by norm_num))).mono ?_ le_rfl
    omega
  · rw [map_add, map_mul, rv_C, rv_C, rv_mp, mr_ex]
    unfold tt; push_cast; ring

theorem Gg_den {C : Cert} {i j : ℕ} (hb : boxOk C i j) (r : Fin 3) : Den PT (Gg C i j (sv r)) (2 ^ 24) 1 (fun x => gg C i j (x r)) := by
  have h0 := shx (Den.const (P := PT) (hh C i j)) r
  have h1 := (Den.const (P := PT) (ee C i j)).mono (le_refl _) (Nat.zero_le 1)
  have hle : hh C i j ≤ cc C i j := hb.1
  have hs : Nat.shiftLeft (hh C i j) (sv r) ≤ ee C i j + 2 ^ Mb PT := by
    show hh C i j <<< sv r ≤ _
    rw [Nat.shiftLeft_eq]
    calc hh C i j * 2 ^ sv r ≤ 2 ^ 24 * 2 ^ 2880 := Nat.mul_le_mul (hh_lt C i j).le (Nat.pow_le_pow_right (by norm_num) (sv_le r))
      _ = 2 ^ 2904 := by rw [← pow_add]
      _ ≤ 2 ^ Mb PT := Nat.pow_le_pow_right (by norm_num) (by decide)
      _ ≤ _ := Nat.le_add_left _ _
  have h2 := h1.sub h0 hs
  rw [← pM_eq] at h2
  have he : (ee C i j : ℕ) = 2 ^ 24 - cc C i j := rfl
  refine (h2.mono ?_ le_rfl).congr fun x => ?_
  · have := cc_lt C i j
    omega
  · unfold gg
    rw [he, Nat.cast_sub (cc_lt C i j).le]
    push_cast; ring

theorem Q_den {C : Cert} {i j : ℕ} (hb : boxOk C i j) (r : Fin 3) : Den PT (Q C i j (sv r)) (2 ^ 47) 2 (fun x => 2 ^ 46 - tt C i j (x r) ^ 2) := by
  have h := ((Den.const (P := PT) 0x400000000000).mono (le_refl _) (Nat.zero_le 2)).sb ((T_den hb r).mm (T_den hb r))
  exact (h.mono (by norm_num) le_rfl).congr fun x => by push_cast; ring

/-! ## The four entries of two neighbours -/

theorem dg_shift (w x u s : ℕ) : dg w (Nat.shiftRight x u) s = dg w x (u + s) := by
  show (x >>> u) >>> s &&& _ = x >>> (u + s) &&& _
  rw [Nat.shiftRight_add]

/-- the value of the four entries: `∑ q (v (2a) + v (2a+1) x) (v (2b) + v (2b+1) y)` -/
noncomputable def ph (m : ℕ) (v : ℕ → ℕ → ℤ) (a b : ℕ) (x y : ℝ) : ℝ :=
  ∑ q ∈ range m, ((v q (2 * a) : ℝ) + v q (2 * a + 1) * x) * ((v q (2 * b) : ℝ) + v q (2 * b + 1) * y)

/-- the digits of a Gram matrix with `n` rows -/
def GS (n g m : ℕ) (v : ℕ → ℕ → ℤ) : Prop :=
  ∀ r s, r < n → s < n → ((dg 78 g (108 * (r + (n + 1) * s)) : ℕ) : ℤ) = 2 ^ 77 + ∑ q ∈ range m, v q r * v q s

theorem GS.real {n g m : ℕ} {v : ℕ → ℕ → ℤ} (h : GS n g m v) {r s : ℕ} (hr : r < n) (hs : s < n) :
    ((dg 78 g (108 * (r + (n + 1) * s)) : ℕ) : ℝ) = 2 ^ 77 + ∑ q ∈ range m, (v q r : ℝ) * v q s := by
  have := h r s hr hs
  have h2 : (((dg 78 g (108 * (r + (n + 1) * s)) : ℕ) : ℤ) : ℝ) = ((2 ^ 77 + ∑ q ∈ range m, v q r * v q s : ℤ) : ℝ) := by rw [this]
  rw [Int.cast_natCast] at h2
  rw [h2]
  push_cast
  norm_num

theorem four_den {g m : ℕ} {v : ℕ → ℕ → ℤ} (h : GS 22 g m v) {a b : ℕ} (ha : a < 11) (hb : b < 11) (e : ℕ × ℕ × ℕ) (p q : Fin 3)
    (hM : Nat.shiftLeft (Nat.mul (Nat.succ (Nat.shiftLeft 1 (sv p))) (Nat.succ (Nat.shiftLeft 1 (sv q)))) (Nat.add (sl PT e) 77) ≤ pM) :
    Den PT (four (at2 g a b) (sl PT e) (sv p) (sv q)) (2 ^ 81) (2 + dgr e) (fun x => ph m v a b (x p) (x q) * mr x e) := by
  have hd : ∀ u v', u < 2 → v' < 2 → dg 78 (at2 g a b) (108 * u + 2484 * v') = dg 78 g (108 * ((2 * a + u) + (22 + 1) * (2 * b + v'))) := fun u v' _ _ => by
    unfold at2
    rw [dg_shift]
    congr 1
    show 216 * a + 4968 * b + (108 * u + 2484 * v') = _
    ring
  have d00 := hd 0 0 (by norm_num) (by norm_num)
  have d10 := hd 1 0 (by norm_num) (by norm_num)
  have d01 := hd 0 1 (by norm_num) (by norm_num)
  have d11 := hd 1 1 (by norm_num) (by norm_num)
  norm_num at d00 d10 d01 d11
  have c := fun s => (Den.const (P := PT) (dg 78 (at2 g a b) s)).mono (dg_lt 78 _ s).le (Nat.zero_le 0)
  have k1 := ((c 0).mono le_rfl (Nat.zero_le 1)).add (shx (c 108) p)
  have k2 := ((c 2484).mono le_rfl (Nat.zero_le 1)).add (shx (c 2592) p)
  have k3 := (k1.mono le_rfl (show 1 ≤ 2 by norm_num)).add (shx k2 q)
  have k4 := k3.shm e
  have one : Den PT 1 1 0 (fun _ => 1) := (Den.const (P := PT) 1).congr fun _ => by norm_num
  have s1 : ∀ r, Den PT (Nat.succ (Nat.shiftLeft 1 (sv r))) 2 1 (fun x => x r + 1) := fun r => by
    have := (shx one r).add (one.mono (le_refl _) (Nat.zero_le 1))
    exact this.congr fun x => by ring
  have n1 := (((s1 p).mul (s1 q)).shm e).shl 77
  have e1 : Nat.shiftLeft (Nat.shiftLeft (Nat.mul (Nat.succ (Nat.shiftLeft 1 (sv p))) (Nat.succ (Nat.shiftLeft 1 (sv q)))) (sl PT e)) 77
      = Nat.shiftLeft (Nat.mul (Nat.succ (Nat.shiftLeft 1 (sv p))) (Nat.succ (Nat.shiftLeft 1 (sv q)))) (Nat.add (sl PT e) 77) :=
    (Nat.shiftLeft_add _ _ _).symm
  rw [e1] at n1
  have n2 := n1.negM hM
  have fin := k4.add (n2.mono le_rfl (by norm_num))
  refine (fin.mono (by norm_num) le_rfl).congr fun x => ?_
  have t := fun u v' (hu : u < 2) (hv : v' < 2) => h.real (r := 2 * a + u) (s := 2 * b + v') (by omega) (by omega)
  have t00 := t 0 0 (by norm_num) (by norm_num)
  have t10 := t 1 0 (by norm_num) (by norm_num)
  have t01 := t 0 1 (by norm_num) (by norm_num)
  have t11 := t 1 1 (by norm_num) (by norm_num)
  norm_num at t00 t10 t01 t11
  rw [d00, d10, d01, d11, t00, t10, t01, t11]
  have hph : ph m v a b (x p) (x q) = ∑ q ∈ range m, (v q (2 * a) : ℝ) * v q (2 * b) + (∑ q ∈ range m, (v q (2 * a + 1) : ℝ) * v q (2 * b)) * x p
      + ((∑ q ∈ range m, (v q (2 * a) : ℝ) * v q (2 * b + 1)) + (∑ q ∈ range m, (v q (2 * a + 1) : ℝ) * v q (2 * b + 1)) * x p) * x q := by
    unfold ph
    simp only [sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun q _ => by ring
  rw [hph]
  ring

end HE.N11.Box
