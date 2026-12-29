import N11.BoxRoots

/-!
# The nonnegative parts of a triple

`poly9_spec`: the number `poly9 C i j k` denotes a function that is nonnegative on the cube, if the Gram determinant is nonnegative.
`pair_spec`: the same for the three parts of M12 and M13: `f0 + p f1 + p^2 f2 ≥ 0` for `p = 1 / (1 - t)`.
-/

namespace HE.N11.Box

open CAP CAP.Wsos MvPolynomial Finset

theorem sumN_den {P : Params} {g : ℕ → ℕ} {B d : ℕ} {f : ℕ → (Fin 3 → ℝ) → ℝ} (h : ∀ q, Den P (g q) B d (f q)) :
    ∀ n, Den P (sumN g n) (n * B) d (fun x => ∑ q ∈ range n, f q x)
  | 0 => ((Den.const (P := P) 0).mono (by simp) (Nat.zero_le _)).congr fun x => by simp
  | n + 1 => by
    have := (h n).add (sumN_den h n)
    exact (this.mono (by rw [Nat.succ_mul]; omega) le_rfl).congr fun x => by rw [sum_range_succ]; ring

/-- the nonnegative functions -/
def Pos (P : Params) (n B d : ℕ) : Prop := ∃ f, Den P n B d f ∧ ∀ x, 0 ≤ f x

theorem sumN_pos {P : Params} {g : ℕ → ℕ} {B d : ℕ} (h : ∀ q, Pos P (g q) B d) (n : ℕ) : Pos P (sumN g n) (n * B) d := by
  choose f h1 h2 using h
  exact ⟨_, sumN_den h1 n, fun x => sum_nonneg fun q _ => h2 q x⟩

theorem sq_pos {P : Params} {n B d : ℕ} {f : (Fin 3 → ℝ) → ℝ} (h : Den P n B d f) : Pos P (sq n) (B * B) (d + d) :=
  ⟨_, h.mul h, fun x => mul_self_nonneg _⟩

/-- subtraction and columns, with the name `pM` -/
theorem subT {n n' B B' d : ℕ} {f f' : (Fin 3 → ℝ) → ℝ} (h : Den PT n B d f) (h' : Den PT n' B' d f') (hn : n' ≤ n + pM) :
    Den PT (Nat.sub (Nat.add n pM) n') (B + B') d (fun x => f x - f' x) := by
  rw [pM_eq] at hn ⊢; exact h.sub h' hn

theorem colT {w : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ 192) {L : List (ℕ × ℕ × ℕ)} (hL : okL PT L) (y : ℕ) {D : ℕ} (hD : ∀ e ∈ L, dgr e ≤ D)
    (hM : 2 ^ (w - 1) * ones (L.map (sl PT)) ≤ pM) :
    ∃ f, Den PT (Nat.add (Nat.land y (colM w (L.map (sl PT)))) (colN w (L.map (sl PT)))) (L.length * 2 ^ (w - 1)) D f := by
  unfold colN
  rw [pM_eq] at hM ⊢
  exact col_den (by decide) hw1 hw hL y hD hM

theorem pow_le_pM {a : ℕ} (h : a ≤ 11712) : 2 ^ a ≤ pM := by rw [pM_eq]; exact Nat.pow_le_pow_right (by norm_num) h

/-! ## M9 -/

/-- the conditions for a list of monomials and all its tails -/
def sufOk : List (ℕ × ℕ × ℕ) → Prop
  | [] => True
  | m :: l => (okL PT (m :: l) ∧ (∀ e ∈ m :: l, dgr e ≤ 2) ∧ 2 ^ 27 * ones ((m :: l).map (sl PT)) ≤ pM ∧ (m :: l).length ≤ 10) ∧ sufOk l

theorem tri9_pos (z mu : ℕ) : ∀ L : List (ℕ × ℕ × ℕ), sufOk L → ∀ n s, Pos PT (tri9 z mu (L.map (sl PT)) n s) (L.length * 2 ^ 61) 4
  | [], _, n, s => ⟨fun _ => 0, ((Den.const (P := PT) 0).mono (by simp) (Nat.zero_le _)).congr fun x => by simp, fun _ => le_rfl⟩
  | m :: l, h, n, s => by
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
    obtain ⟨g, g1, g2⟩ := tri9_pos z mu l h5 (Nat.pred n) (Nat.add s (Nat.mul 28 n))
    obtain ⟨f, hf⟩ := colT (w := 28) (by norm_num) (by norm_num) h1
      (Nat.shiftRight (Nat.mul (dg (Nat.mul 28 n) z s) mu) (Nat.mul 28 (Nat.pred n))) h2 h3
    refine ⟨fun x => f x * f x + g x, ?_, fun x => add_nonneg (mul_self_nonneg _) (g2 x)⟩
    have := (hf.mul hf).add g1
    refine this.mono ?_ le_rfl
    have h6 : (m :: l).length * 2 ^ (28 - 1) ≤ 10 * 2 ^ 27 := Nat.mul_le_mul_right _ h4
    calc _ ≤ 10 * 2 ^ 27 * (10 * 2 ^ 27) + l.length * 2 ^ 61 := Nat.add_le_add_right (Nat.mul_le_mul h6 h6) _
      _ ≤ 2 ^ 61 + l.length * 2 ^ 61 := Nat.add_le_add_right (by norm_num) _
      _ = (m :: l).length * 2 ^ 61 := by rw [List.length_cons]; ring

def mon9e : List (ℕ × ℕ × ℕ) := [(0, 2, 0), (2, 0, 0), (0, 1, 1), (1, 1, 0), (1, 0, 0), (1, 0, 1), (0, 1, 0), (0, 0, 1), (0, 0, 0), (0, 0, 2)]
theorem mon9_eq : mon9 = mon9e.map (sl PT) := by decide
theorem mon9_ok : sufOk mon9e := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, trivial⟩ <;> decide +kernel

theorem S9_pos (z : ℕ) : Pos PT (S9 z) (10 * 2 ^ 61) 4 := by
  unfold S9
  rw [mon9_eq]
  exact tri9_pos z _ _ mon9_ok _ _

/-! ## M10, M11 -/

def linE : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]

theorem S10_pos (z s n : ℕ) : Pos PT (S10 z s n) (n * 2 ^ 50) 2 := by
  refine sumN_pos (B := 2 ^ 50) (fun q => ?_) n
  obtain ⟨f, hf⟩ := colT (w := 24) (L := linE) (by norm_num) (by norm_num) (by decide)
    (Nat.mul (dg 96 z (Nat.add s (Nat.mul 96 q))) (onesm 24 lin 0)) (D := 1) (by decide) (by decide +kernel)
  exact sq_pos hf

theorem om_den (r : Fin 3) : Den PT (om (sv r)) 2 2 (fun x => 1 - x r ^ 2) := by
  have one : Den PT 1 1 0 (fun _ => 1) := (Den.const (P := PT) 1).congr fun _ => by norm_num
  have h1 := shx (shx one r) r
  have hle : Nat.shiftLeft (Nat.shiftLeft 1 (sv r)) (sv r) ≤ 1 + pM := by
    show (1 <<< sv r) <<< sv r ≤ _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, ← pow_add]
    exact (pow_le_pM (by have := sv_le r; omega)).trans (Nat.le_add_left _ _)
  have h2 := subT ((one.mono le_rfl (Nat.zero_le 2))) h1 hle
  have e : Nat.sub (Nat.add 1 pM) (Nat.shiftLeft (Nat.shiftLeft 1 (sv r)) (sv r)) = om (sv r) := by
    unfold om
    rw [show Nat.succ pM = Nat.add 1 pM from Nat.succ_eq_one_add _]
    congr 1
    show (1 <<< sv r) <<< sv r = 1 <<< (sv r <<< 1)
    rw [← Nat.shiftLeft_add, Nat.shiftLeft_eq (sv r) 1, pow_one, mul_two]
  rw [e] at h2
  exact h2.congr fun x => by ring

/-- the polynomials that are nonnegative on the cube -/
def PosC (n B d : ℕ) : Prop := ∃ f, Den PT n B d f ∧ ∀ x : Fin 3 → ℝ, (∀ i, |x i| ≤ 1) → 0 ≤ f x

theorem one_sub_sq {x : ℝ} (h : |x| ≤ 1) : 0 ≤ 1 - x ^ 2 := by
  have := (sq_le_one_iff_abs_le_one x).mpr h
  linarith

theorem M10_pos (C : Cert) (i j k r : ℕ) (s : Fin 3) : PosC (M10 C i j k r (sv s)) (7 * 2 ^ 51) 4 := by
  obtain ⟨f, f1, f2⟩ := S10_pos (zz C i j k) (o10 C i j k r) (hd C i j k 3 (Nat.mul 3 r))
  refine ⟨_, ((om_den s).mm f1).mono ?_ le_rfl, fun x hx => mul_nonneg (one_sub_sq (hx s)) (f2 x)⟩
  have h : hd C i j k 3 (Nat.mul 3 r) < 2 ^ 3 := dg_lt _ _ _
  have := Nat.mul_le_mul_right (2 ^ 50) (Nat.le_pred_of_lt h)
  calc _ ≤ 2 * (7 * 2 ^ 50) := Nat.mul_le_mul_left _ this
    _ = _ := by ring

/-- the determinant, times `D ^ 3` -/
def det3 (u v w : ℝ) : ℝ := 2 * (u * (v * w)) - 2 ^ 23 * (u * u + v * v + w * w - 2 ^ 46)

theorem M11_den {C : Cert} {i j k : ℕ} (h1 : boxOk C i j) (h2 : boxOk C i k) (h3 : boxOk C j k) :
    Den PT (M11 C i j k) (2 ^ 112) 4 (fun x => (dg 40 (zz C i j k) 1540 : ℕ) * det3 (tt C i j (x 0)) (tt C i k (x 1)) (tt C j k (x 2))) := by
  have d1 : Den PT (T C i j 192) _ _ _ := T_den h1 0
  have d2 : Den PT (T C i k 2112) _ _ _ := T_den h2 1
  have d3 : Den PT (T C j k 2880) _ _ _ := T_den h3 2
  have a := (d1.mm (d2.mul d3)).shl 1
  have b := ((d1.mm d1).add (d2.mm d2)).add (d3.mm d3)
  have c := subT b ((Den.const (P := PT) 0x400000000000).mono (le_refl _) (Nat.zero_le _))
    (((show 0x400000000000 = 2 ^ 46 by norm_num).le.trans (pow_le_pM (by norm_num))).trans (Nat.le_add_left _ _))
  rw [show ∀ a b c : ℕ, Nat.add (Nat.add (Nat.add a b) c) pM = Nat.add (Nat.add a b) (Nat.add c pM) from fun a b c => Nat.add_assoc _ _ _] at c
  have e := (a.mono le_rfl (show _ ≤ 3 by norm_num)).sb ((c.shl 23).mono le_rfl (show _ ≤ 3 by norm_num))
  have g := (Den.const (P := PT) (dg 40 (zz C i j k) 1540)).mul e
  refine (g.mono ?_ (by norm_num)).congr fun x => ?_
  · exact (Nat.mul_le_mul_right _ (dg_lt 40 _ _).le).trans (by norm_num)
  · unfold det3; push_cast; ring

theorem poly9_pos {C : Cert} {i j k : ℕ} (h1 : boxOk C i j) (h2 : boxOk C i k) (h3 : boxOk C j k) (hs : C.s9 ≤ 90) :
    ∃ f, Den PT (poly9 C i j k) (2 ^ 158) 4 f ∧
      ∀ x : Fin 3 → ℝ, (∀ i, |x i| ≤ 1) → 0 ≤ det3 (tt C i j (x 0)) (tt C i k (x 1)) (tt C j k (x 2)) → 0 ≤ f x := by
  obtain ⟨f9, a1, a2⟩ := S9_pos (zz C i j k)
  obtain ⟨g0, b1, b2⟩ := M10_pos C i j k 0 0
  obtain ⟨g1, c1, c2⟩ := M10_pos C i j k 1 1
  obtain ⟨g2, d1, d2⟩ := M10_pos C i j k 2 2
  have e := ((a1.shl C.s9).add ((b1.add (c1.add d1)).shl 100)).add ((M11_den h1 h2 h3).shl 33)
  refine ⟨_, e.mono ?_ le_rfl, fun x hx hd => ?_⟩
  · have : 2 ^ C.s9 * (10 * 2 ^ 61) ≤ 2 ^ 90 * (10 * 2 ^ 61) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hs)
    refine (Nat.add_le_add_right (Nat.add_le_add_right this _) _).trans ?_
    norm_num
  · have := a2 x; have := b2 x hx; have := c2 x hx; have := d2 x hx
    positivity

end HE.N11.Box
