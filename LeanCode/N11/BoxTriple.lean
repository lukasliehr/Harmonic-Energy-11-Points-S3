import N11.BoxInv

/-!
# What the test of a triple proves

`roots_den`: the number `roots C i j k` denotes the sum of the rooted forms. `tri_spec`: `triOk` gives an upper bound of the rooted forms and the balance
terms by functions of one pair each.
-/

namespace HE.N11.Box

open CAP CAP.Wsos MvPolynomial Finset

variable {C : Cert}

/-! ## The rooted forms -/

def ex2 (p q : Fin 3) : ℕ × ℕ × ℕ := ((ex p).1 + (ex q).1, (ex p).2.1 + (ex q).2.1, (ex p).2.2 + (ex q).2.2)
theorem sl_ex2 (p q : Fin 3) : sl PT (ex2 p q) = Nat.add (sv p) (sv q) := by fin_cases p <;> fin_cases q <;> rfl
theorem dgr_ex2 (p q : Fin 3) : dgr (ex2 p q) = 2 := by fin_cases p <;> fin_cases q <;> rfl
theorem mr_ex2 (x : Fin 3 → ℝ) (p q : Fin 3) : mr x (ex2 p q) = x p * x q := by
  rw [← mr_ex x p, ← mr_ex x q]
  unfold mr ex2
  simp only [pow_add]
  ring

theorem four_ok (p q : Fin 3) {s : ℕ} (hs : s ≤ 5760) :
    Nat.shiftLeft (Nat.mul (Nat.succ (Nat.shiftLeft 1 (sv p))) (Nat.succ (Nat.shiftLeft 1 (sv q)))) (Nat.add s 77) ≤ pM := by
  have h1 : ∀ r, Nat.succ (Nat.shiftLeft 1 (sv r)) ≤ 2 ^ 2881 := fun r => by
    show 1 <<< sv r + 1 ≤ _
    rw [Nat.one_shiftLeft, pow_succ, mul_two]
    exact Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) (sv_le r)) Nat.one_le_two_pow
  show (Nat.succ _ * Nat.succ _) <<< (s + 77) ≤ pM
  rw [Nat.shiftLeft_eq]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (h1 p) (h1 q)) (Nat.pow_le_pow_right (by norm_num) (show s + 77 ≤ 5837 by omega))).trans ?_
  rw [← pow_add, ← pow_add]
  exact pow_le_pM (by norm_num)

/-- the entry `a, b` of a Gram matrix -/
noncomputable def gr (m : ℕ) (v : ℕ → ℕ → ℤ) (a b : ℕ) : ℝ := ∑ q ∈ range m, (v q a : ℝ) * v q b

/-- the rooted forms at the root `r`, for the neighbours `a, b` with the variables `xa, xb`; `y` stands for `D^2 y`, `d1, d2` for `D^2 (1 - t^2)` -/
noncomputable def RR (C : Cert) (vA vC vD : ℕ → ℕ → ℕ → ℤ) (r a b : ℕ) (xa xb y d1 d2 : ℝ) : ℝ :=
  2 ^ 93 * (ph C.na (vA r) a b xa xb * (xa * xb)) + 2 ^ 47 * (y * ph C.nc (vC r) a b xa xb) + gr C.nd (vD r) a b * (3 * (y * y) - d1 * d2)

theorem rootA_den {v : ℕ → ℕ → ℕ → ℤ} (h : ∀ i, GS 22 (GA C i) C.na (v i)) (r : ℕ) {a b : ℕ} (ha : a < 11) (hb : b < 11) (p q : Fin 3) :
    Den PT (rootA C r a b (sv p) (sv q)) (2 ^ 81) 4 (fun x => ph C.na (v r) a b (x p) (x q) * (x p * x q)) := by
  have hs : sl PT (ex2 p q) ≤ 5760 := by
    rw [sl_ex2]; have h1 := sv_le p; have h2 := sv_le q
    show sv p + sv q ≤ _
    omega
  have := four_den (h r) ha hb (ex2 p q) p q (four_ok p q hs)
  rw [sl_ex2, dgr_ex2] at this
  exact this.congr fun x => by rw [mr_ex2]

theorem rootC_den {v : ℕ → ℕ → ℕ → ℤ} (h : ∀ i, GS 22 (GC C i) C.nc (v i)) (r : ℕ) {a b : ℕ} (ha : a < 11) (hb : b < 11) (p q : Fin 3)
    {y : ℕ} {fy : (Fin 3 → ℝ) → ℝ} (hy : Den PT y (2 ^ 47) 2 fy) :
    Den PT (rootC C r a b (sv p) (sv q) y) (2 ^ 47 * 2 ^ 81) 4 (fun x => fy x * ph C.nc (v r) a b (x p) (x q)) := by
  have := four_den (h r) ha hb (0, 0, 0) p q (four_ok p q (by decide))
  rw [show sl PT (0, 0, 0) = 0 from rfl, show dgr (0, 0, 0) = 0 from rfl] at this
  exact (hy.mm this).congr fun x => by simp [mr]

theorem rootD_den {v : ℕ → ℕ → ℕ → ℤ} (h : ∀ i, GS 11 (GD C i) C.nd (v i)) (r : ℕ) {a b : ℕ} (ha : a < 11) (hb : b < 11)
    {y d1 d2 : ℕ} {fy f1 f2 : (Fin 3 → ℝ) → ℝ} (hy : Den PT y (2 ^ 47) 2 fy) (h1 : Den PT d1 (2 ^ 47) 2 f1) (h2 : Den PT d2 (2 ^ 47) 2 f2) :
    Den PT (rootD C r a b y d1 d2) (2 ^ 175) 4 (fun x => gr C.nd (v r) a b * (3 * (fy x * fy x) - f1 x * f2 x)) := by
  have hd := (h r).real ha hb
  have a1 := ((Den.const (P := PT) (at1 (GD C r) a b)).mono (dg_lt 78 _ _).le le_rfl).add
    ((Den.const (P := PT) 0x20000000000000000000).negM ((show 0x20000000000000000000 = 2 ^ 77 by norm_num).le.trans (pow_le_pM (by norm_num))))
  have a2 := ((Den.const (P := PT) 3).mul (hy.mm hy)).sb ((h1.mm h2).mono le_rfl (show _ ≤ 0 + (2 + 2) by norm_num))
  refine ((a1.mm a2).mono (by norm_num) (by norm_num)).congr fun x => ?_
  have e : ((at1 (GD C r) a b : ℕ) : ℝ) = 2 ^ 77 + gr C.nd (v r) a b := by
    unfold gr
    rw [← hd]
    unfold at1
    rw [show Nat.add (Nat.mul 108 a) (Nat.mul 1296 b) = 108 * (a + (11 + 1) * b) by show 108 * a + 1296 * b = _; ring]
  rw [e]
  push_cast; ring

/-- `D^2 y` for the pairs with the values `u` (the opposite pair), `v`, `w` -/
def yR (u v w : ℝ) : ℝ := 2 ^ 23 * u - v * w

theorem y_den {t1 t2 t3 : ℕ} {f1 f2 f3 : (Fin 3 → ℝ) → ℝ} (h1 : Den PT t1 (2 ^ 23) 1 f1) (h2 : Den PT t2 (2 ^ 23) 1 f2) (h3 : Den PT t3 (2 ^ 23) 1 f3) :
    Den PT (sb (Nat.shiftLeft t1 23) (Nat.mul t2 t3)) (2 ^ 47) 2 (fun x => yR (f1 x) (f2 x) (f3 x)) :=
  (((h1.shl 23).mono le_rfl (show 1 ≤ 2 by norm_num)).sb (h2.mul h3)).mono (by norm_num) le_rfl

/-- the Gram matrices of all rooted forms -/
structure Gr (C : Cert) (vA vC vD : ℕ → ℕ → ℕ → ℤ) : Prop where
  ha : ∀ i, GS 22 (GA C i) C.na (vA i)
  hc : ∀ i, GS 22 (GC C i) C.nc (vC i)
  hd : ∀ i, GS 11 (GD C i) C.nd (vD i)

theorem gram_GS (n x m : ℕ) (hm : m ≤ 64) : ∃ v, GS n (gram n x m) m v := gram_spec n x m (hm.trans (by norm_num))

theorem exists_Gr (hC : Par C) : ∃ vA vC vD, Gr C vA vC vD := by
  have h1 : ∀ i, ∃ v, GS 22 (GA C i) C.na v := fun i => gram_GS _ _ _ hC.na
  have h2 : ∀ i, ∃ v, GS 22 (GC C i) C.nc v := fun i => gram_GS _ _ _ hC.nc
  have h3 : ∀ i, ∃ v, GS 11 (GD C i) C.nd v := fun i => gram_GS _ _ _ hC.nd
  choose vA hA using h1
  choose vC hC' using h2
  choose vD hD using h3
  exact ⟨vA, vC, vD, hA, hC', hD⟩

/-- the sum of the rooted forms of a triple as a function of the three variables; `t0, t1, t2` are `D t` for the pairs `ij, ik, jk` -/
noncomputable def RT (C : Cert) (vA vC vD : ℕ → ℕ → ℕ → ℤ) (i j k : ℕ) (x : Fin 3 → ℝ) (t0 t1 t2 : ℝ) : ℝ :=
  RR C vA vC vD i j k (x 0) (x 1) (yR t2 t0 t1) (2 ^ 46 - t0 ^ 2) (2 ^ 46 - t1 ^ 2)
    + RR C vA vC vD j i k (x 0) (x 2) (yR t1 t0 t2) (2 ^ 46 - t0 ^ 2) (2 ^ 46 - t2 ^ 2)
    + RR C vA vC vD k i j (x 1) (x 2) (yR t0 t1 t2) (2 ^ 46 - t1 ^ 2) (2 ^ 46 - t2 ^ 2)

theorem roots_den {vA vC vD : ℕ → ℕ → ℕ → ℤ} (h : Gr C vA vC vD) {i j k : ℕ} (hi : i < 11) (hj : j < 11) (hk : k < 11)
    (b0 : boxOk C i j) (b1 : boxOk C i k) (b2 : boxOk C j k) :
    Den PT (roots C i j k) (2 ^ 178) 4 (fun x => RT C vA vC vD i j k x (tt C i j (x 0)) (tt C i k (x 1)) (tt C j k (x 2))) := by
  have t0 : Den PT (T C i j 192) _ _ _ := T_den b0 0
  have t1 : Den PT (T C i k 2112) _ _ _ := T_den b1 1
  have t2 : Den PT (T C j k 2880) _ _ _ := T_den b2 2
  have q0 : Den PT (Q C i j 192) _ _ _ := Q_den b0 0
  have q1 : Den PT (Q C i k 2112) _ _ _ := Q_den b1 1
  have q2 : Den PT (Q C j k 2880) _ _ _ := Q_den b2 2
  have y1' : Den PT (y1 C i j k) _ _ _ := y_den t2 t0 t1
  have y2' : Den PT (y2 C i j k) _ _ _ := y_den t1 t0 t2
  have y3' : Den PT (y3 C i j k) _ _ _ := y_den t0 t1 t2
  have A := ((rootA_den h.ha i hj hk 0 1).add ((rootA_den h.ha j hi hk 0 2).add (rootA_den h.ha k hi hj 1 2))).shl 93
  have C' := ((rootC_den h.hc i hj hk 0 1 y1').add ((rootC_den h.hc j hi hk 0 2 y2').add (rootC_den h.hc k hi hj 1 2 y3'))).shl 47
  have D := ((rootD_den h.hd i hj hk y1' q0 q1).add ((rootD_den h.hd j hi hk y2' q0 q2).add (rootD_den h.hd k hi hj y3' q1 q2)))
  refine (((A.add C').add D).mono (by norm_num) le_rfl).congr fun x => ?_
  unfold RT RR
  ring

/-! ## The test -/

theorem inj_PT : LayoutInj PT.D PT.k1 PT.k2 := layoutInj_of_ok (by decide +kernel)

/-- the function given by the digits of `e` at the monomials `l` -/
noncomputable def pur (l : List (ℕ × ℕ × ℕ)) (e : ℕ) (x : Fin 3 → ℝ) : ℝ := (l.map fun q => (((dg 184 e (sl PT q) : ℕ) : ℝ) - 2 ^ 183) * mr x q).sum

theorem small_T {p m : List (ℕ × ℕ × ℕ)} (hp : okL PT p) (hm : okL PT m) {k n B : ℕ} {f : (Fin 3 → ℝ) → ℝ} (hk : k ≤ 182) (hn : Den PT n B 4 f)
    (hs : small (p.map (sl PT)) (m.map (sl PT)) k (off (p.map (sl PT)) (m.map (sl PT)) k n) = true) (hB : B + p.length * 2 ^ 183 + m.length * 2 ^ 182 < 2 ^ 191) :
    ∀ x : Fin 3 → ℝ, (∀ i, |x i| ≤ 1) → |f x - pur p (off (p.map (sl PT)) (m.map (sl PT)) k n) x| ≤ m.length * 2 ^ k := by
  refine small_den inj_PT (by decide) (by decide) (by decide) (by decide) hp hm (w := 184) (by norm_num) (by decide) (show k + 1 ≤ 192 by omega) hn ?_ (Nat.eq_of_beq_eq_true hs) ?_
  · unfold off half mM
    rw [show Nat.shiftLeft 1 183 = 2 ^ (184 - 1) from Nat.one_shiftLeft _, show 11712 = Mb PT by decide]
    congr 3
    show ones _ <<< k = _
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
  · refine lt_of_le_of_lt ?_ hB
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hk)) _

def pure0e : List (ℕ × ℕ × ℕ) := [(0, 0, 0), (1, 0, 0), (2, 0, 0), (3, 0, 0), (4, 0, 0), (0, 1, 0), (0, 2, 0), (0, 3, 0), (0, 4, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4)]
def mix0e : List (ℕ × ℕ × ℕ) := [(1, 1, 0), (2, 1, 0), (3, 1, 0), (1, 2, 0), (2, 2, 0), (1, 3, 0), (1, 0, 1), (2, 0, 1), (3, 0, 1), (1, 0, 2), (2, 0, 2), (1, 0, 3),
  (0, 1, 1), (0, 2, 1), (0, 3, 1), (0, 1, 2), (0, 2, 2), (0, 1, 3), (1, 1, 1), (2, 1, 1), (1, 2, 1), (1, 1, 2)]
theorem pure0_eq : pure0 = pure0e.map (sl PT) := by decide
theorem mix0_eq : mix0 = mix0e.map (sl PT) := by decide
def mix1e (r : Fin 3) : List (ℕ × ℕ × ℕ) := ![[(0, 1, 0), (0, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2)], [(1, 0, 0), (0, 0, 1), (2, 0, 0), (1, 0, 1), (0, 0, 2)], [(1, 0, 0), (0, 1, 0), (2, 0, 0), (1, 1, 0), (0, 2, 0)]] r
theorem mix1_eq (r : Fin 3) : mix1 r = (mix1e r).map (sl PT) := by fin_cases r <;> decide

/-- a coefficient without variables -/
noncomputable def dz (e : ℕ) : ℝ := ((dg 184 e 0 : ℕ) : ℝ) - 2 ^ 183

theorem small_one {n k : ℕ} {f : (Fin 3 → ℝ) → ℝ} (r : Fin 3) (hk : k ≤ 182) (hn : Den PT n (2 ^ 189) 2 f) (hs : small [0] (mix1 r) k (off [0] (mix1 r) k n) = true)
    {x : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ 1) : f x ≤ dz (off [0] (mix1 r) k n) + 5 * 2 ^ k := by
  rw [mix1_eq, show ([0] : List ℕ) = [(0, 0, 0)].map (sl PT) by decide] at hs ⊢
  have h := small_T (p := [(0, 0, 0)]) (by decide) (by fin_cases r <;> decide) hk (hn.mono le_rfl (show 2 ≤ 4 by norm_num)) hs (by fin_cases r <;> norm_num [mix1e]) x hx
  have e : (mix1e r).length = 5 := by fin_cases r <;> rfl
  rw [e] at h
  have h2 := (abs_le.mp h).2
  unfold pur at h2
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
  rw [show mr x (0, 0, 0) = 1 by simp [mr], show sl PT (0, 0, 0) = 0 from rfl, mul_one] at h2
  unfold dz
  simp only [List.map_cons, List.map_nil]
  rw [show sl PT (0, 0, 0) = 0 from rfl]
  push_cast at h2
  linarith

theorem allN_iff (f : ℕ → Bool) : ∀ n, allN f n = true → ∀ q, q < n → f q = true
  | 0, _, _, hq => absurd hq (Nat.not_lt_zero _)
  | n + 1, h, q, hq => by
    have h' : (f n && allN f n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h1 | h1
    · exact allN_iff f n h'.2 q h1
    · rw [h1]; exact h'.1

/-- the balance terms of a pair in a triple: `P = 1 / (1 - t)`, `m1, m2` multipliers, `u1, u2` the values `D t` of the two other pairs -/
def BT (P m1 m2 u1 u2 : ℝ) : ℝ := P * (m1 * u1 + m2 * u2) + P ^ 2 * ((m1 - m2) * (u2 - u1))

theorem tri_spec (hC : Par C) {vA vC vD : ℕ → ℕ → ℕ → ℤ} (h : Gr C vA vC vD) {i j k : ℕ} (hi : i < 11) (hj : j < 11) (hk : k < 11)
    (b0 : boxOk C i j) (b1 : boxOk C i k) (b2 : boxOk C j k) {gq : ℕ → ℕ → ℕ → ℕ} {G : (Fin 3 → ℝ) → ℝ} (hG : Den PT (gq i j k) (2 ^ 184) 4 G)
    (ht : triOk C gq i j k = true) {x : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ 1) (g0 : 0 < gg C i j (x 0)) (g1 : 0 < gg C i k (x 1)) (g2 : 0 < gg C j k (x 2))
    (hd : 0 ≤ det3 (tt C i j (x 0)) (tt C i k (x 1)) (tt C j k (x 2))) {P0 P1 P2 : ℝ} (hP0 : P0 = 2 ^ 23 / gg C i j (x 0)) (hP1 : P1 = 2 ^ 23 / gg C i k (x 1))
    (hP2 : P2 = 2 ^ 23 / gg C j k (x 2)) :
    RT C vA vC vD i j k x (tt C i j (x 0)) (tt C i k (x 1)) (tt C j k (x 2))
      + 2 ^ 79 * (BT P0 (mur C i k (x 1)) (mur C j k (x 2)) (tt C i k (x 1)) (tt C j k (x 2)) + BT P1 (mur C i j (x 0)) (mur C k j (x 2)) (tt C i j (x 0)) (tt C j k (x 2))
        + BT P2 (mur C j i (x 0)) (mur C k i (x 1)) (tt C i j (x 0)) (tt C i k (x 1))) + G x
      ≤ pur pure0e (E0 C gq i j k) x + 22 * 2 ^ C.k0
        + ((P0 * (dz (E1 C i j k 0) + 5 * 2 ^ C.k1) + P0 ^ 2 * (dz (E2 C i j k 0) + 5 * 2 ^ C.k2))
          + (P1 * (dz (E1 C i j k 1) + 5 * 2 ^ C.k1) + P1 ^ 2 * (dz (E2 C i j k 1) + 5 * 2 ^ C.k2))
          + (P2 * (dz (E1 C i j k 2) + 5 * 2 ^ C.k1) + P2 ^ 2 * (dz (E2 C i j k 2) + 5 * 2 ^ C.k2))) := by
  unfold triOk at ht
  rw [Bool.and_eq_true] at ht
  obtain ⟨s0, s12⟩ := ht
  have s12' := allN_iff _ _ s12
  have t0 : Den PT (T C i j 192) _ _ _ := T_den b0 0
  have t1 : Den PT (T C i k 2112) _ _ _ := T_den b1 1
  have t2 : Den PT (T C j k 2880) _ _ _ := T_den b2 2
  obtain ⟨f9, a1, a2⟩ := poly9_pos b0 b1 b2 hC.s9
  obtain ⟨u0, u1, u2, U0, U1, U2, U3⟩ := pair_spec hC i j k 0 b0
  obtain ⟨v0, v1, v2, V0, V1, V2, V3⟩ := pair_spec hC i j k 1 b1
  obtain ⟨w0, w1, w2, W0, W1, W2, W3⟩ := pair_spec hC i j k 2 b2
  have e0 := (((roots_den h hi hj hk b0 b1 b2).add a1).add hG).add (U0.add (V0.add W0))
  have r0 := small_T (p := pure0e) (m := mix0e) (by decide) (by decide) hC.k0 e0 (by rw [← pure0_eq, ← mix0_eq]; exact s0) (by norm_num [pure0e, mix0e]) x hx
  rw [← pure0_eq, ← mix0_eq] at r0
  have r0' := (abs_le.mp r0).2
  have c1 : ∀ r, r < 3 → small [0] (mix1 r) C.k1 (E1 C i j k r) = true := fun r hr => ((Bool.and_eq_true _ _).mp (s12' r hr)).1
  have c2 : ∀ r, r < 3 → small [0] (mix1 r) C.k2 (E2 C i j k r) = true := fun r hr => ((Bool.and_eq_true _ _).mp (s12' r hr)).2
  have F10 := small_one 0 hC.k1 (F1_den (d := k) (sa := 1) (sb' := 2) U1 t1 t2) (c1 0 (by norm_num)) hx
  have F11 := small_one 1 hC.k1 (F1_den (d := j) (sa := 0) (sb' := 2) V1 t0 t2) (c1 1 (by norm_num)) hx
  have F12 := small_one 2 hC.k1 (F1_den (d := i) (sa := 0) (sb' := 1) W1 t0 t1) (c1 2 (by norm_num)) hx
  have F20 := small_one 0 hC.k2 (F2_den (d := k) (sa := 1) (sb' := 2) U2 t1 t2) (c2 0 (by norm_num)) hx
  have F21 := small_one 1 hC.k2 (F2_den (d := j) (sa := 0) (sb' := 2) V2 t0 t2) (c2 1 (by norm_num)) hx
  have F22 := small_one 2 hC.k2 (F2_den (d := i) (sa := 0) (sb' := 1) W2 t0 t1) (c2 2 (by norm_num)) hx
  change _ ≤ dz (E1 C i j k 0) + _ at F10
  change _ ≤ dz (E1 C i j k 1) + _ at F11
  change _ ≤ dz (E1 C i j k 2) + _ at F12
  change _ ≤ dz (E2 C i j k 0) + _ at F20
  change _ ≤ dz (E2 C i j k 1) + _ at F21
  change _ ≤ dz (E2 C i j k 2) + _ at F22
  change _ ≤ ((22 : ℕ) : ℝ) * 2 ^ C.k0 at r0'
  change _ - pur pure0e (E0 C gq i j k) x ≤ _ at r0'
  have Z0 := U3 x (hx 0) g0
  have Z1 := V3 x (hx 1) g1
  have Z2 := W3 x (hx 2) g2
  have Z9 := a2 x hx hd
  have D : (0 : ℝ) < 2 ^ 23 := by norm_num
  rw [← hP0] at Z0
  rw [← hP1] at Z1
  rw [← hP2] at Z2
  have p0 : 0 ≤ P0 := by rw [hP0]; exact (div_pos D g0).le
  have p1 : 0 ≤ P1 := by rw [hP1]; exact (div_pos D g1).le
  have p2 : 0 ≤ P2 := by rw [hP2]; exact (div_pos D g2).le
  have m10 := mul_le_mul_of_nonneg_left F10 p0
  have m11 := mul_le_mul_of_nonneg_left F11 p1
  have m12 := mul_le_mul_of_nonneg_left F12 p2
  have m20 := mul_le_mul_of_nonneg_left F20 (sq_nonneg P0)
  have m21 := mul_le_mul_of_nonneg_left F21 (sq_nonneg P1)
  have m22 := mul_le_mul_of_nonneg_left F22 (sq_nonneg P2)
  clear F10 F11 F12 F20 F21 F22
  simp only [mul_add] at m10 m11 m12 m20 m21 m22
  unfold BT
  push_cast at r0'
  linarith

end HE.N11.Box
