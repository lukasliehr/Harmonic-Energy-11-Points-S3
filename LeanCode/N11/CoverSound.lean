import N11.Cover
import N11.CoverKernel
import N11.RootSound

/-!
# Covering by boxes: a graph of joins and relabellings, soundness

`run_sound`: if every minimizer in a source box satisfies `P` and all tests succeed, then this holds for the boxes of all nodes.
`goals_sound`: the same for boxes that are contained in the boxes of some nodes. `srcs_sound`: the sources are boxes of certificates.
-/

namespace HE.N11.Dag

open HE HE.N11.Cover Finset

/-! ## Fields of 48 bits -/

/-- the field `a` with 48 bits -/
def fd (w a : ℕ) : ℕ := (w >>> (48 * a)) % 2 ^ 48
/-- the lower end -/
def wl (w a : ℕ) : ℕ := (w >>> (48 * a)) % 2 ^ 24
/-- `2^24` minus the upper end -/
def wu (w a : ℕ) : ℕ := (w >>> (48 * a + 24)) % 2 ^ 24

/-- **the box of a word is covered** -/
def CovW (P : Conf → Prop) (w : ℕ) : Prop := Cov P (wl w) (fun a => 2 ^ 24 - wu w a)

def W (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => W d n + d n * 2 ^ (48 * n)

theorem W_lt {d : ℕ → ℕ} : ∀ {n}, (∀ a < n, d a < 2 ^ 48) → W d n < 2 ^ (48 * n)
  | 0, _ => by simp [W]
  | n + 1, h => by
    have h1 := W_lt (n := n) fun a ha => h a (by omega)
    have h2 := h n (by omega)
    have e : 2 ^ (48 * (n + 1)) = 2 ^ 48 * 2 ^ (48 * n) := by rw [← pow_add]; congr 1; ring
    have h3 : (d n + 1) * 2 ^ (48 * n) ≤ 2 ^ 48 * 2 ^ (48 * n) := Nat.mul_le_mul_right _ h2
    rw [W, e]
    calc _ < 2 ^ (48 * n) + d n * 2 ^ (48 * n) := Nat.add_lt_add_right h1 _
      _ = (d n + 1) * 2 ^ (48 * n) := by ring
      _ ≤ _ := h3

theorem fd_W {d : ℕ → ℕ} : ∀ {n}, (∀ a < n, d a < 2 ^ 48) → ∀ e < n, fd (W d n) e = d e
  | 0, _, e, he => absurd he (Nat.not_lt_zero e)
  | n + 1, h, e, he => by
    have h1 := W_lt (n := n) fun a ha => h a (by omega)
    rw [W]
    unfold fd
    rw [Nat.shiftRight_eq_div_pow]
    rcases Nat.lt_succ_iff_lt_or_eq.1 he with g | rfl
    · have ih := fd_W (n := n) (fun a ha => h a (by omega)) e g
      unfold fd at ih
      rw [Nat.shiftRight_eq_div_pow] at ih
      have e1 : d n * 2 ^ (48 * n) = 2 ^ (48 * e) * (2 ^ 48 * (d n * 2 ^ (48 * (n - e - 1)))) := by
        have : 48 * n = 48 * e + (48 + 48 * (n - e - 1)) := by omega
        rw [this, pow_add, pow_add]; ring
      rw [e1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left, ih]
    · rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h1, Nat.zero_add]
      exact Nat.mod_eq_of_lt (h e (by omega))

theorem W_fd : ∀ n A, A < 2 ^ (48 * n) → A = W (fd A) n
  | 0, A, h => by simpa [W] using h
  | n + 1, A, h => by
    have ih := W_fd n (A % 2 ^ (48 * n)) (Nat.mod_lt _ (Nat.two_pow_pos _))
    have c : ∀ m ≤ n, W (fd (A % 2 ^ (48 * n))) m = W (fd A) m := by
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m im =>
        intro hm
        rw [W, W, im (by omega)]
        congr 2
        unfold fd
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
        have : 48 * n = 48 * m + (48 + 48 * (n - m - 1)) := by omega
        rw [this, pow_add, Nat.mod_mul_right_div_self, pow_add, Nat.mod_mul_right_mod]
    rw [c n le_rfl] at ih
    rw [W, ← ih]
    have : fd A n = A / 2 ^ (48 * n) := by
      unfold fd
      rw [Nat.shiftRight_eq_div_pow]
      refine Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ?_)
      rw [← pow_add]; exact lt_of_lt_of_eq h (by congr 1)
    rw [this, Nat.mul_comm (A / _)]
    exact (Nat.mod_add_div _ _).symm

theorem W_add (a b : ℕ → ℕ) : ∀ n, W a n + W b n = W (fun k => a k + b k) n
  | 0 => rfl
  | n + 1 => by simp only [W]; rw [← W_add a b n]; ring

theorem W_congr {a b : ℕ → ℕ} : ∀ {n}, (∀ k < n, a k = b k) → W a n = W b n
  | 0, _ => rfl
  | n + 1, h => by rw [W, W, W_congr fun k hk => h k (by omega), h n (by omega)]

theorem fd_land (a b e : ℕ) : fd (a &&& b) e = fd a e &&& fd b e := by
  unfold fd
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_and]
  by_cases h : i < 48 <;> simp [h]

theorem fd_lor (a b e : ℕ) : fd (a ||| b) e = fd a e ||| fd b e := by
  unfold fd
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_or]
  by_cases h : i < 48 <;> simp [h]

theorem Me_fd : ∀ e < 55, fd Me e = 2 ^ 24 - 1 := by decide +kernel
theorem Me_lt : Me < 2 ^ (48 * 55) := by decide +kernel
theorem Gd_eq : Gd = W (fun _ => 2 ^ 24) 55 := by decide +kernel
theorem Gd_fd : ∀ e < 55, fd Gd e = 2 ^ 24 := by decide +kernel

theorem wl_lt (w a : ℕ) : wl w a < 2 ^ 24 := Nat.mod_lt _ (Nat.two_pow_pos _)
theorem wu_lt (w a : ℕ) : wu w a < 2 ^ 24 := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem hL_eq (w : ℕ) : hL w = W (wl w) 55 := by
  have h : hL w < 2 ^ (48 * 55) := lt_of_le_of_lt (Nat.and_le_right) Me_lt
  rw [W_fd 55 _ h]
  refine W_congr fun e he => ?_
  show fd (w &&& Me) e = _
  rw [fd_land, Me_fd e he, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num))

theorem hU_eq (w : ℕ) : hU w = W (wu w) 55 := by
  have h : hU w < 2 ^ (48 * 55) := lt_of_le_of_lt (Nat.and_le_right) Me_lt
  rw [W_fd 55 _ h]
  refine W_congr fun e he => ?_
  show fd ((w >>> 24) &&& Me) e = _
  rw [fd_land, Me_fd e he, Nat.and_two_pow_sub_one_eq_mod]
  unfold fd wu
  rw [← Nat.shiftRight_add, Nat.add_comm 24]
  exact Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num))

/-! ## The comparison of words -/

theorem ge_sound {α β : ℕ → ℕ} (hα : ∀ e < 55, α e < 2 ^ 24) (hβ : ∀ e < 55, β e < 2 ^ 24) {x : ℕ} (h : ge (W α 55) (W β 55) x = true) :
    ∀ e < 55, fd x e = 0 → β e ≤ α e := by
  intro e he hx
  have h1 : ((W α 55 + Gd - W β 55) &&& Gd) ||| x = Gd := Nat.eq_of_beq_eq_true h
  have h2 : W α 55 + Gd - W β 55 = W (fun k => α k + 2 ^ 24 - β k) 55 := by
    rw [Gd_eq, W_add, Nat.sub_eq_iff_eq_add, W_add]
    · exact W_congr fun k hk => by have := hβ k hk; omega
    · have : W (fun k => α k + 2 ^ 24) 55 = W (fun k => (α k + 2 ^ 24 - β k) + β k) 55 := W_congr fun k hk => by have := hβ k hk; omega
      rw [this, ← W_add (fun k => α k + 2 ^ 24 - β k) β]; exact Nat.le_add_left _ _
  have h3 := congrArg (fun z => fd z e) h1
  rw [fd_lor, fd_land, hx, Gd_fd e he, h2, Nat.or_zero, fd_W (fun a ha => by have := hα a ha; omega) e he] at h3
  have h4 : 2 ^ 24 ≤ α e + 2 ^ 24 - β e := le_of_eq_of_le h3.symm Nat.and_le_left
  have := hβ e he
  omega

theorem mark_fd : ∀ e < 55, ∀ a < 55, a ≠ e → fd (Nat.shiftLeft 0x1000000 (Nat.mul 48 e)) a = 0 := by decide +kernel
theorem zero_fd (a : ℕ) : fd 0 a = 0 := by unfold fd; rw [Nat.zero_shiftRight, Nat.zero_mod]

theorem geL {w x m : ℕ} (h : ge (hL w) (hL x) m = true) : ∀ e < 55, fd m e = 0 → wl x e ≤ wl w e := by
  rw [hL_eq, hL_eq] at h; exact ge_sound (fun e _ => wl_lt w e) (fun e _ => wl_lt x e) h
theorem geU {w x m : ℕ} (h : ge (hU w) (hU x) m = true) : ∀ e < 55, fd m e = 0 → wu x e ≤ wu w e := by
  rw [hU_eq, hU_eq] at h; exact ge_sound (fun e _ => wu_lt w e) (fun e _ => wu_lt x e) h

variable {P : Conf → Prop}

theorem join_sound {e w x y : ℕ} (he : e < 55) (h : joinOk e w x y = true) (hx : CovW P x) (hy : CovW P y) : CovW P w := by
  unfold joinOk at h
  simp only [an_iff] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have h0' : wu x e + wl y e ≤ 2 ^ 24 := Nat.le_of_ble_eq_true h0
  have g1 := fun a ha => geL h1 a ha (zero_fd a)
  have g2 := fun a ha hne => geU h2 a ha (mark_fd e he a ha hne)
  have g3 := fun a ha hne => geL h3 a ha (mark_fd e he a ha hne)
  have g4 := fun a ha => geU h4 a ha (zero_fd a)
  exact Cov.join hx hy e (by omega) g1 (fun a ha => Nat.sub_le_sub_left (g4 a ha) _) g3 (fun a ha hne => Nat.sub_le_sub_left (g2 a ha hne) _)

/-- the digits of `p` move the pairs as a permutation of the points -/
def PermOk (p : ℕ) : Prop := ∃ σ : Equiv.Perm (Fin 11), ∀ i j : Fin 11, i < j → (p >>> (8 * Box.pr i j)) % 256 = pr' (σ i) (σ j)

/-- the test of a table of pairs with the permutation `q` (11 digits with 4 bits) -/
def permChk (p q : ℕ) : Bool :=
  decide (∀ i : ℕ, i < 11 → (q >>> (4 * i)) % 16 < 11) && (decide (∀ i : ℕ, i < 11 → ∀ j : ℕ, j < 11 → (q >>> (4 * i)) % 16 = (q >>> (4 * j)) % 16 → i = j) &&
    decide (∀ i : ℕ, i < 11 → ∀ j : ℕ, j < 11 → i < j → (p >>> (8 * Box.pr i j)) % 256 = pr' ((q >>> (4 * i)) % 16) ((q >>> (4 * j)) % 16)))

theorem permOk_of {p q : ℕ} (h : permChk p q = true) : PermOk p := by
  unfold permChk at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have inj : Function.Injective fun i : Fin 11 => (⟨(q >>> (4 * (i : ℕ))) % 16, h1 i i.isLt⟩ : Fin 11) := fun i j e =>
    Fin.ext (h2 i i.isLt j j.isLt (Fin.mk.inj_iff.1 e))
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), fun i j hij => h3 i i.isLt j j.isLt hij⟩

theorem permOk_idp : PermOk idp := permOk_of (q := 0xa9876543210) (by decide +kernel)

theorem permOk_all : ∀ {ps qs : List ℕ}, (List.zipWith permChk ps qs).all id = true → ps.length = qs.length → ∀ p ∈ ps, PermOk p
  | [], _, _, _, p, hp => absurd hp List.not_mem_nil
  | _ :: _, [], _, h, _, _ => absurd h (by simp)
  | p :: ps, q :: qs, h, hl, r, hr => by
    rw [List.zipWith_cons_cons, List.all_cons, Bool.and_eq_true] at h
    rcases List.mem_cons.1 hr with rfl | hr
    · exact permOk_of h.1
    · exact permOk_all h.2 (by simpa using hl) r hr

theorem move_sound (hP : Inv P) {p w x : ℕ} (hp : PermOk p) (h : moveOk p w x 55 = true) (hx : CovW P x) : CovW P w := by
  have h1 : ∀ n, moveOk p w x n = true → ∀ a < n, fd x a = fd w ((p >>> (8 * a)) % 256) := by
    intro n
    induction n with
    | zero => exact fun _ a ha => absurd ha (Nat.not_lt_zero a)
    | succ n ih =>
      intro h a ha
      have h' : an (Nat.beq (fd x n) (fd w ((p >>> (8 * n)) % 256))) (moveOk p w x n) = true := h
      rw [an_iff] at h'
      rcases Nat.lt_succ_iff_lt_or_eq.1 ha with g | rfl
      · exact ih h'.2 a g
      · exact Nat.eq_of_beq_eq_true h'.1
  have f1 : ∀ z a, wl z a = fd z a % 2 ^ 24 := fun z a => (Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num))).symm
  have f2 : ∀ z a, wu z a = fd z a / 2 ^ 24 := fun z a => by
    unfold wu fd
    rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 24, show (2 : ℕ) ^ 48 = 2 ^ 24 * 2 ^ 24 by norm_num, Nat.mod_mul_right_div_self]
  have pr_lt : ∀ i j : Fin 11, i < j → Box.pr i j < 55 := by decide
  obtain ⟨σ, hσ⟩ := hp
  refine Cov.perm hP hx σ fun i j hij => ?_
  have e := h1 55 h (Box.pr i j) (pr_lt i j hij)
  rw [hσ i j hij] at e
  rw [f1 x, f1 w]
  rw [f2 x, f2 w, e]
  exact ⟨le_rfl, le_rfl⟩

/-! ## The graph -/

theorem nth_ok : ∀ {l : List ℕ} {k : ℕ}, (∀ p ∈ l, PermOk p) → PermOk (nth l k)
  | [], _, _ => permOk_idp
  | x :: _, 0, h => h x List.mem_cons_self
  | _ :: l, k + 1, h => nth_ok (l := l) (k := k) fun p hp => h p (List.mem_cons_of_mem _ hp)

theorem step_sound (hP : Inv P) {T : Tr} {ps : List ℕ} (hps : ∀ p ∈ ps, PermOk p) {k c : ℕ} (h : step T ps k c = true) (ih : ∀ m < k, CovW P (T.get m)) :
    CovW P (T.get k) := by
  unfold step at h
  rw [an_iff] at h
  obtain ⟨h1, h2⟩ := h
  rw [Nat.blt_eq] at h1
  cases hc : Nat.blt (Nat.mod c 64) 55
  · rw [hc] at h2
    change moveOk _ _ _ _ = true at h2
    exact move_sound hP (nth_ok hps) h2 (ih _ h1)
  · rw [hc] at h2
    change an _ _ = true at h2
    rw [an_iff, Nat.blt_eq] at h2
    exact join_sound (by rw [Nat.blt_eq] at hc; exact hc) h2.2 (ih _ h1) (ih _ h2.1)

theorem run_sound (hP : Inv P) {T : Tr} {ps : List ℕ} (hps : ∀ p ∈ ps, PermOk p) : ∀ {cs : List ℕ} {k : ℕ}, run T ps cs k = true →
    (∀ m < k, CovW P (T.get m)) → ∀ m < k + cs.length, CovW P (T.get m)
  | [], k, _, ih => by simpa using ih
  | c :: cs, k, h, ih => by
    have h' : an (step T ps k c) (run T ps cs (k + 1)) = true := h
    rw [an_iff] at h'
    have h1 := step_sound hP hps h'.1 ih
    have := run_sound hP hps (cs := cs) (k := k + 1) h'.2 fun m hm => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with g | rfl
      · exact ih m g
      · exact h1
    rw [List.length_cons]
    intro m hm; exact this m (by omega)

theorem sub_sound {r w : ℕ} (h : an (ge (hL r) (hL w) 0) (ge (hU r) (hU w) 0) = true) (hw : CovW P w) : CovW P r := by
  rw [an_iff] at h
  exact Cov.mono hw (fun a ha => geL h.1 a ha (zero_fd a)) fun a ha => Nat.sub_le_sub_left (geU h.2 a ha (zero_fd a)) _

theorem goals_sound {T : Tr} {n : ℕ} (hT : ∀ m < n, CovW P (T.get m)) : ∀ {rs ns : List ℕ}, goals T rs ns = true → (∀ m ∈ ns, m < n) → ∀ r ∈ rs, CovW P r
  | [], _, _, _, r, hr => absurd hr List.not_mem_nil
  | _ :: _, [], h, _, _, _ => absurd h Bool.false_ne_true
  | r :: rs, m :: ns, h, hn, s, hs => by
    have h' : an (an (ge (hL r) (hL (T.get m)) 0) (ge (hU r) (hU (T.get m)) 0)) (goals T rs ns) = true := h
    rw [an_iff] at h'
    rcases List.mem_cons.1 hs with rfl | hs
    · exact sub_sound h'.1 (hT m (hn m List.mem_cons_self))
    · exact goals_sound hT h'.2 (fun m hm => hn m (List.mem_cons_of_mem _ hm)) s hs

theorem goals_roots {T : Tr} {n : ℕ} (hT : ∀ m < n, CovW P (T.get m)) {rs ns : List ℕ} (h : goals T (rootWs rs) ns = true) (hn : ∀ m ∈ ns, m < n) :
    ∀ r ∈ rs, CovW P (rootW r) := by
  have e : ∀ rs : List ℕ, rootWs rs = rs.map rootW := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih => rw [List.map_cons, ← ih]; rfl
  rw [e] at h
  intro r hr
  exact goals_sound hT h hn _ (List.mem_map_of_mem hr)

theorem dg_eq (x s : ℕ) : Box.dg 24 x s = (x >>> s) % 2 ^ 24 := by
  have : Box.bits 24 = 2 ^ 24 - 1 := by decide +kernel
  show (x >>> s) &&& Box.bits 24 = _
  rw [this, Nat.and_two_pow_sub_one_eq_mod]

/-- the box of a certificate -/
theorem src_sound {w b : ℕ} (h1 : hL w + hU b = hL b) (h2 : hU w + (hL b + hU b) = Gd) (h : Cov P (bLo b) (bHi b)) : CovW P w := by
  rw [hL_eq, hU_eq, hL_eq, W_add] at h1
  rw [hU_eq, hL_eq, hU_eq, W_add, W_add, Gd_eq] at h2
  have lt := fun a => wl_lt w a; have ut := fun a => wu_lt w a
  have lt' := fun a => wl_lt b a; have ut' := fun a => wu_lt b a
  have g1 : ∀ a < 55, wl w a + wu b a = wl b a := fun a ha => by
    have := congrArg (fun z => fd z a) h1
    rwa [fd_W (fun a _ => by have := lt a; have := ut' a; omega) a ha, fd_W (fun a _ => by have := lt' a; omega) a ha] at this
  have g2 : ∀ a < 55, wu w a + (wl b a + wu b a) = 2 ^ 24 := fun a ha => by
    have := congrArg (fun z => fd z a) h2
    rwa [fd_W (fun a _ => by have := ut a; have := lt' a; have := ut' a; omega) a ha, fd_W (fun a _ => by norm_num) a ha] at this
  refine Cov.mono h (fun a ha => ?_) fun a ha => ?_
  · have : bLo b a = wl b a - wu b a := by unfold bLo; rw [dg_eq, dg_eq]; rfl
    rw [this]; have := g1 a ha; omega
  · have : bHi b a = wl b a + wu b a := by unfold bHi; rw [dg_eq, dg_eq]; rfl
    rw [this]; have := g2 a ha; omega

theorem srcs_sound {T : Tr} : ∀ {bs : List ℕ} {k : ℕ}, srcs T bs k = true → (∀ b ∈ bs, Cov P (bLo b) (bHi b)) → ∀ m, k ≤ m → m < k + bs.length → CovW P (T.get m)
  | [], k, _, _, m, h1, h2 => absurd h2 (by simpa using h1)
  | b :: bs, k, h, hb, m, h1, h2 => by
    have h' : an (an (Nat.beq (hL (T.get k) + hU b) (hL b)) (Nat.beq (hU (T.get k) + (hL b + hU b)) Gd)) (srcs T bs (k + 1)) = true := h
    rw [an_iff, an_iff] at h'
    rw [List.length_cons] at h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | g
    · exact src_sound (Nat.eq_of_beq_eq_true h'.1.1) (Nat.eq_of_beq_eq_true h'.1.2) (hb b List.mem_cons_self)
    · exact srcs_sound h'.2 (fun b hb' => hb b (List.mem_cons_of_mem _ hb')) m g (by omega)

end HE.N11.Dag
