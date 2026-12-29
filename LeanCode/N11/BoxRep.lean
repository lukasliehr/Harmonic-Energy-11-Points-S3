import CAP.Wsos.Squares
import CAP.Wsos.Layout
import N11.BoxKernel
import N11.Rooted

/-!
# Numbers that denote real functions of the box variables

`Den P n B d f`: the number `n` stands (modulo `2 ^ Mb P`) for a polynomial with integer coefficients, of total degree at most `d`, the sum of the absolute
values of whose coefficients is at most `B`, and whose value at the real point `x` is `f x`. Sums, products, shifts and reductions of numbers give such numbers.
`land_list`: masked digits. `small_spec`: what the test `small` proves.
-/

namespace HE.N11.Box

open CAP CAP.Wsos MvPolynomial Finset

/-- the layout of a triple: total degree 4, 61 slots of 192 bits -/
def PT : Params := { W := 192, k1 := 11, k2 := 15, slots := 61, D := 4, d := 2, m := 0, q := 0, rb := 0, wG := 0, wP := 0, w0 := 0, wN := 0, aP := 0, aF := 0 }
/-- the layout of a pair: total degree 6, 169 slots of 256 bits -/
def PN : Params := { W := 256, k1 := 22, k2 := 28, slots := 169, D := 6, d := 3, m := 0, q := 0, rb := 0, wG := 0, wP := 0, w0 := 0, wN := 0, aP := 0, aF := 0 }

/-- the value of a polynomial at a real point -/
noncomputable def rv (x : Fin 3 → ℝ) : Poly →+* ℝ := eval₂Hom (Int.castRingHom ℝ) x

theorem rv_C (x : Fin 3 → ℝ) (c : ℤ) : rv x (C c) = c := by simp [rv]
theorem rv_X (x : Fin 3 → ℝ) (i : Fin 3) : rv x (X i) = x i := by simp [rv]

/-- the number `n` denotes the real function `f` -/
def Den (P : Params) (n B d : ℕ) (f : (Fin 3 → ℝ) → ℝ) : Prop := ∃ F : Poly, Rep P n F ∧ Bd F B d ∧ ∀ x, rv x F = f x

/-- `2 ^ M` -/
theorem mod_bits (P : Params) : Mod P (2 ^ Mb P) (bits (Mb P)) := ⟨rfl, by show 1 <<< Mb P - 1 = _; rw [Nat.one_shiftLeft]⟩

theorem bits_eq (n : ℕ) : bits n = 2 ^ n - 1 := by show 1 <<< n - 1 = _; rw [Nat.one_shiftLeft]
theorem bits_mask (n : ℕ) : bits n = mask n := by rw [bits_eq, mask_eq]

namespace Den

variable {P : Params} {n n' B B' d d' : ℕ} {f f' : (Fin 3 → ℝ) → ℝ}

theorem mono (h : Den P n B d f) (hB : B ≤ B') (hd : d ≤ d') : Den P n B' d' f := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨F, h1, h2.mono hB hd, h3⟩

theorem congr (h : Den P n B d f) (hf : ∀ x, f x = f' x) : Den P n B d f' := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨F, h1, h2, fun x => (h3 x).trans (hf x)⟩

theorem add (h : Den P n B d f) (h' : Den P n' B' d f') : Den P (Nat.add n n') (B + B') d (fun x => f x + f' x) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨F', h1', h2', h3'⟩ := h'
  exact ⟨F + F', h1.add h1', h2.add h2', fun x => by rw [map_add, h3, h3']⟩

theorem mul (h : Den P n B d f) (h' : Den P n' B' d' f') : Den P (Nat.mul n n') (B * B') (d + d') (fun x => f x * f' x) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨F', h1', h2', h3'⟩ := h'
  exact ⟨F * F', h1.mul h1', h2.mul h2', fun x => by rw [map_mul, h3, h3']⟩

theorem const (c : ℕ) : Den P c c 0 (fun _ => (c : ℝ)) :=
  ⟨C (c : ℤ), Rep.natCast c, Bd.natCast c, fun x => by rw [rv_C]; simp⟩

theorem shl (h : Den P n B d f) (s : ℕ) : Den P (Nat.shiftLeft n s) (2 ^ s * B) d (fun x => 2 ^ s * f x) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨C ((2 : ℤ) ^ s) * F, h1.shiftLeft s, ?_, fun x => ?_⟩
  · have := Bd.smul (2 ^ s) h2
    simpa using this
  · rw [map_mul, rv_C, h3]; push_cast; rfl

theorem land (h : Den P n B d f) : Den P (Nat.land n (bits (Mb P))) B d f := by
  obtain ⟨F, h1, h2, h3⟩ := h
  exact ⟨F, h1.land (mod_bits P), h2, h3⟩

theorem neg (h : Den P n B d f) (hn : n ≤ 2 ^ Mb P) : Den P (Nat.sub (2 ^ Mb P) n) B d (fun x => - f x) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨-F, ?_, h2.neg, fun x => by rw [map_neg, h3]⟩
  unfold Rep at *
  show ((2 ^ Mb P - n : ℕ) : ℤ) ≡ _ [ZMOD _]
  rw [Nat.cast_sub hn, map_neg]
  push_cast
  have h0 : ((2 : ℤ) ^ Mb P) ≡ 0 [ZMOD (2 : ℤ) ^ Mb P] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  simpa using h0.sub h1

/-- `2 ^ M` may be added -/
theorem addM (h : Den P n B d f) : Den P (Nat.add n (2 ^ Mb P)) B d f := by
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨F, ?_, h2, h3⟩
  unfold Rep at *
  show ((n + 2 ^ Mb P : ℕ) : ℤ) ≡ _ [ZMOD _]
  push_cast
  have h0 : ((2 : ℤ) ^ Mb P) ≡ 0 [ZMOD (2 : ℤ) ^ Mb P] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  simpa using h1.add h0

/-- subtraction: `n + 2 ^ M - n'` -/
theorem sub (h : Den P n B d f) (h' : Den P n' B' d f') (hn : n' ≤ n + 2 ^ Mb P) :
    Den P (Nat.sub (Nat.add n (2 ^ Mb P)) n') (B + B') d (fun x => f x - f' x) := by
  obtain ⟨F, h1, h2, h3⟩ := h
  obtain ⟨F', h1', h2', h3'⟩ := h'
  refine ⟨F - F', ?_, h2.sub h2', fun x => by rw [map_sub, h3, h3']⟩
  unfold Rep at *
  show ((n + 2 ^ Mb P - n' : ℕ) : ℤ) ≡ _ [ZMOD _]
  rw [Nat.cast_sub hn, map_sub]
  push_cast
  have h0 : ((2 : ℤ) ^ Mb P) ≡ 0 [ZMOD (2 : ℤ) ^ Mb P] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have h4 : ((n : ℤ) + 2 ^ Mb P) ≡ ev P F [ZMOD (2 : ℤ) ^ Mb P] := by simpa using h1.add h0
  exact h4.sub h1'

/-- subtraction with a reduction: the function `sb` of the kernel -/
theorem subL (h : Den P n B d f) (h' : Den P n' B' d f') :
    Den P (Nat.sub (Nat.add n (2 ^ Mb P)) (Nat.land n' (bits (Mb P)))) (B + B') d (fun x => f x - f' x) :=
  h.sub h'.land (by
    have : n' &&& bits (Mb P) ≤ bits (Mb P) := Nat.and_le_right
    have h2 : bits (Mb P) ≤ 2 ^ Mb P := by rw [bits_eq]; exact Nat.sub_le _ _
    show n' &&& bits (Mb P) ≤ _
    omega)

end Den

/-! ## Monomials and their places -/

/-- the exponents of a monomial and the bit of its digit -/
def sl (P : Params) (e : ℕ × ℕ × ℕ) : ℕ := P.W * (e.1 + P.k1 * e.2.1 + P.k2 * e.2.2)
noncomputable def mp (e : ℕ × ℕ × ℕ) : Poly := X 0 ^ e.1 * X 1 ^ e.2.1 * X 2 ^ e.2.2
noncomputable def mr (x : Fin 3 → ℝ) (e : ℕ × ℕ × ℕ) : ℝ := x 0 ^ e.1 * x 1 ^ e.2.1 * x 2 ^ e.2.2
def dgr (e : ℕ × ℕ × ℕ) : ℕ := e.1 + e.2.1 + e.2.2

theorem ev_mp (P : Params) (e : ℕ × ℕ × ℕ) : ev P (mp e) = 2 ^ sl P e := by
  unfold mp sl
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, ev_X0, ev_X1, ev_X2, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1; ring

theorem rv_mp (x : Fin 3 → ℝ) (e : ℕ × ℕ × ℕ) : rv x (mp e) = mr x e := by
  unfold mp mr
  rw [map_mul, map_mul, map_pow, map_pow, map_pow, rv_X, rv_X, rv_X]

theorem bd_mp (e : ℕ × ℕ × ℕ) : Bd (mp e) 1 (dgr e) := by
  have h := (((Bd.X 0).pow e.1).mul ((Bd.X 1).pow e.2.1)).mul ((Bd.X 2).pow e.2.2)
  exact h.mono (by simp) (by simp [dgr])

theorem abs_mr_le {x : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ 1) (e : ℕ × ℕ × ℕ) : |mr x e| ≤ 1 := by
  unfold mr
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
  have h : ∀ i n, |x i| ^ n ≤ 1 := fun i n => pow_le_one₀ (abs_nonneg _) (hx i)
  have h0 := h 0 e.1; have h1 := h 1 e.2.1; have h2 := h 2 e.2.2
  have p0 : 0 ≤ |x 0| ^ e.1 := by positivity
  have p1 : 0 ≤ |x 1| ^ e.2.1 := by positivity
  have p2 : 0 ≤ |x 2| ^ e.2.2 := by positivity
  exact mul_le_one₀ (mul_le_one₀ h0 p1 h1) p2 h2

/-- the polynomial with the coefficients `g` at the monomials of `L` -/
noncomputable def lp (L : List (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ → ℤ) : Poly := (L.map fun e => C (g e) * mp e).sum

theorem ev_lp (P : Params) (g : ℕ × ℕ × ℕ → ℤ) : ∀ L : List (ℕ × ℕ × ℕ), ev P (lp L g) = (L.map fun e => g e * 2 ^ sl P e).sum
  | [] => by simp [lp]
  | e :: L => by
    have ih := ev_lp P g L
    unfold lp at *
    rw [List.map_cons, List.sum_cons, map_add, ih, List.map_cons, List.sum_cons, map_mul, ev_mp]
    rw [show ev P (C (g e)) = g e from eval_C _]

theorem rv_lp (x : Fin 3 → ℝ) (g : ℕ × ℕ × ℕ → ℤ) : ∀ L : List (ℕ × ℕ × ℕ), rv x (lp L g) = (L.map fun e => (g e : ℝ) * mr x e).sum
  | [] => by simp [lp]
  | e :: L => by
    have ih := rv_lp x g L
    unfold lp at *
    rw [List.map_cons, List.sum_cons, map_add, ih, List.map_cons, List.sum_cons, map_mul, rv_mp, rv_C]

theorem bd_lp {g : ℕ × ℕ × ℕ → ℤ} {G D : ℕ} (hg : ∀ e, |g e| ≤ (G : ℤ)) : ∀ L : List (ℕ × ℕ × ℕ), (∀ e ∈ L, dgr e ≤ D) → Bd (lp L g) (L.length * G) D
  | [], _ => by simpa [lp] using Bd.zero.mono (Nat.zero_le _) (Nat.zero_le _)
  | e :: L, h => by
    have ih := bd_lp hg L fun e' he' => h e' (List.mem_cons_of_mem _ he')
    unfold lp at *
    rw [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := ((Bd.C (hg e)).mul (bd_mp e)).mono (B' := G) (d' := D) (by simp) (by simpa using h e List.mem_cons_self)
    exact (h1.add ih).mono (by rw [Nat.succ_mul]; omega) le_rfl

theorem abs_rv_lp {x : Fin 3 → ℝ} (hx : ∀ i, |x i| ≤ 1) {g : ℕ × ℕ × ℕ → ℤ} {G : ℕ} (hg : ∀ e, |g e| ≤ (G : ℤ)) :
    ∀ L : List (ℕ × ℕ × ℕ), |rv x (lp L g)| ≤ L.length * G
  | [] => by simp [lp]
  | e :: L => by
    have ih := abs_rv_lp hx hg L
    unfold lp at *
    rw [List.map_cons, List.sum_cons, map_add, map_mul, rv_mp, rv_C, List.length_cons]
    have h1 : |(g e : ℝ) * mr x e| ≤ G := by
      rw [abs_mul]
      have h2 : |(g e : ℝ)| ≤ G := by exact_mod_cast hg e
      calc |(g e : ℝ)| * |mr x e| ≤ G * 1 := mul_le_mul h2 (abs_mr_le hx e) (abs_nonneg _) (Nat.cast_nonneg _)
        _ = G := mul_one _
    push_cast
    calc _ ≤ |(g e : ℝ) * mr x e| + _ := abs_add_le _ _
      _ ≤ (G : ℝ) + L.length * G := add_le_add h1 ih
      _ = _ := by ring

/-! ## Masked digits -/

/-- the digits of `w` bits at the places `Z` of a number, in a layout with slots of `W` bits -/
theorem land_pos {W w m : ℕ} (hw : w ≤ W) (Z : Finset ℕ) (hZ : ∀ p ∈ Z, p < m) (x : ℕ) :
    x &&& (mask w * ∑ p ∈ Z, 2 ^ (W * p)) = ∑ p ∈ Z, (slot W x p &&& mask w) * 2 ^ (W * p) := by
  classical
  have key : ∀ f : ℕ → ℕ, ∑ p ∈ Z, f p * 2 ^ (W * p) = packSum W m (fun p => if p ∈ Z then f p else 0) := by
    intro f
    unfold packSum
    simp only [ite_mul, zero_mul]
    rw [sum_ite_mem, inter_eq_right.mpr fun p hp => mem_range.mpr (hZ p hp)]
  have hm0 : mask w < 2 ^ W := by
    rw [mask_eq]
    exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (Nat.pow_le_pow_right (by norm_num) hw)
  have e1 : mask w * ∑ p ∈ Z, 2 ^ (W * p) = packSum W m (fun p => if p ∈ Z then mask w else 0) := by
    rw [mul_sum, ← key fun _ => mask w]
  have hA : ∀ j, j < m → (if j ∈ Z then mask w else 0) < 2 ^ W := fun j _ => by
    split_ifs
    · exact hm0
    · exact Nat.two_pow_pos _
  have hlt := packSum_lt W m _ hA
  rw [e1, and_mod_of_lt x _ _ hlt, key]
  nth_rewrite 1 [← packSum_slot W m _ (Nat.mod_lt x (Nat.two_pow_pos (W * m)))]
  rw [packSum_and W m _ _ (fun j _ => slot_lt _ _ _) hA]
  refine packSum_congr _ _ fun p hp => ?_
  rw [slot_mod W x m p hp]
  split_ifs
  · rfl
  · exact Nat.and_zero _

theorem slot_and_mask {W w : ℕ} (hw : w ≤ W) (x p : ℕ) : slot W x p &&& mask w = dg w x (W * p) := by
  show (x >>> (W * p) &&& mask W) &&& mask w = x >>> (W * p) &&& bits w
  rw [bits_mask, Nat.and_assoc]
  congr 1
  rw [Nat.and_comm, mask_eq, mask_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
  exact lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) (Nat.pow_le_pow_right (by norm_num) hw)

theorem ones_eq_sum : ∀ l : List ℕ, ones l = (l.map fun s => 2 ^ s).sum
  | [] => rfl
  | s :: l => by
    show 1 <<< s + ones l = _
    rw [ones_eq_sum l, Nat.one_shiftLeft, List.map_cons, List.sum_cons]

/-- the slot of a monomial -/
def ps (P : Params) (e : ℕ × ℕ × ℕ) : ℕ := e.1 + P.k1 * e.2.1 + P.k2 * e.2.2

theorem sl_eq (P : Params) (e : ℕ × ℕ × ℕ) : sl P e = P.W * ps P e := rfl

/-- a list of different monomials inside the layout -/
def okL (P : Params) (L : List (ℕ × ℕ × ℕ)) : Prop := (L.map (ps P)).Nodup ∧ (∀ e ∈ L, ps P e < P.slots) ∧ ∀ e ∈ L, dgr e ≤ P.D

instance (P : Params) (L : List (ℕ × ℕ × ℕ)) : Decidable (okL P L) := by unfold okL; infer_instance

theorem land_list {P : Params} {w : ℕ} (hw : w ≤ P.W) {L : List (ℕ × ℕ × ℕ)} (hL : okL P L) (x : ℕ) :
    x &&& (bits w * ones (L.map (sl P))) = (L.map fun e => dg w x (sl P e) * 2 ^ sl P e).sum := by
  classical
  have h := land_pos hw (L.map (ps P)).toFinset (m := P.slots) (fun p hp => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
    exact hL.2.1 e he) x
  rw [List.sum_toFinset _ hL.1, List.sum_toFinset _ hL.1, List.map_map, List.map_map] at h
  rw [bits_mask, ones_eq_sum, List.map_map]
  refine Eq.trans ?_ (h.trans ?_)
  · rfl
  · congr 1
    refine List.map_congr_left fun e _ => ?_
    show (slot P.W x (ps P e) &&& mask w) * 2 ^ (P.W * ps P e) = _
    rw [slot_and_mask hw]; rfl

theorem cast_sum_list (f : ℕ × ℕ × ℕ → ℕ) : ∀ L : List (ℕ × ℕ × ℕ), (((L.map f).sum : ℕ) : ℤ) = (L.map fun e => (f e : ℤ)).sum
  | [] => by simp
  | e :: L => by rw [List.map_cons, List.sum_cons, Nat.cast_add, cast_sum_list f L, List.map_cons, List.sum_cons]

theorem ones_cast {P : Params} (L : List (ℕ × ℕ × ℕ)) : ((ones (L.map (sl P)) : ℕ) : ℤ) = (L.map fun e => (2 : ℤ) ^ sl P e).sum := by
  rw [ones_eq_sum, List.map_map, show ((fun s => 2 ^ s) ∘ sl P) = fun e => 2 ^ sl P e from rfl, cast_sum_list]
  congr 1
  try exact List.map_congr_left fun e _ => by push_cast; rfl

theorem sum_sub_const (a : ℕ × ℕ × ℕ → ℤ) (u : ℕ × ℕ × ℕ → ℤ) (b : ℤ) :
    ∀ L : List (ℕ × ℕ × ℕ), (L.map fun e => (a e - b) * u e).sum = (L.map fun e => a e * u e).sum - b * (L.map u).sum
  | [] => by simp
  | e :: L => by
    simp only [List.map_cons, List.sum_cons]
    rw [sum_sub_const a u b L]; ring

theorem dg_lt (w x s : ℕ) : dg w x s < 2 ^ w := by
  show x >>> s &&& bits w < _
  rw [bits_eq, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- the signed digits of a number are at most `2 ^ (w - 1)` -/
theorem abs_dg_sub {w : ℕ} (hw : 1 ≤ w) (x s : ℕ) : |((dg w x s : ℕ) : ℤ) - ((2 ^ (w - 1) : ℕ) : ℤ)| ≤ ((2 ^ (w - 1) : ℕ) : ℤ) := by
  have h1 := dg_lt w x s
  rw [two_pow_pred hw] at h1
  have h2 : ((dg w x s : ℕ) : ℤ) < 2 * ((2 ^ (w - 1) : ℕ) : ℤ) := by exact_mod_cast h1
  have h3 : (0 : ℤ) ≤ ((dg w x s : ℕ) : ℤ) := Int.natCast_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-- **A column denotes a polynomial**, whatever the data are. -/
theorem col_den {P : Params} {w : ℕ} (hW : 0 < P.W) (hw1 : 1 ≤ w) (hw : w ≤ P.W) {L : List (ℕ × ℕ × ℕ)} (hL : okL P L) (y : ℕ)
    {D : ℕ} (hD : ∀ e ∈ L, dgr e ≤ D) (hM : 2 ^ (w - 1) * ones (L.map (sl P)) ≤ 2 ^ Mb P) :
    ∃ f, Den P (Nat.add (Nat.land y (Nat.mul (bits w) (ones (L.map (sl P))))) (Nat.sub (2 ^ Mb P) (Nat.mul (Nat.shiftLeft 1 (Nat.pred w)) (ones (L.map (sl P))))))
      (L.length * 2 ^ (w - 1)) D f := by
  refine ⟨fun x => rv x (lp L fun e => ((dg w y (sl P e) : ℕ) : ℤ) - ((2 ^ (w - 1) : ℕ) : ℤ)), lp L fun e => ((dg w y (sl P e) : ℕ) : ℤ) - ((2 ^ (w - 1) : ℕ) : ℤ),
    ?_, bd_lp (fun e => abs_dg_sub hw1 _ _) L hD, fun _ => rfl⟩
  have e2 : Nat.shiftLeft 1 (Nat.pred w) = 2 ^ (w - 1) := Nat.one_shiftLeft _
  rw [e2]
  unfold Rep
  show (((y &&& (bits w * ones (L.map (sl P)))) + (2 ^ Mb P - 2 ^ (w - 1) * ones (L.map (sl P))) : ℕ) : ℤ) ≡ _ [ZMOD _]
  rw [land_list hw hL, Nat.cast_add, Nat.cast_sub hM, ev_lp, cast_sum_list, sum_sub_const, Nat.cast_mul, ones_cast]
  push_cast
  have h0 : ((2 : ℤ) ^ Mb P) ≡ 0 [ZMOD (2 : ℤ) ^ Mb P] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have := ((Int.ModEq.refl ((L.map fun e => (dg w y (sl P e) : ℤ) * 2 ^ sl P e).sum)).add (h0.sub (Int.ModEq.refl (2 ^ (w - 1) * (L.map fun e => (2 : ℤ) ^ sl P e).sum))))
  simpa [sub_eq_add_neg] using this

/-- **The meaning of the test `small`.** The coefficients at the monomials `p` are read off, those at `m` are between `-2^k` and `2^k`, all others are zero. -/
theorem small_den {P : Params} (hP : LayoutInj P.D P.k1 P.k2) (h1 : 1 ≤ P.k1) (h2 : P.k1 ≤ P.k2) (h3 : P.k2 * P.D < P.slots) (hW : 1 ≤ P.W)
    {p m : List (ℕ × ℕ × ℕ)} (hp : okL P p) (hm : okL P m) {k w : ℕ} (hw1 : 1 ≤ w) (hw : w ≤ P.W) (hk : k + 1 ≤ P.W) {n B : ℕ} {f : (Fin 3 → ℝ) → ℝ} (hn : Den P n B P.D f) {e : ℕ}
    (he : e = Nat.land (n + (2 ^ (w - 1) * ones (p.map (sl P)) + 2 ^ k * ones (m.map (sl P)))) (bits (Mb P)))
    (hs : (e &&& (bits w * ones (p.map (sl P)))) + (e &&& (bits (k + 1) * ones (m.map (sl P)))) = e)
    (hB : B + p.length * 2 ^ (w - 1) + m.length * 2 ^ k < 2 ^ (P.W - 1)) :
    ∀ x, (∀ i, |x i| ≤ 1) → |f x - (p.map fun q => (((dg w e (sl P q) : ℕ) : ℝ) - 2 ^ (w - 1)) * mr x q).sum| ≤ m.length * 2 ^ k := by
  obtain ⟨F, r1, r2, r3⟩ := hn
  set g1 : ℕ × ℕ × ℕ → ℤ := fun q => ((dg w e (sl P q) : ℕ) : ℤ) - ((2 ^ (w - 1) : ℕ) : ℤ) with hg1
  set g2 : ℕ × ℕ × ℕ → ℤ := fun q => ((dg (k + 1) e (sl P q) : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) with hg2
  have b1 : ∀ q, |g1 q| ≤ ((2 ^ (w - 1) : ℕ) : ℤ) := fun q => abs_dg_sub hw1 e (sl P q)
  have b2 : ∀ q, |g2 q| ≤ ((2 ^ k : ℕ) : ℤ) := fun q => abs_dg_sub (w := k + 1) (by omega) e (sl P q)
  have hF : F - (lp p g1 + lp m g2) = 0 := by
    refine kron_zero P hP h1 h2 h3 hW (B := B + (p.length * 2 ^ (w - 1) + m.length * 2 ^ k)) (r2.sub ((bd_lp b1 p hp.2.2).add (bd_lp b2 m hm.2.2))) (by omega) ?_
    have c1 : ((e : ℕ) : ℤ) ≡ ev P F + ((2 : ℤ) ^ (w - 1) * (p.map fun q => (2 : ℤ) ^ sl P q).sum + 2 ^ k * (m.map fun q => (2 : ℤ) ^ sl P q).sum) [ZMOD (2 : ℤ) ^ Mb P] := by
      have : ((e : ℕ) : ℤ) ≡ ((n + (2 ^ (w - 1) * ones (p.map (sl P)) + 2 ^ k * ones (m.map (sl P))) : ℕ) : ℤ) [ZMOD (2 : ℤ) ^ Mb P] := by
        rw [he]
        show (((n + (2 ^ (w - 1) * ones (p.map (sl P)) + 2 ^ k * ones (m.map (sl P)))) &&& bits (Mb P) : ℕ) : ℤ) ≡ _ [ZMOD _]
        rw [bits_eq, Nat.and_two_pow_sub_one_eq_mod, Int.natCast_mod]
        push_cast
        exact Int.mod_modEq _ _
      refine this.trans ?_
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, ones_cast, ones_cast]
      push_cast
      exact r1.add_right _
    have c2 : ((e : ℕ) : ℤ) = (p.map fun q => ((dg w e (sl P q) : ℕ) : ℤ) * 2 ^ sl P q).sum + (m.map fun q => ((dg (k + 1) e (sl P q) : ℕ) : ℤ) * 2 ^ sl P q).sum := by
      have hs' := hs
      rw [land_list hw hp, land_list hk hm] at hs'
      have hs2 : (((p.map fun q => dg w e (sl P q) * 2 ^ sl P q).sum + (m.map fun q => dg (k + 1) e (sl P q) * 2 ^ sl P q).sum : ℕ) : ℤ) = (e : ℤ) := by rw [hs']
      rw [Nat.cast_add, cast_sum_list, cast_sum_list] at hs2
      rw [← hs2]
      push_cast
      rfl
    rw [map_sub, map_add, ev_lp, ev_lp, hg1, hg2]
    simp only
    rw [sum_sub_const, sum_sub_const]
    have c3 := (Int.modEq_iff_dvd.mp c1)
    refine Int.modEq_zero_iff_dvd.mpr ?_
    rw [c2] at c3
    convert c3 using 1
    push_cast
    ring
  intro x hx
  have hF' : F = lp p g1 + lp m g2 := sub_eq_zero.mp hF
  have e1 : f x = rv x (lp p g1) + rv x (lp m g2) := by rw [← r3 x, hF', map_add]
  rw [e1, rv_lp x g1]
  have e3 : (p.map fun q => (g1 q : ℝ) * mr x q).sum = (p.map fun q => (((dg w e (sl P q) : ℕ) : ℝ) - 2 ^ (w - 1)) * mr x q).sum := by
    congr 1
    exact List.map_congr_left fun q _ => by rw [hg1]; push_cast; rfl
  rw [e3, add_sub_cancel_left]
  have := abs_rv_lp hx b2 m
  simpa using this
