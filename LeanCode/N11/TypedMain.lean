import N11.TypedForm
import N11.Upper

/-!
# Typed three-point certificates: the bound

`cleared_ev`: the polynomial `cleared` is the function `Gf` of the typed bound times a positive factor. `pat_bound`: the test of a pattern bounds `Gf`.
`typed_false`: a certificate that passes all tests excludes a minimizer with these classes and types.
-/

namespace HE.N11.Ty

open HE HE.N11 HE.N11.Cover Finset

variable {p : Fin 3 → ℝ}

theorem er_nn (n : ℕ) : er p (nn n) = n := by rw [nn, er_cst]; rfl
theorem er_sqr (a : Ex) : er p (sqr a) = er p a ^ 2 := by rw [sqr, er_mul, sq]
/-- the value of a polynomial in one variable -/
noncomputable def P1.v (q : P1) (X : ℝ) : ℝ := prr q.w q.n q.h X
theorem er_ex (q : P1) (v : ℕ) : er p (q.ex v) = q.v (p (vi v)) := by rw [P1.ex, er_p1]; rfl
theorem er_w (C : Cert) (v d : ℕ) : er p (C.w v d) = (C.t d).c + (C.t d).r * p (vi v) := by rw [Cert.w, er_add, er_mul, er_cst, er_var, er_nn]

theorem er_pair {C : Cert} {N : ℕ} (hN : ∀ l ∈ C.ker, ∀ a ∈ l, a.hs.length ≤ N) (v d c : ℕ) (x : Ex) :
    er p (C.pair v d c x) = C.cm * (C.D ^ 2 - er p x ^ 2) * ((C.u d).v (p (vi v)) + (C.u (C.t d).rev).v (p (vi v)))
      - C.cb * (C.Sr N d d (er p x) (er p x) C.D (p (vi v)) (p (vi v)) + C.Sr N (C.t d).rev (C.t d).rev (er p x) (er p x) C.D (p (vi v)) (p (vi v))) + C.cs * (C.s d c).v (p (vi v)) := by
  rw [Cert.pair]
  simp only [er_add, er_sub, er_mul, er_nn, er_sqr, er_ex, S_ev hN]
  rw [show Nat.mul C.D C.D = C.D * C.D from rfl]; push_cast; ring

theorem er_B (C : Cert) (v d : ℕ) (x y z : Ex) :
    er p (C.B v d x y z) = (C.D * er p z - er p x * er p y) * (C.u d).v (p (vi v)) * (((C.D : ℝ) - er p x) ^ 4 * (C.D - er p z) ^ 2) := by
  rw [Cert.B]
  simp only [er_sub, er_mul, er_nn, er_sqr, er_ex]
  ring

section conf

variable (C : Cert) (N : ℕ) (cl : Fin 11 → ℕ) (ty : Fin 11 → Fin 11 → ℕ) (x : Fin 11 → Fin 4 → ℝ)

/-- the parameter of the pair in the interval of its type -/
noncomputable def Xf (i j : Fin 11) : ℝ := (C.D * dt (x i) (x j) - (C.t (ty i j)).c) / (C.t (ty i j)).r
noncomputable def mf (i j : Fin 11) : ℝ := (C.u (ty i j)).v (Xf C ty x i j)
noncomputable def Sf (i j k : Fin 11) : ℝ := C.Sr N (ty i j) (ty i k) (C.D * dt (x i) (x j)) (C.D * dt (x i) (x k)) (C.D * dt (x j) (x k)) (Xf C ty x i j) (Xf C ty x i k)
noncomputable def shf (i j k : Fin 11) : ℝ := C.cs * (C.s (ty i j) (cl k)).v (Xf C ty x i j)

/-- the function of the bound for a triple of points -/
noncomputable def GG (i j k : Fin 11) : ℝ :=
  Gf C.D C.ca C.cb C.cm (fun i j => C.D * dt (x i) (x j)) (fun i j => C.D - C.D * dt (x i) (x j)) (mf C ty x) (Sf C N ty x) (shf C cl ty x) i j k

/-- the types fit to the configuration -/
structure Fits : Prop where
  rev : ∀ i j, i ≠ j → ty j i = (C.t (ty i j)).rev
  sym : ∀ i j, i ≠ j → (C.t (ty j i)).c = (C.t (ty i j)).c ∧ (C.t (ty j i)).r = (C.t (ty i j)).r
  a : ∀ i j, i ≠ j → (C.t (ty i j)).a = cl i
  b : ∀ i j, i ≠ j → (C.t (ty i j)).b = cl j
  pos : ∀ i j, i ≠ j → 0 < (C.t (ty i j)).r
  sh : ∀ i j, i ≠ j → ∀ c, C.s (ty j i) c = C.s (ty i j) c
  int : ∀ i j, i ≠ j → |C.D * dt (x i) (x j) - (C.t (ty i j)).c| ≤ (C.t (ty i j)).r

end conf

variable {C : Cert} {N : ℕ} {cl : Fin 11 → ℕ} {ty : Fin 11 → Fin 11 → ℕ} {x : Fin 11 → Fin 4 → ℝ}

theorem Xf_symm (h : Fits C cl ty x) {i j : Fin 11} (hij : i ≠ j) : Xf C ty x j i = Xf C ty x i j := by
  unfold Xf; rw [(h.sym i j hij).1, (h.sym i j hij).2, dt_comm]
theorem Xf_abs (h : Fits C cl ty x) {i j : Fin 11} (hij : i ≠ j) : |Xf C ty x i j| ≤ 1 := by
  have h1 : (0 : ℝ) < (C.t (ty i j)).r := by exact_mod_cast h.pos i j hij
  unfold Xf
  rw [abs_div, abs_of_pos h1, div_le_one h1]
  exact h.int i j hij
theorem Xf_mul (h : Fits C cl ty x) {i j : Fin 11} (hij : i ≠ j) : (C.t (ty i j)).c + (C.t (ty i j)).r * Xf C ty x i j = C.D * dt (x i) (x j) := by
  have h1 : (0 : ℝ) < (C.t (ty i j)).r := by exact_mod_cast h.pos i j hij
  unfold Xf; field_simp; ring

theorem Sf_symm (i j k : Fin 11) : Sf C N ty x i j k = Sf C N ty x i k j := by
  unfold Sf; rw [Sr_symm, dt_comm (x j) (x k)]

theorem shf_symm (h : Fits C cl ty x) {i j : Fin 11} (hij : i ≠ j) (k : Fin 11) : shf C cl ty x j i k = shf C cl ty x i j k := by
  unfold shf; rw [h.sh i j hij, Xf_symm h hij]

theorem GG_23 (h : Fits C cl ty x) {i j k : Fin 11} (hjk : j ≠ k) : GG C N cl ty x i k j = GG C N cl ty x i j k := by
  unfold GG Gf Pf
  rw [shf_symm h hjk, Sf_symm i k j]
  simp only [dt_comm (x k) (x j)]
  ring

theorem GG_12 (h : Fits C cl ty x) {i j k : Fin 11} (hij : i ≠ j) : GG C N cl ty x j i k = GG C N cl ty x i j k := by
  unfold GG Gf Pf
  rw [shf_symm h hij, Sf_symm k j i]
  simp only [dt_comm (x j) (x i)]
  ring

/-- the point of the cube for three points -/
noncomputable def pt (C : Cert) (ty : Fin 11 → Fin 11 → ℕ) (x : Fin 11 → Fin 4 → ℝ) (i j k : Fin 11) : Fin 3 → ℝ := ![Xf C ty x i j, Xf C ty x i k, Xf C ty x j k]

theorem s_pos (hx : IsMinimizer x) (hD : 0 < C.D) {i j : Fin 11} (hij : i ≠ j) : 0 < (C.D : ℝ) - C.D * dt (x i) (x j) := by
  have h1 := dt_lt_one hx.1 hx.2.1 hij
  have h2 : (0 : ℝ) < C.D := by exact_mod_cast hD
  nlinarith

theorem inner_out {q s t u I b1 b2 b3 b4 b5 b6 B1 B2 B3 B4 B5 B6 c a lam : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (hu : u ≠ 0) (hq : q = (s * (t * u)) ^ 2)
    (h1 : b1 * q = B1) (h2 : b2 * q = B2) (h3 : b3 * q = B3) (h4 : b4 * q = B4) (h5 : b5 * q = B5) (h6 : b6 * q = B6) :
    (I + 9 * c * (b1 + b2 + (b3 + b4) + (b5 + b6)) + a * (1 / s + 1 / t + 1 / u) - lam) * q =
      (I - lam) * q + (9 * c * (B1 + B2 + (B3 + B4) + (B5 + B6)) + a * (s * (t * u) ^ 2 + t * (s * u) ^ 2 + u * (s * t) ^ 2)) := by
  have e : (1 / s + 1 / t + 1 / u) * q = s * (t * u) ^ 2 + t * (s * u) ^ 2 + u * (s * t) ^ 2 := by rw [hq]; field_simp
  rw [← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← e]; ring

theorem bf_out {X m p r v q : ℝ} (hr : r ≠ 0) (hq : q = (p * (r * v)) ^ 2) : X * m * p ^ 2 / r ^ 2 * q = X * m * (p ^ 4 * v ^ 2) := by
  rw [hq]; field_simp

/-- **The polynomial of a pattern is the function of the bound times a positive factor.** -/
theorem cleared_ev (hN : ∀ l ∈ C.ker, ∀ a ∈ l, a.hs.length ≤ N) (hx : IsMinimizer x) (hD : 0 < C.D) (h : Fits C cl ty x) {i j k : Fin 11} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (lam : ℤ) :
    er (pt C ty x i j k) (C.cleared (ty i j) (ty i k) (ty j k) lam) = (GG C N cl ty x i j k - lam) *
      ((C.D - C.D * dt (x i) (x j)) * ((C.D - C.D * dt (x i) (x k)) * (C.D - C.D * dt (x j) (x k)))) ^ 2 := by
  have v0 : pt C ty x i j k (vi 0) = Xf C ty x i j := rfl
  have v1 : pt C ty x i j k (vi 1) = Xf C ty x i k := rfl
  have v2 : pt C ty x i j k (vi 2) = Xf C ty x j k := rfl
  have w0 : er (pt C ty x i j k) (C.w 0 (ty i j)) = C.D * dt (x i) (x j) := by rw [er_w, v0, Xf_mul h hij]
  have w1 : er (pt C ty x i j k) (C.w 1 (ty i k)) = C.D * dt (x i) (x k) := by rw [er_w, v1, Xf_mul h hik]
  have w2 : er (pt C ty x i j k) (C.w 2 (ty j k)) = C.D * dt (x j) (x k) := by rw [er_w, v2, Xf_mul h hjk]
  have r0 := h.rev i j hij
  have r1 := h.rev i k hik
  have r2 := h.rev j k hjk
  have s0 := (s_pos (C := C) hx hD hij).ne'
  have s1 := (s_pos (C := C) hx hD hik).ne'
  have s2 := (s_pos (C := C) hx hD hjk).ne'
  have d1 : ∀ i, (C.D : ℝ) * dt (x i) (x i) = C.D := fun i => by rw [dt_self hx.1, mul_one]
  unfold Cert.cleared
  simp only [er_add, er_sub, er_mul, er_sqr, er_nn, er_cst, Nat.mul_eq, Nat.cast_mul, Nat.cast_ofNat, er_pair hN, er_B, S_ev hN, w0, w1, w2, v0, v1, v2, ← r0, ← r1, ← r2, h.b i k hik, h.b i j hij, h.a i j hij]
  unfold GG Gf
  dsimp only
  rw [inner_out s0 s1 s2 rfl (B1 := (C.D * (C.D * dt (x j) (x k)) - C.D * dt (x i) (x j) * (C.D * dt (x i) (x k))) * mf C ty x i j * (((C.D : ℝ) - C.D * dt (x i) (x j)) ^ 4 * (C.D - C.D * dt (x j) (x k)) ^ 2))
    (B2 := (C.D * (C.D * dt (x j) (x k)) - C.D * dt (x i) (x k) * (C.D * dt (x i) (x j))) * mf C ty x i k * (((C.D : ℝ) - C.D * dt (x i) (x k)) ^ 4 * (C.D - C.D * dt (x j) (x k)) ^ 2))
    (B3 := (C.D * (C.D * dt (x i) (x k)) - C.D * dt (x i) (x j) * (C.D * dt (x j) (x k))) * mf C ty x j i * (((C.D : ℝ) - C.D * dt (x i) (x j)) ^ 4 * (C.D - C.D * dt (x i) (x k)) ^ 2))
    (B4 := (C.D * (C.D * dt (x i) (x k)) - C.D * dt (x j) (x k) * (C.D * dt (x i) (x j))) * mf C ty x j k * (((C.D : ℝ) - C.D * dt (x j) (x k)) ^ 4 * (C.D - C.D * dt (x i) (x k)) ^ 2))
    (B5 := (C.D * (C.D * dt (x i) (x j)) - C.D * dt (x i) (x k) * (C.D * dt (x j) (x k))) * mf C ty x k i * (((C.D : ℝ) - C.D * dt (x i) (x k)) ^ 4 * (C.D - C.D * dt (x i) (x j)) ^ 2))
    (B6 := (C.D * (C.D * dt (x i) (x j)) - C.D * dt (x j) (x k) * (C.D * dt (x i) (x k))) * mf C ty x k j * (((C.D : ℝ) - C.D * dt (x j) (x k)) ^ 4 * (C.D - C.D * dt (x i) (x j)) ^ 2))]
  · unfold Pf Sf shf mf
    simp only [dt_comm (x j) (x i), dt_comm (x k) (x i), dt_comm (x k) (x j), Xf_symm h hij, Xf_symm h hik, Xf_symm h hjk, d1]
    ring
  all_goals
    unfold Bf
    simp only [dt_comm (x j) (x i), dt_comm (x k) (x i), dt_comm (x k) (x j)]
  · exact bf_out s1 (by ring)
  · exact bf_out s0 (by ring)
  · exact bf_out s2 (by ring)
  · exact bf_out s0 (by ring)
  · exact bf_out s2 (by ring)
  · exact bf_out s1 (by ring)

/-- three points of the sphere have a nonnegative Gram determinant -/
theorem gram_det (hx : OnSphere x) (i j k : Fin 11) : 0 ≤ 1 + 2 * dt (x i) (x j) * dt (x i) (x k) * dt (x j) (x k) - dt (x i) (x j) ^ 2 - dt (x i) (x k) ^ 2 - dt (x j) (x k) ^ 2 := by
  obtain ⟨p, q, r, h⟩ := frame hx i
  have h1 := h j j; have h2 := h k k; have h3 := h j k
  rw [dt_self hx] at h1 h2
  have e : 1 + 2 * dt (x i) (x j) * dt (x i) (x k) * dt (x j) (x k) - dt (x i) (x j) ^ 2 - dt (x i) (x k) ^ 2 - dt (x j) (x k) ^ 2 =
      (p j * q k - q j * p k) ^ 2 + (p j * r k - r j * p k) ^ 2 + (q j * r k - r j * q k) ^ 2 := by
    have e1 : 1 + 2 * dt (x i) (x j) * dt (x i) (x k) * dt (x j) (x k) - dt (x i) (x j) ^ 2 - dt (x i) (x k) ^ 2 - dt (x j) (x k) ^ 2 =
      (1 - dt (x i) (x j) ^ 2) * (1 - dt (x i) (x k) ^ 2) - (dt (x j) (x k) - dt (x i) (x j) * dt (x i) (x k)) ^ 2 := by ring
    have a1 : 1 - dt (x i) (x j) ^ 2 = p j ^ 2 + q j ^ 2 + r j ^ 2 := by linear_combination h1
    have a2 : 1 - dt (x i) (x k) ^ 2 = p k ^ 2 + q k ^ 2 + r k ^ 2 := by linear_combination h2
    have a3 : dt (x j) (x k) - dt (x i) (x j) * dt (x i) (x k) = p j * p k + q j * q k + r j * r k := by linear_combination h3
    rw [e1, a1, a2, a3]; ring
  rw [e]; positivity

theorem squares_nonneg (hx : OnSphere x) (h : Fits C cl ty x) {P : Pat} {i j k : Fin 11} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h1 : P.d1 = ty i j) (h2 : P.d2 = ty i k) (h3 : P.d3 = ty j k) :
    0 ≤ er (pt C ty x i j k) (C.squares P) := by
  have v0 : pt C ty x i j k (vi 0) = Xf C ty x i j := rfl
  have v1 : pt C ty x i j k (vi 1) = Xf C ty x i k := rfl
  have v2 : pt C ty x i j k (vi 2) = Xf C ty x j k := rfl
  have w0 : er (pt C ty x i j k) (C.w 0 (ty i j)) = C.D * dt (x i) (x j) := by rw [er_w, v0, Xf_mul h hij]
  have w1 : er (pt C ty x i j k) (C.w 1 (ty i k)) = C.D * dt (x i) (x k) := by rw [er_w, v1, Xf_mul h hik]
  have w2 : er (pt C ty x i j k) (C.w 2 (ty j k)) = C.D * dt (x j) (x k) := by rw [er_w, v2, Xf_mul h hjk]
  have o : ∀ X : ℝ, |X| ≤ 1 → 0 ≤ 1 - X ^ 2 := fun X hX => by rw [← sq_abs]; nlinarith [abs_nonneg X]
  unfold Cert.squares one1 det
  simp only [er_add, er_sub, er_mul, er_sqr, er_nn, er_cst, er_var, h1, h2, h3, w0, w1, w2, v0, v1, v2, Int.cast_one]
  have g := gram_det hx i j k
  have hD : (0 : ℝ) ≤ C.D := Nat.cast_nonneg _
  have e : ((Nat.mul C.D (Nat.mul C.D C.D) : ℕ) : ℝ) + ((2 : ℕ) : ℝ) * (C.D * dt (x i) (x j) * (C.D * dt (x i) (x k) * (C.D * dt (x j) (x k)))) -
      C.D * ((C.D * dt (x i) (x j)) ^ 2 + (C.D * dt (x i) (x k)) ^ 2 + (C.D * dt (x j) (x k)) ^ 2) =
      (C.D : ℝ) ^ 3 * (1 + 2 * dt (x i) (x j) * dt (x i) (x k) * dt (x j) (x k) - dt (x i) (x j) ^ 2 - dt (x i) (x k) ^ 2 - dt (x j) (x k) ^ 2) := by
    rw [show Nat.mul C.D (Nat.mul C.D C.D) = C.D * (C.D * C.D) from rfl]; push_cast; ring
  rw [e]
  have a0 := o _ (Xf_abs h hij); have a1 := o _ (Xf_abs h hik); have a2 := o _ (Xf_abs h hjk)
  have b0 := er_sqs (x := pt C ty x i j k) P.m0 P.w0 P.h0
  have b1 := er_sqs (x := pt C ty x i j k) P.m1 P.w1 P.h1
  have b2 := er_sqs (x := pt C ty x i j k) P.m2 P.w2 P.h2
  have b3 := er_sqs (x := pt C ty x i j k) P.m3 P.w3 P.h3
  have b4 := er_sqs (x := pt C ty x i j k) P.m4 P.w4 P.h4
  positivity

/-- the least value of `D - w` in the interval of a type -/
def Cert.sm (C : Cert) (d : ℕ) : ℤ := C.D - (C.dt.getD d ⟨0, 0, 0, 0, 0⟩).c - (C.dt.getD d ⟨0, 0, 0, 0, 0⟩).r
/-- the constant `L` is small enough for the pattern, with the remainder `e` -/
def lamOk (C : Cert) (e : ℤ) (L : ℕ → ℕ → ℕ → ℤ) (P : Pat) : Bool :=
  decide (0 < C.sm P.d1) && decide (0 < C.sm P.d2) && decide (0 < C.sm P.d3) &&
    decide (L (C.dt.getD P.d1 ⟨0, 0, 0, 0, 0⟩).a (C.dt.getD P.d1 ⟨0, 0, 0, 0, 0⟩).b (C.dt.getD P.d2 ⟨0, 0, 0, 0, 0⟩).b * (C.sm P.d1 * (C.sm P.d2 * C.sm P.d3)) ^ 2 + e ≤
      P.lam * (C.sm P.d1 * (C.sm P.d2 * C.sm P.d3)) ^ 2)

theorem s_ge (h : Fits C cl ty x) {i j : Fin 11} (hij : i ≠ j) : (C.sm (ty i j) : ℝ) ≤ C.D - C.D * dt (x i) (x j) := by
  have := (abs_le.1 (h.int i j hij)).2
  unfold Cert.sm
  have e : C.dt.getD (ty i j) ⟨0, 0, 0, 0, 0⟩ = C.t (ty i j) := (nt_eq _ _ _).symm
  rw [e]; push_cast; linarith

theorem real_end {L lam g Q E s t u s' t' u' : ℝ} (g1 : 0 < s') (g2 : 0 < t') (g3 : 0 < u') (f1 : s' ≤ s) (f2 : t' ≤ t) (f3 : u' ≤ u)
    (q1 : |(g - lam) * (s * (t * u)) ^ 2 - Q| ≤ E) (q2 : 0 ≤ Q) (g4 : L * (s' * (t' * u')) ^ 2 + E ≤ lam * (s' * (t' * u')) ^ 2) : L ≤ g := by
  have m1 : t' * u' ≤ t * u := mul_le_mul f2 f3 g3.le (g2.le.trans f2)
  have m2 : s' * (t' * u') ≤ s * (t * u) := mul_le_mul f1 m1 (by positivity) (g1.le.trans f1)
  have m3 : (s' * (t' * u')) ^ 2 ≤ (s * (t * u)) ^ 2 := pow_le_pow_left₀ (by positivity) m2 2
  have m0 : 0 < (s' * (t' * u')) ^ 2 := by positivity
  have E0 : 0 ≤ E := (abs_nonneg _).trans q1
  have q3 := (abs_le.1 q1).1
  generalize (s' * (t' * u')) ^ 2 = q' at *
  generalize (s * (t * u)) ^ 2 = q at *
  by_contra hc
  have hc := not_le.1 hc
  have k0 : L ≤ lam := by
    by_contra h
    have := mul_lt_mul_of_pos_right (not_le.1 h) m0
    linarith
  have k2 : (g - lam) * q ≤ (g - lam) * q' := mul_le_mul_of_nonpos_left m3 (by linarith)
  have k3 : (g - lam) * q' < (L - lam) * q' := mul_lt_mul_of_pos_right (by linarith) m0
  linarith

/-- **The test of a pattern bounds the function of the triple.** -/
theorem pat_bound {W G k1 k2 : ℕ} {P : Pat} {L : ℕ → ℕ → ℕ → ℤ} (hN : ∀ l ∈ C.ker, ∀ a ∈ l, a.hs.length ≤ N) (hx : IsMinimizer x) (hD : 0 < C.D) (h : Fits C cl ty x)
    (hd : P.d < W) (hL : CAP.Wsos.LayoutInj G k1 k2) (hk1 : 1 ≤ k1) (hk : k1 ≤ k2) (hP : patOk C W G k1 k2 P = true) (hl : lamOk C ((k2 * G + 1 : ℕ) * 2 ^ P.d) L P = true)
    {i j k : Fin 11} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h1 : P.d1 = ty i j) (h2 : P.d2 = ty i k) (h3 : P.d3 = ty j k) :
    (L (cl i) (cl j) (cl k) : ℝ) ≤ GG C N cl ty x i j k := by
  have q1 := patOk_sound (x := pt C ty x i j k) hd hL hk1 hk hP (fun a => by
    fin_cases a
    · exact Xf_abs h hij
    · exact Xf_abs h hik
    · exact Xf_abs h hjk)
  have q2 := squares_nonneg hx.1 h hij hik hjk h1 h2 h3
  rw [h1, h2, h3, cleared_ev hN hx hD h hij hik hjk] at q1
  unfold lamOk at hl
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨l1, l2⟩, l3⟩, l4⟩ := hl
  rw [h1, h2, h3] at l4
  rw [h1] at l1; rw [h2] at l2; rw [h3] at l3
  have e : ∀ d, C.dt.getD d ⟨0, 0, 0, 0, 0⟩ = C.t d := fun d => (nt_eq _ _ _).symm
  rw [e, e, h.a i j hij, h.b i j hij, h.b i k hik] at l4
  have g1 : (0 : ℝ) < C.sm (ty i j) := by exact_mod_cast l1
  have g2 : (0 : ℝ) < C.sm (ty i k) := by exact_mod_cast l2
  have g3 : (0 : ℝ) < C.sm (ty j k) := by exact_mod_cast l3
  have g4 : (L (cl i) (cl j) (cl k) : ℝ) * (C.sm (ty i j) * (C.sm (ty i k) * C.sm (ty j k))) ^ 2 + ((k2 * G + 1 : ℕ) : ℝ) * 2 ^ P.d ≤ P.lam * (C.sm (ty i j) * (C.sm (ty i k) * C.sm (ty j k))) ^ 2 := by
    exact_mod_cast l4
  exact real_end g1 g2 g3 (s_ge h hij) (s_ge h hik) (s_ge h hjk) q1 q2 g4

/-- the pattern `P` treats the triple of types in one of the six orders -/
def isP (C : Cert) (d1 d2 d3 : ℕ) (P : Pat) : Bool :=
  let r := fun d => (C.dt.getD d ⟨0, 0, 0, 0, 0⟩).rev
  (P.d1 == d1 && P.d2 == d2 && P.d3 == d3) || (P.d1 == d2 && P.d2 == d1 && P.d3 == r d3) || (P.d1 == r d1 && P.d2 == d3 && P.d3 == d2) ||
  (P.d1 == d3 && P.d2 == r d1 && P.d3 == r d2) || (P.d1 == r d2 && P.d2 == r d3 && P.d3 == d1) || (P.d1 == r d3 && P.d2 == r d2 && P.d3 == r d1)

theorem patsOk_cons (W G k1 k2 : ℕ) (Q : Pat) (Ps : List Pat) : patsOk C W G k1 k2 (Q :: Ps) = an (patOk C W G k1 k2 Q) (patsOk C W G k1 k2 Ps) := by
  unfold patsOk; rfl

theorem patsOk_mem {W G k1 k2 : ℕ} {Ps : List Pat} : patsOk C W G k1 k2 Ps = true → ∀ P ∈ Ps, patOk C W G k1 k2 P = true := by
  induction Ps with
  | nil => intro _ P hP; exact absurd hP List.not_mem_nil
  | cons Q Ps ih =>
    intro h P hP
    rw [patsOk_cons, an_iff] at h
    rcases List.mem_cons.1 hP with g | g
    · rw [g]; exact h.1
    · exact ih h.2 P g

theorem isP_cases {C : Cert} {d1 d2 d3 : ℕ} {P : Pat} (h : isP C d1 d2 d3 P = true) :
    (P.d1 = d1 ∧ P.d2 = d2 ∧ P.d3 = d3) ∨ (P.d1 = d2 ∧ P.d2 = d1 ∧ P.d3 = (C.t d3).rev) ∨ (P.d1 = (C.t d1).rev ∧ P.d2 = d3 ∧ P.d3 = d2) ∨
    (P.d1 = d3 ∧ P.d2 = (C.t d1).rev ∧ P.d3 = (C.t d2).rev) ∨ (P.d1 = (C.t d2).rev ∧ P.d2 = (C.t d3).rev ∧ P.d3 = d1) ∨ (P.d1 = (C.t d3).rev ∧ P.d2 = (C.t d2).rev ∧ P.d3 = (C.t d1).rev) := by
  have e : ∀ d, C.dt.getD d ⟨0, 0, 0, 0, 0⟩ = C.t d := fun d => (nt_eq _ _ _).symm
  unfold isP at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, e, and_assoc, or_assoc] at h
  exact h

/-- the constants bound the function of every triple -/
theorem tri_bound {W G k1 k2 : ℕ} {Ps : List Pat} {L : ℕ → ℕ → ℕ → ℤ} (hN : ∀ l ∈ C.ker, ∀ a ∈ l, a.hs.length ≤ N) (hx : IsMinimizer x) (hD : 0 < C.D)
    (h : Fits C cl ty x) (hd : ∀ P ∈ Ps, P.d < W) (hL : CAP.Wsos.LayoutInj G k1 k2) (hk1 : 1 ≤ k1) (hk : k1 ≤ k2) (hP : ∀ P ∈ Ps, patOk C W G k1 k2 P = true)
    (hl : ∀ P ∈ Ps, lamOk C ((k2 * G + 1 : ℕ) * 2 ^ P.d) L P = true)
    (hLs : ∀ i j k : Fin 11, L (cl i) (cl k) (cl j) = L (cl i) (cl j) (cl k) ∧ L (cl j) (cl i) (cl k) = L (cl i) (cl j) (cl k))
    (hc : ∀ i j k : Fin 11, i ≠ j → i ≠ k → j ≠ k → Ps.any (isP C (ty i j) (ty i k) (ty j k)) = true) {i j k : Fin 11} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (L (cl i) (cl j) (cl k) : ℝ) ≤ GG C N cl ty x i j k := by
  obtain ⟨P, hPm, hp⟩ := List.any_eq_true.1 (hc i j k hij hik hjk)
  have pb := fun {i j k : Fin 11} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h1 : P.d1 = ty i j) (h2 : P.d2 = ty i k) (h3 : P.d3 = ty j k) =>
    pat_bound (N := N) hN hx hD h (hd P hPm) hL hk1 hk (hP P hPm) (hl P hPm) hij hik hjk h1 h2 h3
  have l23 := fun i j k => (hLs i j k).1
  have l12 := fun i j k => (hLs i j k).2
  have hp := isP_cases hp
  rw [← h.rev i j hij, ← h.rev i k hik, ← h.rev j k hjk] at hp
  rcases hp with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact pb hij hik hjk a b c
  · have := pb hik hij hjk.symm a b c
    rwa [GG_23 h hjk, l23 i j k] at this
  · have := pb hij.symm hjk hik a b c
    rwa [GG_12 h hij, l12 i j k] at this
  · have := pb hjk hij.symm hik.symm a b c
    rwa [GG_23 h hik, GG_12 h hij, l23 j i k, l12 i j k] at this
  · have := pb hik.symm hjk.symm hij a b c
    rwa [GG_12 h hik, GG_23 h hjk, l12 i k j, l23 i j k] at this
  · have := pb hjk.symm hik.symm hij.symm a b c
    rwa [GG_23 h hij, GG_12 h hik, GG_23 h hjk, l23 k i j, l12 i k j, l23 i j k] at this

theorem tri_sum (hN : ∀ l ∈ C.ker, ∀ a ∈ l, a.hs.length ≤ N) (hco : C.co.length ≤ 9) (hx : IsMinimizer x) (hD : 0 < C.D) (h : Fits C cl ty x) (Λ : Fin 11 → Fin 11 → Fin 11 → ℝ)
    (hs : ∀ i j : Fin 11, j ≠ i → ∀ X, ∑ k with k ≠ i ∧ k ≠ j, (C.s (ty i j) (cl k)).v X = 0) (hG : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Λ i j k ≤ GG C N cl ty x i j k) :
    Tr3 Λ ≤ 108 * C.ca / C.D * energy x := by
  have hD' : (0 : ℝ) < C.D := by exact_mod_cast hD
  have h1 : ∀ i, 0 ≤ ∑ j with j ≠ i, ∑ l with l ≠ i, Sf C N ty x i j l := fun i => Sr_pos C N hco hx.1 i (fun j => ty i j) fun j => Xf C ty x i j
  have h2 : ∀ i j, j ≠ i → ∑ k with k ≠ i ∧ k ≠ j, shf C cl ty x i j k = 0 := fun i j hij => by unfold shf; rw [← mul_sum, hs i j hij, mul_zero]
  exact typed_sum hx hD' (Nat.cast_nonneg _) (mf C ty x) (Sf C N ty x) (shf C cl ty x) Λ h1 h2 hG

/-- **A certificate excludes a minimizer with its types.** -/
theorem typed_false {W G k1 k2 : ℕ} {Ps : List Pat} {L : ℕ → ℕ → ℕ → ℤ} (hN : ∀ l ∈ C.ker, ∀ a ∈ l, a.hs.length ≤ N) (hco : C.co.length ≤ 9) (hx : IsMinimizer x) (hD : 0 < C.D)
    (h : Fits C cl ty x) (hd : ∀ P ∈ Ps, P.d < W) (hL : CAP.Wsos.LayoutInj G k1 k2) (hk1 : 1 ≤ k1) (hk : k1 ≤ k2) (hP : ∀ P ∈ Ps, patOk C W G k1 k2 P = true)
    (hl : ∀ P ∈ Ps, lamOk C ((k2 * G + 1 : ℕ) * 2 ^ P.d) L P = true) (hs : ∀ i j : Fin 11, j ≠ i → ∀ X, ∑ k with k ≠ i ∧ k ≠ j, (C.s (ty i j) (cl k)).v X = 0)
    (hLs : ∀ i j k : Fin 11, L (cl i) (cl k) (cl j) = L (cl i) (cl j) (cl k) ∧ L (cl j) (cl i) (cl k) = L (cl i) (cl j) (cl k))
    (hc : ∀ i j k : Fin 11, i ≠ j → i ≠ k → j ≠ k → Ps.any (isP C (ty i j) (ty i k) (ty j k)) = true)
    (hca : 0 < C.ca) (hsum : 108 * C.ca * 2820895651 ≤ (∑ i : Fin 11, ∑ j : Fin 11, ∑ k : Fin 11, if i ≠ j ∧ i ≠ k ∧ j ≠ k then L (cl i) (cl j) (cl k) else 0) * (C.D * 100000000)) : False := by
  have hD' : (0 : ℝ) < C.D := by exact_mod_cast hD
  have key := tri_sum hN hco hx hD h (fun i j k => (L (cl i) (cl j) (cl k) : ℝ)) hs fun i j k => tri_bound hN hx hD h hd hL hk1 hk hP hl hLs hc
  have hu := ub x hx
  have e : Tr3 (fun i j k => (L (cl i) (cl j) (cl k) : ℝ)) = ((∑ i : Fin 11, ∑ j : Fin 11, ∑ k : Fin 11, if i ≠ j ∧ i ≠ k ∧ j ≠ k then L (cl i) (cl j) (cl k) else 0 : ℤ) : ℝ) := by
    unfold Tr3; push_cast; rfl
  rw [e] at key
  have h1 := (Int.cast_le (R := ℝ)).2 hsum
  generalize (∑ i : Fin 11, ∑ j : Fin 11, ∑ k : Fin 11, if i ≠ j ∧ i ≠ k ∧ j ≠ k then L (cl i) (cl j) (cl k) else 0 : ℤ) = Z at h1 key
  push_cast at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hD'] at key
  have ha' : (0 : ℝ) < C.ca := by exact_mod_cast hca
  have hu' : energy x * 100000000 < 2820895651 := by norm_num at hu ⊢; linarith
  have := mul_lt_mul_of_pos_left hu' (by positivity : (0 : ℝ) < 108 * C.ca)
  linarith

end HE.N11.Ty
