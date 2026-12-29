import N11.TypedSound
import N11.TypedSum
import CAP.Wsos.Sphere3

/-!
# Typed three-point certificates: the rooted forms

`S_ev`: the expression `C.S` is the rooted form `C.Sr` in real numbers. `Sr_pos`: the sum of the rooted forms over all pairs of points is nonnegative.
-/

namespace HE.N11.Ty

open HE HE.N11 Finset
open CAP.Wsos (qV qPair)

variable {x : Fin 3 → ℝ}

theorem nt_eq {α : Type} (z : α) : ∀ (l : List α) (i : ℕ), nt l i z = l.getD i z
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by
    have e : nt (a :: l) (i + 1) z = nt l i z := rfl
    rw [e, nt_eq z l i]; rfl

/-- a polynomial in one variable -/
noncomputable def prr (w n h : ℕ) (X : ℝ) : ℝ := ∑ i ∈ range n, (dz w h i : ℝ) * X ^ i
/-- the polynomial of the column `col` -/
noncomputable def phv (A : PL) (col : ℕ) (X : ℝ) : ℝ := (A.hs[col]?).elim 0 fun h => prr A.w A.n h X
def pl0 : PL := ⟨0, 0, []⟩

theorem phv_pl0 (col : ℕ) (X : ℝ) : phv pl0 col X = 0 := rfl

theorem cols_ev (v v' wA nA wB nB : ℕ) : ∀ (N : ℕ) (hA hB : List ℕ), hA.length ≤ N →
    er x (cols v v' ⟨wA, nA, hA⟩ ⟨wB, nB, hB⟩) = ∑ col ∈ range N, phv ⟨wA, nA, hA⟩ col (x (vi v)) * phv ⟨wB, nB, hB⟩ col (x (vi v'))
  | _, [], hB, _ => by
    have e : cols v v' ⟨wA, nA, []⟩ ⟨wB, nB, hB⟩ = .cst 0 := rfl
    rw [e, er_cst, Int.cast_zero]; symm
    exact sum_eq_zero fun col _ => by simp [phv]
  | _, a :: hA, [], _ => by
    have e : cols v v' ⟨wA, nA, a :: hA⟩ ⟨wB, nB, []⟩ = .cst 0 := rfl
    rw [e, er_cst, Int.cast_zero]; symm
    exact sum_eq_zero fun col _ => by simp [phv]
  | 0, _ :: _, _ :: _, h => absurd h (by simp)
  | N + 1, a :: hA, b :: hB, h => by
    have e : cols v v' ⟨wA, nA, a :: hA⟩ ⟨wB, nB, b :: hB⟩ = .add (.mul (.p1 v wA nA a) (.p1 v' wB nB b)) (cols v v' ⟨wA, nA, hA⟩ ⟨wB, nB, hB⟩) := rfl
    rw [e, er_add, er_mul, er_p1, er_p1, cols_ev v v' wA nA wB nB N hA hB (by simpa using h), sum_range_succ', add_comm]
    rfl

theorem rootS_ev (N : ℕ) {E V : Ex} {v v' : ℕ} {e f : ℝ} (hE : er x E = e) (hV : er x V = f) : ∀ (co : List ℕ) (A B : List PL) (k : ℕ) (q0 q1 : Ex), (∀ a ∈ A, a.hs.length ≤ N) →
    er x q0 = qV e f k → er x q1 = qV e f (k + 1) → er x (rootS E V v v' co A B k q0 q1) =
      ∑ j ∈ range co.length, (co.getD j 0 : ℝ) * qV e f (k + j) * ∑ col ∈ range N, phv (A.getD j pl0) col (x (vi v)) * phv (B.getD j pl0) col (x (vi v'))
  | [], A, B, k, q0, q1, _, _, _ => by
    have h : rootS E V v v' [] A B k q0 q1 = .cst 0 := rfl
    rw [h, er_cst, Int.cast_zero, List.length_nil, sum_range_zero]
  | c :: co, [], B, k, q0, q1, _, _, _ => by
    have h : rootS E V v v' (c :: co) [] B k q0 q1 = .cst 0 := rfl
    rw [h, er_cst, Int.cast_zero]; symm
    exact sum_eq_zero fun j _ => by simp [phv_pl0]
  | c :: co, a :: A, [], k, q0, q1, _, _, _ => by
    have h : rootS E V v v' (c :: co) (a :: A) [] k q0 q1 = .cst 0 := rfl
    rw [h, er_cst, Int.cast_zero]; symm
    exact sum_eq_zero fun j _ => by simp [phv_pl0]
  | c :: co, a :: A, b :: B, k, q0, q1, hN, h0, h1 => by
    have h : rootS E V v v' (c :: co) (a :: A) (b :: B) k q0 q1 = .add (.mul (.mul (nn c) q0) (cols v v' a b)) (rootS E V v v' co A B (k + 1) q1
      (.sub (.mul (.mul (nn (2 * k + 3)) E) q1) (.mul (.mul (nn ((k + 1) * (k + 1))) V) q0))) := rfl
    have h2 : er x (.sub (.mul (.mul (nn (2 * k + 3)) E) q1) (.mul (.mul (nn ((k + 1) * (k + 1))) V) q0)) = qV e f (k + 1 + 1) := by
      have g : qV e f (k + 1 + 1) = ((2 * (k + 1) + 1 : ℕ) : ℝ) * e * qV e f (k + 1) - (((k + 1) * (k + 1) : ℕ) : ℝ) * f * qV e f k := rfl
      rw [g, er_sub, er_mul, er_mul, er_mul, er_mul, h0, h1, hE, hV, nn, nn, er_cst, er_cst]
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
      rfl
    rw [h, er_add, er_mul, er_mul, h0, nn, er_cst, cols_ev v v' a.w a.n b.w b.n N a.hs b.hs (hN a List.mem_cons_self),
      rootS_ev N hE hV co A B (k + 1) q1 _ (fun a ha => hN a (List.mem_cons_of_mem _ ha)) h1 h2, List.length_cons, sum_range_succ', add_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    simp only [List.getD_cons_succ]
    rw [show k + 1 + j = k + (j + 1) by ring]

/-- the rooted form in real numbers -/
noncomputable def Cert.Sr (C : Cert) (N a b : ℕ) (x y z X Y : ℝ) : ℝ :=
  ∑ j ∈ range C.co.length, (C.co.getD j 0 : ℝ) * qV (C.D * z - x * y) ((C.D ^ 2 - x ^ 2) * (C.D ^ 2 - y ^ 2)) j * ∑ col ∈ range N, phv ((C.k a).getD j pl0) col X * phv ((C.k b).getD j pl0) col Y

theorem S_ev {C : Cert} {N : ℕ} (hN : ∀ l ∈ C.ker, ∀ a ∈ l, a.hs.length ≤ N) (a b v v' : ℕ) (X Y Z : Ex) :
    er x (C.S a b v v' X Y Z) = C.Sr N a b (er x X) (er x Y) (er x Z) (x (vi v)) (x (vi v')) := by
  have hk : ∀ p ∈ C.k a, p.hs.length ≤ N := by
    unfold Cert.k
    rw [nt_eq, List.getD_eq_getElem?_getD]
    rcases h : C.ker[a]? with _ | l
    · simp
    · exact hN l (List.mem_of_getElem? h)
  have hE : er x (.sub (.mul (nn C.D) Z) (.mul X Y)) = C.D * er x Z - er x X * er x Y := by
    rw [er_sub, er_mul, er_mul, nn, er_cst]; rfl
  have h := rootS_ev (x := x) N (v := v) (v' := v') hE (V := .mul (.sub (nn (Nat.mul C.D C.D)) (sqr X)) (.sub (nn (Nat.mul C.D C.D)) (sqr Y)))
    (f := ((C.D : ℝ) ^ 2 - er x X ^ 2) * (C.D ^ 2 - er x Y ^ 2)) (by
      rw [er_mul, er_sub, er_sub, sqr, sqr, er_mul, er_mul, nn, er_cst, show Int.ofNat (Nat.mul C.D C.D) = ((C.D * C.D : ℕ) : ℤ) from rfl]
      push_cast; ring) C.co (C.k a) (C.k b) 0 (.cst 1) (.sub (.mul (nn C.D) Z) (.mul X Y)) hk (by rw [er_cst, Int.cast_one]; rfl) (by
      rw [hE]
      have g : qV ((C.D : ℝ) * er x Z - er x X * er x Y) (((C.D : ℝ) ^ 2 - er x X ^ 2) * (C.D ^ 2 - er x Y ^ 2)) (0 + 1) =
        ((2 * 0 + 1 : ℕ) : ℝ) * ((C.D : ℝ) * er x Z - er x X * er x Y) * 1 - ((0 * 0 : ℕ) : ℝ) * (((C.D : ℝ) ^ 2 - er x X ^ 2) * (C.D ^ 2 - er x Y ^ 2)) * 0 := rfl
      rw [g]; push_cast; ring)
  refine Eq.trans h ?_
  unfold Cert.Sr
  exact sum_congr rfl fun j _ => by rw [Nat.zero_add]

theorem Sr_symm (C : Cert) (N a b : ℕ) (x y z X Y : ℝ) : C.Sr N a b x y z X Y = C.Sr N b a y x z Y X := by
  unfold Cert.Sr
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm y x, mul_comm ((C.D : ℝ) ^ 2 - y ^ 2)]
  congr 1
  exact sum_congr rfl fun col _ => mul_comm _ _

/-- the coordinates of the points orthogonal to a point of the sphere -/
theorem frame {x : Fin 11 → Fin 4 → ℝ} (hx : OnSphere x) (i : Fin 11) : ∃ p q r : Fin 11 → ℝ, ∀ j l, dt (x j) (x l) = dt (x i) (x j) * dt (x i) (x l) + p j * p l + q j * q l + r j * r l := by
  have e : ∀ u v : Fin 4 → ℝ, inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 4)) (WithLp.toLp 2 v) = dt u v := fun u v => by
    rw [PiLp.inner_apply]; unfold dt
    exact sum_congr rfl fun k _ => by simp [mul_comm]
  obtain ⟨p, q, r, h⟩ := CAP.Wsos.frame_coords4 (WithLp.toLp 2 (x i)) (by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq, e, dt_self hx, one_pow])
  exact ⟨fun j => p (WithLp.toLp 2 (x j)), fun j => q (WithLp.toLp 2 (x j)), fun j => r (WithLp.toLp 2 (x j)), fun j l => by rw [← e, ← e, ← e]; exact h _ _⟩

/-- **The rooted forms are positive.** -/
theorem Sr_pos (C : Cert) (N : ℕ) (hco : C.co.length ≤ 9) {x : Fin 11 → Fin 4 → ℝ} (hx : OnSphere x) (i : Fin 11) (a : Fin 11 → ℕ) (X : Fin 11 → ℝ) :
    0 ≤ ∑ j with j ≠ i, ∑ l with l ≠ i, C.Sr N (a j) (a l) (C.D * dt (x i) (x j)) (C.D * dt (x i) (x l)) (C.D * dt (x j) (x l)) (X j) (X l) := by
  obtain ⟨p, q, r, h⟩ := frame hx i
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = C.D := ⟨_, rfl⟩
  have hs : ∀ j, D ^ 2 - (D * dt (x i) (x j)) ^ 2 = (D * p j) ^ 2 + (D * q j) ^ 2 + (D * r j) ^ 2 := fun j => by
    have := h j j; rw [dt_self hx] at this; linear_combination D ^ 2 * this
  have e : ∑ j with j ≠ i, ∑ l with l ≠ i, C.Sr N (a j) (a l) (C.D * dt (x i) (x j)) (C.D * dt (x i) (x l)) (C.D * dt (x j) (x l)) (X j) (X l) =
      ∑ k ∈ range C.co.length, (C.co.getD k 0 : ℝ) * ∑ col ∈ range N, ∑ j, ∑ l, (if j ≠ i then phv ((C.k (a j)).getD k pl0) col (X j) else 0) * (if l ≠ i then phv ((C.k (a l)).getD k pl0) col (X l) else 0) *
        qV ((D * p j) * (D * p l) + (D * q j) * (D * q l) + (D * r j) * (D * r l)) (((D * p j) ^ 2 + (D * q j) ^ 2 + (D * r j) ^ 2) * ((D * p l) ^ 2 + (D * q l) ^ 2 + (D * r l) ^ 2)) k := by
    have e1 : ∀ j l, C.Sr N (a j) (a l) (C.D * dt (x i) (x j)) (C.D * dt (x i) (x l)) (C.D * dt (x j) (x l)) (X j) (X l) =
        ∑ k ∈ range C.co.length, ∑ col ∈ range N, (C.co.getD k 0 : ℝ) * (phv ((C.k (a j)).getD k pl0) col (X j) * phv ((C.k (a l)).getD k pl0) col (X l) *
        qV ((D * p j) * (D * p l) + (D * q j) * (D * q l) + (D * r j) * (D * r l)) (((D * p j) ^ 2 + (D * q j) ^ 2 + (D * r j) ^ 2) * ((D * p l) ^ 2 + (D * q l) ^ 2 + (D * r l) ^ 2)) k) := fun j l => by
      unfold Cert.Sr
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun col _ => ?_
      rw [← hD, hs, hs, show D * (D * dt (x j) (x l)) - D * dt (x i) (x j) * (D * dt (x i) (x l)) = (D * p j) * (D * p l) + (D * q j) * (D * q l) + (D * r j) * (D * r l) by
        rw [h j l]; ring]
      ring
    simp only [e1, sum_filter]
    have e2 : ∀ j l, (if j ≠ i then if l ≠ i then ∑ k ∈ range C.co.length, ∑ col ∈ range N, (C.co.getD k 0 : ℝ) * (phv ((C.k (a j)).getD k pl0) col (X j) * phv ((C.k (a l)).getD k pl0) col (X l) *
        qV ((D * p j) * (D * p l) + (D * q j) * (D * q l) + (D * r j) * (D * r l)) (((D * p j) ^ 2 + (D * q j) ^ 2 + (D * r j) ^ 2) * ((D * p l) ^ 2 + (D * q l) ^ 2 + (D * r l) ^ 2)) k) else 0 else 0) =
        ∑ k ∈ range C.co.length, ∑ col ∈ range N, (C.co.getD k 0 : ℝ) * ((if j ≠ i then phv ((C.k (a j)).getD k pl0) col (X j) else 0) * (if l ≠ i then phv ((C.k (a l)).getD k pl0) col (X l) else 0) *
        qV ((D * p j) * (D * p l) + (D * q j) * (D * q l) + (D * r j) * (D * r l)) (((D * p j) ^ 2 + (D * q j) ^ 2 + (D * r j) ^ 2) * ((D * p l) ^ 2 + (D * q l) ^ 2 + (D * r l) ^ 2)) k) := fun j l => by
      by_cases h1 : j = i <;> by_cases h2 : l = i <;> simp [h1, h2]
    have e3 : ∀ j, (if j ≠ i then ∑ l, if l ≠ i then ∑ k ∈ range C.co.length, ∑ col ∈ range N, (C.co.getD k 0 : ℝ) * (phv ((C.k (a j)).getD k pl0) col (X j) * phv ((C.k (a l)).getD k pl0) col (X l) *
        qV ((D * p j) * (D * p l) + (D * q j) * (D * q l) + (D * r j) * (D * r l)) (((D * p j) ^ 2 + (D * q j) ^ 2 + (D * r j) ^ 2) * ((D * p l) ^ 2 + (D * q l) ^ 2 + (D * r l) ^ 2)) k) else 0 else 0) =
        ∑ l, if j ≠ i then if l ≠ i then ∑ k ∈ range C.co.length, ∑ col ∈ range N, (C.co.getD k 0 : ℝ) * (phv ((C.k (a j)).getD k pl0) col (X j) * phv ((C.k (a l)).getD k pl0) col (X l) *
        qV ((D * p j) * (D * p l) + (D * q j) * (D * q l) + (D * r j) * (D * r l)) (((D * p j) ^ 2 + (D * q j) ^ 2 + (D * r j) ^ 2) * ((D * p l) ^ 2 + (D * q l) ^ 2 + (D * r l) ^ 2)) k) else 0 else 0 := fun j => by
      by_cases h1 : j = i <;> simp [h1]
    simp only [e3, e2]
    have e4 : ∀ F : Fin 11 → Fin 11 → ℕ → ℕ → ℝ, ∑ j, ∑ l, ∑ k ∈ range C.co.length, ∑ col ∈ range N, F j l k col = ∑ k ∈ range C.co.length, ∑ col ∈ range N, ∑ j, ∑ l, F j l k col := fun F => by
      calc _ = ∑ j, ∑ k ∈ range C.co.length, ∑ l, ∑ col ∈ range N, F j l k col := sum_congr rfl fun j _ => sum_comm
        _ = ∑ k ∈ range C.co.length, ∑ j, ∑ l, ∑ col ∈ range N, F j l k col := sum_comm
        _ = ∑ k ∈ range C.co.length, ∑ j, ∑ col ∈ range N, ∑ l, F j l k col := sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_comm
        _ = _ := sum_congr rfl fun k _ => sum_comm
    rw [e4]
    simp only [mul_sum]
  rw [e]
  refine sum_nonneg fun k hk => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun col _ => ?_)
  exact CAP.Wsos.qV_quad_nonneg k (by have := mem_range.1 hk; omega) (fun j => if j ≠ i then phv ((C.k (a j)).getD k pl0) col (X j) else 0) (fun j => D * p j) (fun j => D * q j) fun j => D * r j

end HE.N11.Ty
