import N11.TypedMain

/-!
# Typed three-point certificates: the finite tests

The type of a pair of points is given by the classes of the points and by the side of `-1/10` on which the inner product lies. `Tests` collects the finite tests of a
certificate, all of them are done by the kernel; `typed_tab`: a certificate that passes them excludes all minimizers with inner products in the given ranges.
-/

namespace HE.N11.Ty

open HE HE.N11 HE.N11.Cover Finset

deriving instance DecidableEq for P1

def pick (p : ℕ × ℕ) (s : Bool) : ℕ := Bool.rec p.2 p.1 s
/-- the constant of a triple of classes -/
def Lam (t : List ℤ) (a b c : ℕ) : ℤ := t.getD (4 ^ a + 4 ^ b + 4 ^ c) 0
/-- the coefficient `e` of a polynomial in one variable -/
noncomputable def cf (p : P1) (e : ℕ) : ℤ := if e < p.n then dz p.w p.h e else 0

theorem P1.v_cf {p : P1} (h : p.n ≤ 8) (X : ℝ) : p.v X = ∑ e ∈ range 8, (cf p e : ℝ) * X ^ e := by
  unfold P1.v prr
  rw [← sum_subset (range_subset_range.2 h) fun e _ h2 => ?_]
  · refine sum_congr rfl fun e he => ?_
    unfold cf; rw [if_pos (mem_range.1 he)]
  · unfold cf; rw [if_neg fun h3 => h2 (mem_range.2 h3), Int.cast_zero, zero_mul]

theorem pats_cons {C : Cert} {W G k1 k2 : ℕ} {P : Pat} {Ps : List Pat} (h1 : patOk C W G k1 k2 P = true) (h2 : patsOk C W G k1 k2 Ps = true) : patsOk C W G k1 k2 (P :: Ps) = true := by
  rw [patsOk_cons, an_iff]; exact ⟨h1, h2⟩

/-- The finite tests. `cl`: the classes of the points, `tab`: the two types for two classes, `cls`: the pairs of classes of two points, `tr`: the triples of classes of
three points, `l`, `u`: the ranges of the inner products, in units of `1/1000`. -/
structure Tests (C : Cert) (N : ℕ) (cl : Fin 11 → ℕ) (tab : ℕ → ℕ → ℕ × ℕ) (Ps : List Pat) (L : List ℤ) (cls : List (ℕ × ℕ)) (tr : List (ℕ × ℕ × ℕ)) (l u : ℕ → ℕ → ℤ) (k2 G W : ℕ) : Prop where
  len : ∀ l ∈ C.ker, ∀ a ∈ l, a.hs.length ≤ N
  co : C.co.length ≤ 9
  D : 0 < C.D
  ca : 0 < C.ca
  m2 : ∀ i j : Fin 11, i ≠ j → (cl i, cl j) ∈ cls
  m3 : ∀ i j k : Fin 11, i ≠ j → i ≠ k → j ≠ k → (cl i, cl j, cl k) ∈ tr
  t1 : ∀ p ∈ cls, ∀ s, pick (tab p.2 p.1) s = (C.t (pick (tab p.1 p.2) s)).rev ∧ (C.t (pick (tab p.1 p.2) s)).a = p.1 ∧ (C.t (pick (tab p.1 p.2) s)).b = p.2 ∧ 0 < (C.t (pick (tab p.1 p.2) s)).r
  t2 : ∀ p ∈ cls, ∀ s, (C.t (pick (tab p.2 p.1) s)).c = (C.t (pick (tab p.1 p.2) s)).c ∧ (C.t (pick (tab p.2 p.1) s)).r = (C.t (pick (tab p.1 p.2) s)).r
  t3 : ∀ p ∈ cls, ∀ s, nt C.sh (pick (tab p.2 p.1) s) [] = nt C.sh (pick (tab p.1 p.2) s) []
  t4 : ∀ p ∈ cls, ∀ s, (1000 * ((C.t (pick (tab p.1 p.2) s)).c - (C.t (pick (tab p.1 p.2) s)).r) ≤ C.D * l p.1 p.2 ∨ (s = false ∧ 10 * ((C.t (pick (tab p.1 p.2) s)).c - (C.t (pick (tab p.1 p.2) s)).r) ≤ -C.D)) ∧
    (C.D * u p.1 p.2 ≤ 1000 * ((C.t (pick (tab p.1 p.2) s)).c + (C.t (pick (tab p.1 p.2) s)).r) ∨ (s = true ∧ -(C.D : ℤ) ≤ 10 * ((C.t (pick (tab p.1 p.2) s)).c + (C.t (pick (tab p.1 p.2) s)).r)))
  t5 : ∀ t ∈ tr, ∀ s1 s2 s3, Ps.any (isP C (pick (tab t.1 t.2.1) s1) (pick (tab t.1 t.2.2) s2) (pick (tab t.2.1 t.2.2) s3)) = true
  t6 : ∀ i j : Fin 11, j ≠ i → ∀ s, (∀ k, (C.s (pick (tab (cl i) (cl j)) s) (cl k)).n ≤ 8) ∧ ∀ e ∈ range 8, ∑ k with k ≠ i ∧ k ≠ j, cf (C.s (pick (tab (cl i) (cl j)) s) (cl k)) e = 0
  t7 : ∀ P ∈ Ps, P.d < W ∧ lamOk C ((k2 * G + 1 : ℕ) * 2 ^ P.d) (Lam L) P = true
  t8 : 108 * C.ca * 2820895651 ≤ (∑ i : Fin 11, ∑ j : Fin 11, ∑ k : Fin 11, if i ≠ j ∧ i ≠ k ∧ j ≠ k then Lam L (cl i) (cl j) (cl k) else 0) * (C.D * 100000000)

/-- the types -/
noncomputable def tyf (cl : Fin 11 → ℕ) (tab : ℕ → ℕ → ℕ × ℕ) (x : Conf) (i j : Fin 11) : ℕ := pick (tab (cl i) (cl j)) (@decide (dt (x i) (x j) < -1 / 10) (Classical.propDecidable _))

/-- **A certificate that passes all tests excludes the minimizers with inner products in its ranges.** -/
theorem typed_tab {C : Cert} {N : ℕ} {cl : Fin 11 → ℕ} {tab : ℕ → ℕ → ℕ × ℕ} {Ps : List Pat} {L : List ℤ} {cls : List (ℕ × ℕ)} {tr : List (ℕ × ℕ × ℕ)} {l u : ℕ → ℕ → ℤ} {W G k1 k2 : ℕ}
    (T : Tests C N cl tab Ps L cls tr l u k2 G W) (hL : CAP.Wsos.LayoutInj G k1 k2) (hk1 : 1 ≤ k1) (hk : k1 ≤ k2) (hP : ∀ P ∈ Ps, patOk C W G k1 k2 P = true)
    {x : Conf} (hx : IsMinimizer x) (hI : ∀ i j, i ≠ j → (l (cl i) (cl j) : ℝ) ≤ 1000 * dt (x i) (x j) ∧ 1000 * dt (x i) (x j) ≤ u (cl i) (cl j)) : False := by
  have hf : Fits C cl (tyf cl tab x) x := by
    refine ⟨fun i j h => ?_, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_, fun i j h => ?_, fun i j h c => ?_, fun i j h => ?_⟩
    · unfold tyf; rw [dt_comm (x j)]; exact (T.t1 _ (T.m2 i j h) _).1
    · unfold tyf; rw [dt_comm (x j)]; exact T.t2 _ (T.m2 i j h) _
    · exact (T.t1 _ (T.m2 i j h) _).2.1
    · exact (T.t1 _ (T.m2 i j h) _).2.2.1
    · exact (T.t1 _ (T.m2 i j h) _).2.2.2
    · unfold tyf Cert.s; rw [dt_comm (x j)]
      have := T.t3 _ (T.m2 i j h) (@decide (dt (x i) (x j) < -1 / 10) (Classical.propDecidable _))
      dsimp only at this
      rw [this]
    · obtain ⟨h1, h2⟩ := hI i j h
      have h3 := T.t4 _ (T.m2 i j h) (@decide (dt (x i) (x j) < -1 / 10) (Classical.propDecidable _))
      change (_ ≤ _ * l (cl i) (cl j) ∨ _) ∧ (_ * u (cl i) (cl j) ≤ _ ∨ _) at h3
      have hD : (0 : ℝ) < C.D := by exact_mod_cast T.D
      have e : pick (tab (cl i) (cl j)) (@decide (dt (x i) (x j) < -1 / 10) (Classical.propDecidable _)) = tyf cl tab x i j := rfl
      rw [e] at h3
      generalize C.t (tyf cl tab x i j) = t at *
      obtain ⟨h3, h4⟩ := h3
      rw [abs_le]
      constructor
      · rcases h3 with h3 | ⟨h5, h3⟩
        · have h3 := (Int.cast_le (R := ℝ)).2 h3
          push_cast at h3
          nlinarith
        · have h3 := (Int.cast_le (R := ℝ)).2 h3
          push_cast at h3
          have h5 := not_lt.1 (@of_decide_eq_false _ (Classical.propDecidable _) h5)
          nlinarith
      · rcases h4 with h4 | ⟨h5, h4⟩
        · have h4 := (Int.cast_le (R := ℝ)).2 h4
          push_cast at h4
          nlinarith
        · have h4 := (Int.cast_le (R := ℝ)).2 h4
          push_cast at h4
          have h5 := @of_decide_eq_true _ (Classical.propDecidable _) h5
          nlinarith
  refine typed_false T.len T.co hx T.D hf (fun P hP => (T.t7 P hP).1) hL hk1 hk hP (fun P hP => (T.t7 P hP).2) (fun i j hij X => ?_) (fun i j k => ⟨?_, ?_⟩) (fun i j k h1 h2 h3 => T.t5 _ (T.m3 i j k h1 h2 h3) _ _ _) T.ca T.t8
  · obtain ⟨h1, h2⟩ := T.t6 i j hij (@decide (dt (x i) (x j) < -1 / 10) (Classical.propDecidable _))
    have e : pick (tab (cl i) (cl j)) (@decide (dt (x i) (x j) < -1 / 10) (Classical.propDecidable _)) = tyf cl tab x i j := rfl
    rw [e] at h1 h2
    rw [sum_congr rfl fun k _ => P1.v_cf (h1 k) X, sum_comm]
    refine sum_eq_zero fun e he => ?_
    rw [← sum_mul, ← Int.cast_sum, h2 e he, Int.cast_zero, zero_mul]
  · unfold Lam; congr 1; ring
  · unfold Lam; congr 1; ring

end HE.N11.Ty
