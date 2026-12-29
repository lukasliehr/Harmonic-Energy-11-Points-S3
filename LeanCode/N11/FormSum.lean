import N11.BoxSum

/-!
# Sums over four points

`frob_ge`: for a matrix `W` and points in `R^4`: `(tr W T)^2 ≤ 4 ‖X' W X‖^2`, written with the Gram matrix `T`.
`quad_split`: the sum of a symmetric function `H p q r s` over all quadruples, sorted by coincidences; `quad_le` bounds the part with four different points.
-/

namespace HE.N11.Box

open Finset HE CAP.ThreePoint CAP.Wsos

variable {n : ℕ}

/-- the sum over all quadruples -/
noncomputable def QS (f : Fin n → Fin n → Fin n → Fin n → ℝ) : ℝ := ∑ p, ∑ q, ∑ r, ∑ s, f p q r s

theorem QS_congr {f g : Fin n → Fin n → Fin n → Fin n → ℝ} (h : ∀ p q r s, f p q r s = g p q r s) : QS f = QS g := by
  unfold QS; simp only [h]
theorem QS_add (f g : Fin n → Fin n → Fin n → Fin n → ℝ) : QS (fun p q r s => f p q r s + g p q r s) = QS f + QS g := by
  unfold QS; simp only [sum_add_distrib]
theorem QS_smul (a : ℝ) (f : Fin n → Fin n → Fin n → Fin n → ℝ) : QS (fun p q r s => a * f p q r s) = a * QS f := by
  unfold QS; simp only [mul_sum]
theorem QS_swap (f : Fin n → Fin n → Fin n → Fin n → ℝ) : QS (fun p q r s => f q p r s) = QS f := by
  unfold QS; exact sum_comm
theorem QS_comm (f : Fin n → Fin n → Fin n → Fin n → ℝ) : QS (fun p q r s => f r s p q) = QS f := by
  have e : ∀ g : Fin n → Fin n → Fin n → Fin n → ℝ, QS g = ∑ u : Fin n × Fin n, ∑ v : Fin n × Fin n, g u.1 u.2 v.1 v.2 := fun g => by
    unfold QS
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => (Fintype.sum_prod_type fun v : Fin n × Fin n => g p q v.1 v.2).symm
  rw [e, e]; exact sum_comm
theorem QS_mul (f g : Fin n → Fin n → ℝ) : QS (fun p q r s => f p q * g r s) = (∑ p, ∑ q, f p q) * ∑ r, ∑ s, g r s := by
  unfold QS
  simp only [sum_mul]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by simp only [mul_sum]
theorem QS_sum (m : ℕ) (f : ℕ → Fin n → Fin n → Fin n → Fin n → ℝ) : QS (fun p q r s => ∑ c ∈ range m, f c p q r s) = ∑ c ∈ range m, QS (f c) := by
  induction m with
  | zero => unfold QS; simp
  | succ m ih => simp only [sum_range_succ]; rw [QS_add, ih]

theorem frob_ge (W : Fin n → Fin n → ℝ) (x : Fin n → Fin 4 → ℝ) :
    (∑ p, ∑ q, W p q * dt (x p) (x q)) ^ 2 ≤ 4 * QS fun p q r s => W p r * W q s * (dt (x p) (x q) * dt (x r) (x s)) := by
  set S : Fin 4 → Fin 4 → ℝ := fun a b => ∑ u : Fin n × Fin n, W u.1 u.2 * (x u.1 a * x u.2 b) with hS
  have e1 : (∑ p, ∑ q, W p q * dt (x p) (x q)) = ∑ a, S a a := by
    rw [hS]
    simp only
    rw [sum_comm (s := (univ : Finset (Fin 4))), Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    unfold dt
    rw [mul_sum]
  have e2 : (QS fun p q r s => W p r * W q s * (dt (x p) (x q) * dt (x r) (x s))) = ∑ a, ∑ b, S a b ^ 2 := by
    have e3 : (QS fun p q r s => W p r * W q s * (dt (x p) (x q) * dt (x r) (x s))) = ∑ u : Fin n × Fin n, ∑ v : Fin n × Fin n, W u.1 u.2 * W v.1 v.2 * (dt (x u.1) (x v.1) * dt (x u.2) (x v.2)) := by
      unfold QS
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [Fintype.sum_prod_type]
    rw [e3]
    have e4 : ∀ a b, S a b ^ 2 = ∑ u : Fin n × Fin n, ∑ v : Fin n × Fin n, W u.1 u.2 * W v.1 v.2 * ((x u.1 a * x v.1 a) * (x u.2 b * x v.2 b)) := fun a b => by
      rw [hS, sq, sum_mul_sum]
      exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by ring
    simp only [e4]
    symm
    calc _ = ∑ a, ∑ u : Fin n × Fin n, ∑ b, ∑ v : Fin n × Fin n, W u.1 u.2 * W v.1 v.2 * ((x u.1 a * x v.1 a) * (x u.2 b * x v.2 b)) := sum_congr rfl fun a _ => sum_comm
      _ = ∑ u : Fin n × Fin n, ∑ a, ∑ b, ∑ v : Fin n × Fin n, W u.1 u.2 * W v.1 v.2 * ((x u.1 a * x v.1 a) * (x u.2 b * x v.2 b)) := sum_comm
      _ = _ := by
        refine sum_congr rfl fun u _ => ?_
        calc _ = ∑ a, ∑ v : Fin n × Fin n, ∑ b, W u.1 u.2 * W v.1 v.2 * ((x u.1 a * x v.1 a) * (x u.2 b * x v.2 b)) := sum_congr rfl fun a _ => sum_comm
          _ = ∑ v : Fin n × Fin n, ∑ a, ∑ b, W u.1 u.2 * W v.1 v.2 * ((x u.1 a * x v.1 a) * (x u.2 b * x v.2 b)) := sum_comm
          _ = _ := by
            refine sum_congr rfl fun v _ => ?_
            unfold dt
            rw [sum_mul_sum, mul_sum]
            exact sum_congr rfl fun a _ => (mul_sum _ _ _).symm
  rw [e1, e2]
  have h1 : (∑ a, S a a) ^ 2 ≤ 4 * ∑ a, S a a ^ 2 := by
    have := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin 4)) (fun a => S a a) fun _ => 1
    simp only [mul_one, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have h2 : ∑ a, S a a ^ 2 ≤ ∑ a, ∑ b, S a b ^ 2 := sum_le_sum fun a _ => single_le_sum (f := fun b => S a b ^ 2) (fun b _ => sq_nonneg _) (mem_univ a)
  linarith

/-! ## Coincidences -/

/-- four different points -/
def Dis4 (p q r s : Fin n) : Prop := p ≠ q ∧ r ≠ s ∧ p ≠ r ∧ p ≠ s ∧ q ≠ r ∧ q ≠ s
instance (p q r s : Fin n) : Decidable (Dis4 p q r s) := by unfold Dis4; infer_instance

theorem two_split (f : Fin n → Fin n → ℝ) (hf : ∀ p q, f p q = f q p) : ∑ p, ∑ q, f p q = ∑ p, f p p + 2 * ∑ p, ∑ q with p < q, f p q := by
  rw [two_mul_sum_lt f hf, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_filter_add_sum_filter_not univ (fun q => q = p), sum_filter, sum_ite_eq' univ p, if_pos (mem_univ _)]

/-- for `p ≠ q`: the pairs `(r, s)` sorted by coincidences with `p, q` -/
theorem inner_split {p q : Fin n} (h : p ≠ q) (F : Fin n → Fin n → ℝ) (hF : ∀ r s, F r s = F s r) :
    ∑ r, ∑ s, F r s = ∑ r, F r r + 2 * F p q + 2 * ∑ s, (if p ≠ s ∧ q ≠ s then F p s + F q s else 0) + ∑ r, ∑ s, if Dis4 p q r s then F r s else 0 := by
  have key : ∀ r s, F r s = (if s = r then F r r else 0) + ((if r = p then (if s = q then F p q else 0) else 0) + (if r = q then (if s = p then F p q else 0) else 0))
      + ((if r = p then (if p ≠ s ∧ q ≠ s then F p s else 0) else 0) + (if r = q then (if p ≠ s ∧ q ≠ s then F q s else 0) else 0)
        + ((if s = p then (if p ≠ r ∧ q ≠ r then F p r else 0) else 0) + (if s = q then (if p ≠ r ∧ q ≠ r then F q r else 0) else 0)))
      + (if Dis4 p q r s then F r s else 0) := by
    intro r s
    unfold Dis4
    by_cases h1 : r = p
    · subst h1
      by_cases h2 : s = q
      · subst h2; simp [h, h.symm]
      · by_cases h3 : s = r
        · subst h3; simp [h, h.symm]
        · simp [h, h2, h3, Ne.symm h2, Ne.symm h3]
    · by_cases h1' : r = q
      · subst h1'
        by_cases h2 : s = p
        · subst h2; simp [h, h.symm, hF r s]
        · by_cases h3 : s = r
          · subst h3; simp [h, h.symm]
          · simp [h, h.symm, h2, h3, Ne.symm h2, Ne.symm h3]
      · by_cases h2 : s = p
        · subst h2; simp [h, h1, h1', Ne.symm h1, Ne.symm h1', hF r s]
        · by_cases h2' : s = q
          · subst h2'; simp [h.symm, h1, h1', Ne.symm h1, Ne.symm h1', hF r s]
          · by_cases h3 : s = r
            · subst h3; simp [h2, h2']
            · simp [h, h1, h1', h2, h2', h3, Ne.symm h1, Ne.symm h1', Ne.symm h2, Ne.symm h2', Ne.symm h3]
  have e : ∑ r, ∑ s, F r s = ∑ r, ∑ s, _ := sum_congr rfl fun r _ => sum_congr rfl fun s _ => key r s
  rw [e]
  simp only [sum_add_distrib]
  have a1 : ∀ f : Fin n → ℝ, ∑ r, ∑ s, (if s = r then f r else 0) = ∑ r, f r := fun f => sum_congr rfl fun r _ => by rw [sum_ite_eq' univ r fun _ => f r, if_pos (mem_univ _)]
  have a2 : ∀ (a : Fin n) (f : Fin n → ℝ), ∑ r, ∑ s, (if r = a then f s else 0) = ∑ s, f s := fun a f => by
    rw [sum_comm]; exact sum_congr rfl fun s _ => by rw [sum_ite_eq' univ a fun _ => f s, if_pos (mem_univ _)]
  have a3 : ∀ (a : Fin n) (f : Fin n → ℝ), ∑ r, ∑ s, (if s = a then f r else 0) = ∑ s, f s := fun a f =>
    sum_congr rfl fun s _ => by rw [sum_ite_eq' univ a fun _ => f s, if_pos (mem_univ _)]
  rw [a1, a2, a2, a2, a2, a3, a3]
  simp only [sum_ite_eq', mem_univ, if_true]
  have a4 : ∑ s, (if p ≠ s ∧ q ≠ s then F p s + F q s else 0) = ∑ s, (if p ≠ s ∧ q ≠ s then F p s else 0) + ∑ s, (if p ≠ s ∧ q ≠ s then F q s else 0) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun s _ => by split_ifs <;> simp
  rw [a4]
  ring

/-- the function of three points that belongs to two pairs with a common point -/
noncomputable def adjK (H : Fin n → Fin n → Fin n → Fin n → ℝ) (i j k : Fin n) : ℝ := H i j i k + H i j j k + H i k j k

theorem adj_sum (H : Fin n → Fin n → Fin n → Fin n → ℝ) (h1 : ∀ p q r s, H p q r s = H q p r s) (h2 : ∀ p q r s, H p q r s = H r s p q) :
    dsum3 (fun p q s => H p q p s) = 2 * ∑ i, ∑ j, ∑ k, inc (adjK H) i j k := by
  have h3 : ∀ p q r s, H p q r s = H p q s r := fun p q r s => by rw [h2, h1, h2]
  have hK : ∀ i j k, symK (adjK H) i j k = symK (adjK H) i k j ∧ symK (adjK H) i j k = symK (adjK H) j i k ∧ symK (adjK H) i j k = symK (adjK H) j k i
      ∧ symK (adjK H) i j k = symK (adjK H) k i j ∧ symK (adjK H) i j k = symK (adjK H) k j i := fun i j k => by unfold symK; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
  set L : Fin n → Fin n → Fin n → ℝ := fun i j k => H i j i k + H j i j k + H k i k j with hL
  have l1 : ∀ i j k, L i j k = L i k j := fun i j k => by rw [hL]; simp only; rw [h2 i j i k, h3 j i j k, h3 k i k j]; ring
  have l2 : ∀ i j k, L i j k = L j i k := fun i j k => by rw [hL]; simp only; rw [h2 k i k j]; ring
  have key : ∀ i j k, i < j → j < k → symK (adjK H) i j k = L i j k := fun i j k a b => by
    rw [symK_inc _ a b, hL]; unfold adjK; simp only
    rw [h1 i j j k, h1 i k j k, h3 k i j k]
  have e1 : dsum3 (symK (adjK H)) = dsum3 L := by
    refine le_antisymm (dsum3_le ?_) (dsum3_le ?_) <;>
    · rintro i j k ⟨hij, hik, hjk⟩
      refine le_of_eq ?_
      obtain ⟨k1, k2, k3, k4, k5⟩ := hK i j k
      have m1 := l1 i j k; have m2 := l2 i j k; have m3 := l1 j i k; have m4 := l2 i k j; have m5 := l1 k i j
      rcases lt_or_gt_of_ne hij with a | a <;> rcases lt_or_gt_of_ne hik with b | b <;> rcases lt_or_gt_of_ne hjk with d | d
      · linarith [key i j k a d]
      · linarith [key i k j b d]
      · exact absurd (a.trans d) (not_lt.mpr b.le)
      · linarith [key k i j b a]
      · linarith [key j i k a b]
      · exact absurd (d.trans a) (not_lt.mpr b.le)
      · linarith [key j k i d b]
      · linarith [key k j i d a]
  have e2 : dsum3 L = 3 * dsum3 fun p q s => H p q p s := by
    rw [hL, dsum3_add (fun i j k => H i j i k + H j i j k) fun i j k => H k i k j, dsum3_add (fun i j k => H i j i k) fun i j k => H j i j k,
      dsum3_swap12 fun p q s => H p q p s, dsum3_312 fun p q s => H p q p s]
    ring
  have e3 := dsum3_symK (adjK H)
  linarith

/-- the sum over all quadruples, sorted by coincidences -/
theorem quad_split (H : Fin n → Fin n → Fin n → Fin n → ℝ) (h1 : ∀ p q r s, H p q r s = H q p r s) (h2 : ∀ p q r s, H p q r s = H r s p q) :
    QS H = ∑ p, ∑ r, H p p r r + 4 * ∑ p, ∑ q with p < q, (∑ r, H p q r r + H p q p q) + 8 * ∑ i, ∑ j, ∑ k, inc (adjK H) i j k
      + 2 * ∑ p, ∑ q with p < q, ∑ r, ∑ s, if Dis4 p q r s then H p q r s else 0 := by
  have h3 : ∀ p q r s, H p q r s = H p q s r := fun p q r s => by rw [h2, h1, h2]
  have a1 : QS H = ∑ p, ∑ r, ∑ s, H p p r s + 2 * ∑ p, ∑ q with p < q, ∑ r, ∑ s, H p q r s :=
    two_split (fun p q => ∑ r, ∑ s, H p q r s) fun p q => sum_congr rfl fun r _ => sum_congr rfl fun s _ => h1 p q r s
  have a2 : ∑ p, ∑ r, ∑ s, H p p r s = ∑ p, ∑ r, H p p r r + 2 * ∑ p, ∑ q with p < q, ∑ r, H p q r r := by
    have b1 : ∀ p, ∑ r, ∑ s, H p p r s = ∑ r, H p p r r + 2 * ∑ r, ∑ s with r < s, H p p r s := fun p => two_split _ fun r s => h3 p p r s
    rw [sum_congr rfl fun p _ => b1 p, sum_add_distrib, ← mul_sum]
    congr 2
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun s _ => sum_congr rfl fun p _ => h2 p p r s
  have a3 : ∑ p, ∑ q with p < q, ∑ r, ∑ s, H p q r s = ∑ p, ∑ q with p < q, (∑ r, H p q r r + H p q p q) + ∑ p, ∑ q with p < q, H p q p q
      + 2 * ∑ p, ∑ q with p < q, ∑ s, (if p ≠ s ∧ q ≠ s then H p q p s + H p q q s else 0) + ∑ p, ∑ q with p < q, ∑ r, ∑ s, if Dis4 p q r s then H p q r s else 0 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun q hq => ?_
    rw [inner_split (mem_filter.mp hq).2.ne (fun r s => H p q r s) fun r s => h3 p q r s]
    ring
  have a4 : 2 * ∑ p, ∑ q with p < q, ∑ s, (if p ≠ s ∧ q ≠ s then H p q p s + H p q q s else 0) = 2 * dsum3 fun p q s => H p q p s := by
    have b1 : ∀ p q, (∑ s, if p ≠ s ∧ q ≠ s then H p q p s + H p q q s else 0) = ∑ s, if q ≠ s ∧ p ≠ s then H q p q s + H q p p s else 0 := fun p q =>
      sum_congr rfl fun s _ => by rw [h1 p q p s, h1 p q q s, add_comm]; exact if_congr and_comm rfl rfl
    rw [two_mul_sum_lt _ b1]
    have b2 : dsum3 (fun p q s => H p q p s) + dsum3 (fun p q s => H q p q s) = ∑ p, ∑ q with q ≠ p, ∑ s, if p ≠ s ∧ q ≠ s then H p q p s + H p q q s else 0 := by
      rw [← dsum3_add]
      unfold dsum3 sum3
      refine sum_congr rfl fun p _ => ?_
      rw [sum_filter]
      refine sum_congr rfl fun q _ => ?_
      by_cases h : q = p
      · rw [if_neg (not_not.mpr h)]; exact sum_eq_zero fun s _ => if_neg fun d => d.1 h.symm
      · rw [if_pos h]
        refine sum_congr rfl fun s _ => ?_
        show (if Distinct3 p q s then H p q p s + H q p q s else 0) = _
        rw [h1 q p q s]
        exact if_congr ⟨fun d => ⟨d.2.1, d.2.2⟩, fun d => ⟨Ne.symm h, d.1, d.2⟩⟩ rfl rfl
    rw [← b2, dsum3_swap12 fun p q s => H p q p s]
    ring
  have a5 := adj_sum H h1 h2
  rw [a4, a5] at a3
  rw [a1, a2, a3]
  simp only [sum_add_distrib]
  ring

/-- the part with four different points -/
theorem quad_le (H : Fin 11 → Fin 11 → Fin 11 → Fin 11 → ℝ) {B : ℝ} (hB : ∀ p q r s, Dis4 p q r s → H p q r s ≤ B) (h0 : 0 ≤ B) :
    ∑ p, ∑ q with p < q, ∑ r, ∑ s, (if Dis4 p q r s then H p q r s else 0) ≤ 7321 * B := by
  have b1 : ∀ p q, (∑ r, ∑ s, if Dis4 p q r s then H p q r s else 0) ≤ 121 * B := fun p q => by
    calc _ ≤ ∑ _r : Fin 11, ∑ _s : Fin 11, B := sum_le_sum fun r _ => sum_le_sum fun s _ => by
            split_ifs with h
            · exact hB _ _ _ _ h
            · exact h0
      _ = _ := by simp; ring
  calc _ ≤ ∑ p : Fin 11, ∑ q with p < q, 121 * B := sum_le_sum fun p _ => sum_le_sum fun q _ => b1 p q
    _ = 55 * (121 * B) := by
      have : ∑ p : Fin 11, ∑ q with p < q, 121 * B = (∑ p : Fin 11, ((univ.filter fun q => p < q).card : ℝ)) * (121 * B) := by
        rw [sum_mul]; exact sum_congr rfl fun p _ => by rw [sum_const, nsmul_eq_mul]
      rw [this, ← Nat.cast_sum]
      congr 1
    _ ≤ _ := by linarith

end HE.N11.Box
