import N11.Box
import HE.Final

/-!
# Covering by boxes: the common statement for all parts of the case distinction for 11 points

A box is a pair of functions `lo hi : ℕ → ℕ` of the pair number `pr i j = i + j (j - 1) / 2` (`i < j`); it contains the configurations with
`lo (pr i j) ≤ 2^23 (1 + t_ij) ≤ hi (pr i j)`. `Cov P lo hi`: every minimizer in the box satisfies `P`, a property that does not depend on the
order of the points (`Inv P`). Rules: `Cov.cert` (a certificate), `Cov.perm` (relabelling), `Cov.join` (two boxes that overlap in one pair), `Cov.mono` (a smaller box), `Cov.self` (the box where `P` holds by definition).
-/

namespace HE.N11.Cover

open HE HE.N11.Box Finset

abbrev Conf := Fin 11 → Fin 4 → ℝ

/-- the box with the ends `lo, hi` (units of `2^-23` for `1 + t`) -/
def InF (lo hi : ℕ → ℕ) (x : Conf) : Prop :=
  ∀ i j : Fin 11, i < j → (lo (Box.pr i j) : ℝ) ≤ 2 ^ 23 * (1 + dt (x i) (x j)) ∧ 2 ^ 23 * (1 + dt (x i) (x j)) ≤ (hi (Box.pr i j) : ℝ)

/-- a property of configurations that does not depend on the order of the points -/
def Inv (P : Conf → Prop) : Prop := ∀ (x : Conf) (σ : Equiv.Perm (Fin 11)), P (fun i => x (σ i)) → P x

/-- **every minimizer in the box satisfies `P`** -/
def Cov (P : Conf → Prop) (lo hi : ℕ → ℕ) : Prop := ∀ x : Conf, IsMinimizer x → InF lo hi x → P x

theorem minimizer_perm {x : Conf} (h : IsMinimizer x) (σ : Equiv.Perm (Fin 11)) : IsMinimizer fun i => x (σ i) := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun i => h1 (σ i), h2.comp σ.injective, fun y hy hi => by rw [energy_perm]; exact h3 y hy hi⟩

/-- the pair number without order -/
def pr' (i j : ℕ) : ℕ := if i < j then Box.pr i j else Box.pr j i

/-- the number of the pair `p i, p j`, for the pair number `a` of `i < j` -/
def movePair (p : ℕ → ℕ) (i j : ℕ) : ℕ := pr' (p i) (p j)

theorem Cov.mono {P : Conf → Prop} {lo hi lo' hi' : ℕ → ℕ} (h : Cov P lo hi) (h1 : ∀ a, a < 55 → lo a ≤ lo' a) (h2 : ∀ a, a < 55 → hi' a ≤ hi a) : Cov P lo' hi' := by
  intro x hx hb
  refine h x hx fun i j hij => ?_
  have ha : Box.pr i j < 55 := by revert i j; decide
  obtain ⟨b1, b2⟩ := hb i j hij
  have c1 : (lo (Box.pr i j) : ℝ) ≤ lo' (Box.pr i j) := by exact_mod_cast h1 _ ha
  have c2 : (hi' (Box.pr i j) : ℝ) ≤ hi (Box.pr i j) := by exact_mod_cast h2 _ ha
  exact ⟨c1.trans b1, b2.trans c2⟩

/-- **Join.** Two boxes that overlap in the pair `e` cover the box with the union of the intervals of `e` and the intersection of all others. -/
theorem Cov.join {P : Conf → Prop} {l1 h1 l2 h2 lo hi : ℕ → ℕ} (c1 : Cov P l1 h1) (c2 : Cov P l2 h2) (e : ℕ) (he : l2 e ≤ h1 e)
    (hlo : ∀ a, a < 55 → l1 a ≤ lo a) (hhi : ∀ a, a < 55 → h2 a ≥ hi a) (hlo' : ∀ a, a < 55 → a ≠ e → l2 a ≤ lo a) (hhi' : ∀ a, a < 55 → a ≠ e → hi a ≤ h1 a) : Cov P lo hi := by
  intro x hx hb
  by_cases hc : ∀ i j : Fin 11, i < j → Box.pr i j = e → 2 ^ 23 * (1 + dt (x i) (x j)) ≤ (h1 e : ℝ)
  · refine c1 x hx fun i j hij => ?_
    have ha : Box.pr i j < 55 := by revert i j; decide
    obtain ⟨b1, b2⟩ := hb i j hij
    refine ⟨(show (l1 _ : ℝ) ≤ lo _ by exact_mod_cast hlo _ ha).trans b1, ?_⟩
    by_cases h : Box.pr i j = e
    · rw [h]; exact hc i j hij h
    · exact b2.trans (by exact_mod_cast hhi' _ ha h)
  · push_neg at hc
    obtain ⟨i0, j0, hij0, e0, hc⟩ := hc
    refine c2 x hx fun i j hij => ?_
    have ha : Box.pr i j < 55 := by revert i j; decide
    obtain ⟨b1, b2⟩ := hb i j hij
    refine ⟨?_, b2.trans (by exact_mod_cast hhi _ ha)⟩
    by_cases h : Box.pr i j = e
    · have inj : ∀ i j i' j' : Fin 11, i < j → i' < j' → Box.pr i j = Box.pr i' j' → i = i' ∧ j = j' := by decide +kernel
      obtain ⟨r1, r2⟩ := inj i j i0 j0 hij hij0 (h.trans e0.symm)
      rw [r1, r2, e0]
      exact (show (l2 e : ℝ) ≤ h1 e by exact_mod_cast he).trans hc.le
    · exact (show (l2 _ : ℝ) ≤ lo _ by exact_mod_cast hlo' _ ha h).trans b1

/-- **Relabelling.** If the box `lo', hi'` at the pair `i j` is contained in the box `lo, hi` at the pair `σ i, σ j`, for all pairs, then it is covered, too. -/
theorem Cov.perm {P : Conf → Prop} (hP : Inv P) {lo hi lo' hi' : ℕ → ℕ} (c : Cov P lo hi) (σ : Equiv.Perm (Fin 11))
    (h : ∀ i j : Fin 11, i < j → lo (Box.pr i j) ≤ lo' (pr' (σ i) (σ j)) ∧ hi' (pr' (σ i) (σ j)) ≤ hi (Box.pr i j)) : Cov P lo' hi' := by
  intro x hx hb
  refine hP x σ (c _ (minimizer_perm hx σ) fun i j hij => ?_)
  have hne : σ i ≠ σ j := fun e => hij.ne (σ.injective e)
  have key : (lo' (pr' (σ i) (σ j)) : ℝ) ≤ 2 ^ 23 * (1 + dt (x (σ i)) (x (σ j))) ∧ 2 ^ 23 * (1 + dt (x (σ i)) (x (σ j))) ≤ (hi' (pr' (σ i) (σ j)) : ℝ) := by
    unfold pr'
    rcases lt_or_gt_of_ne hne with a | a
    · rw [if_pos (show ((σ i : Fin 11) : ℕ) < σ j from a)]; exact hb _ _ a
    · rw [if_neg (show ¬ ((σ i : Fin 11) : ℕ) < σ j from a.asymm), dt_comm]; exact hb _ _ a
  obtain ⟨h1, h2⟩ := h i j hij
  exact ⟨(show (lo _ : ℝ) ≤ lo' _ by exact_mod_cast h1).trans key.1, key.2.trans (by exact_mod_cast h2)⟩

/-- the ends of the box of a certificate -/
noncomputable def bLo (bx a : ℕ) : ℕ := dg 24 bx (48 * a) - dg 24 bx (48 * a + 24)
noncomputable def bHi (bx a : ℕ) : ℕ := dg 24 bx (48 * a) + dg 24 bx (48 * a + 24)

/-- **A certificate covers its box**, if its bound is above the energy of the minimizers. -/
theorem Cov.cert (P : Conf → Prop) {C : Cert} {tgt : ℕ} (hck : check0 C tgt = true) (hu : ∀ x : Conf, IsMinimizer x → energy x < (tgt : ℝ) / 2 ^ 142) : Cov P (bLo C.bx) (bHi C.bx) := by
  intro x hx hb
  refine absurd (box_energy hck hx fun i j hij => ?_) (not_le.mpr (hu x hx))
  obtain ⟨b1, b2⟩ := hb i j hij
  have hc : boxOk C i j := by
    have := hck
    unfold check0 check at this
    exact (par_of C ((Bool.and_eq_true _ _).mp this).1).2 i j hij j.2
  unfold bLo at b1
  unfold bHi at b2
  rw [Nat.cast_sub (show dg 24 C.bx (48 * Box.pr i j + 24) ≤ dg 24 C.bx (48 * Box.pr i j) from hc.1)] at b1
  push_cast at b2
  rw [abs_le]
  constructor
  · show -((dg 24 C.bx (48 * Box.pr i j + 24) : ℕ) : ℝ) ≤ _ - ((dg 24 C.bx (48 * Box.pr i j) : ℕ) : ℝ)
    linarith
  · show _ - ((dg 24 C.bx (48 * Box.pr i j) : ℕ) : ℝ) ≤ ((dg 24 C.bx (48 * Box.pr i j + 24) : ℕ) : ℝ)
    linarith

/-- the box where the local theorem works -/
theorem Cov.self (lo hi : ℕ → ℕ) : Cov (fun x => ∃ σ : Equiv.Perm (Fin 11), InF lo hi fun i => x (σ i)) lo hi := fun _ _ hb => ⟨1, hb⟩
theorem inv_self (lo hi : ℕ → ℕ) : Inv fun x => ∃ σ : Equiv.Perm (Fin 11), InF lo hi fun i => x (σ i) := by
  rintro x τ ⟨σ, h⟩
  exact ⟨σ.trans τ, h⟩

end HE.N11.Cover
