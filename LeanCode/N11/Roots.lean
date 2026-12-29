import N11.CoverSound
import N11.Enum.Main

/-!
# The root boxes cover all minimizers

`Typ x`: all inner products of different points are in `[-.95, .42]`, and the graph with the edges `t < -1/2` has no triangle, no two points with three common
neighbours, and all degrees between 1 and 4. `root_cover`: if the boxes of all roots are covered, then `P x` holds for every minimizer with `Typ x`.
-/

namespace HE.N11.Dag

open HE HE.N11.Cover Finset

/-- the edges of a configuration -/
def Eg (x : Conf) (i j : Fin 11) : Prop := i ≠ j ∧ dt (x i) (x j) < -1 / 2

/-- the configurations that are treated with boxes -/
structure Typ (x : Conf) : Prop where
  lo : ∀ i j, i ≠ j → -19 / 20 ≤ dt (x i) (x j)
  hi : ∀ i j, i ≠ j → dt (x i) (x j) ≤ 21 / 50
  gr : Gr (Eg x)

theorem wl_fd (w a : ℕ) : wl w a = fd w a % 2 ^ 24 := (Nat.mod_mod_of_dvd _ (by norm_num)).symm
theorem wu_fd (w a : ℕ) : wu w a = fd w a / 2 ^ 24 := by
  unfold wu fd
  rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 24]
  omega

theorem rootF_cases (r a : ℕ) : (r.testBit (55 + a) = true ∧ rootF r a = 0x4a3d70066666) ∨ (r.testBit (55 + a) ≠ true ∧ r.testBit a = true ∧ rootF r a = 0xc00000066666) ∨
    (r.testBit (55 + a) ≠ true ∧ r.testBit a ≠ true ∧ rootF r a = 0x4a3d70400000) := by
  have h : rootF r a = Nat.rec (Nat.rec 0x4a3d70400000 (fun _ _ => 0xc00000066666) (bt r a)) (fun _ _ => 0x4a3d70066666) (bt r (55 + a)) := rfl
  rcases bt_cases r (55 + a) with h1 | h1
  · have n1 : r.testBit (55 + a) ≠ true := fun h2 => by rw [← bt_iff, h1] at h2; exact absurd h2 (by norm_num)
    rcases bt_cases r a with h2 | h2
    · exact Or.inr (Or.inr ⟨n1, fun h3 => by rw [← bt_iff, h2] at h3; exact absurd h3 (by norm_num), by rw [h, h1, h2]; rfl⟩)
    · exact Or.inr (Or.inl ⟨n1, (bt_iff _ _).1 h2, by rw [h, h1, h2]; rfl⟩)
  · exact Or.inl ⟨(bt_iff _ _).1 h1, by rw [h, h1]; rfl⟩

theorem rootW_eq (r : ℕ) : rootW r = W (rootF r) 55 := by
  have h : ∀ n, (Nat.rec 0 (fun a s => Nat.add s (Nat.shiftLeft (rootF r a) (Nat.mul 48 a))) n : ℕ) = W (rootF r) n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show (Nat.rec 0 _ n : ℕ) + (rootF r n) <<< (48 * n) = _
      rw [ih, W, Nat.shiftLeft_eq]
  exact h 55

theorem root_fd (r : ℕ) : ∀ a < 55, fd (rootW r) a = rootF r a := fun a ha => by
  rw [rootW_eq]
  refine fd_W (fun b _ => ?_) a ha
  rcases rootF_cases r b with h | h | h
  · rw [h.2]; norm_num
  · rw [h.2.2]; norm_num
  · rw [h.2.2]; norm_num

theorem pn_eq : ∀ i j : Fin 11, i < j → pn i j = Box.pr i j ∧ Box.pr i j < 55 := by decide +kernel

/-- **If the boxes of all roots are covered, then `P` holds for all minimizers of the type `Typ`.** -/
theorem root_cover {P : Conf → Prop} (hP : Inv P) (hr : ∀ r ∈ Enum.rs, CovW P (rootW r)) {x : Conf} (hx : IsMinimizer x) (ht : Typ x) : P x := by
  obtain ⟨r, h1, σ, h2⟩ := Enum.roots ht.gr
  refine hP x σ (hr r h1 _ (minimizer_perm hx σ) fun i j hij => ?_)
  obtain ⟨p1, p2⟩ := pn_eq i j hij
  have hne : σ i ≠ σ j := fun e => hij.ne (σ.injective e)
  have t1 := ht.lo _ _ hne
  have t2 := ht.hi _ _ hne
  obtain ⟨g1, g2⟩ := h2 i j hij
  rw [p1] at g1 g2
  show ((wl (rootW r) (Box.pr i j) : ℕ) : ℝ) ≤ _ ∧ _ ≤ ((2 ^ 24 - wu (rootW r) (Box.pr i j) : ℕ) : ℝ)
  rw [wl_fd, wu_fd, root_fd r _ p2]
  rcases rootF_cases r (Box.pr i j) with ⟨-, h⟩ | ⟨-, h3, h⟩ | ⟨h3, h4, h⟩
  · rw [h]
    norm_num
    constructor <;> linarith
  · have := (g1 h3).2
    rw [h]
    norm_num
    constructor <;> linarith
  · have : -1 / 2 ≤ dt (x (σ i)) (x (σ j)) := by
      by_contra h5
      exact (g2 ⟨hne, not_le.1 h5⟩).elim h4 h3
    rw [h]
    norm_num
    constructor <;> linarith

end HE.N11.Dag
