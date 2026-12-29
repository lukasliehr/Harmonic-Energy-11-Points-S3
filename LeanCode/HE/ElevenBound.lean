module

public import HE.ElevenForm
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Bound

/-!
# The local lemma for eleven points: the estimates

`L2 O z B`: the vector `z o`, `o ∈ O`, has the Euclidean norm at most `B`. For a finite family of rows of multipliers the quadratic and the cubic part
of the expansion are estimated by finite sums of the coefficients (`Bnd`), for a vector `x = w + ∑ y_m S_m`.
-/

@[expose] public section

namespace HE.L11

open Finset

variable {N : ℕ} {α : Type}

/-! ## The Euclidean norm -/

/-- The Euclidean norm is at most `B`. -/
structure L2 (O : Finset α) (z : α → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  le : ∑ o ∈ O, z o ^ 2 ≤ B ^ 2

theorem L2.add {O : Finset α} {z z' : α → ℝ} {B B' : ℝ} (h : L2 O z B) (h' : L2 O z' B') : L2 O (fun o => z o + z' o) (B + B') := by
  refine ⟨add_nonneg h.nonneg h'.nonneg, ?_⟩
  have h1 : (∑ o ∈ O, z o * z' o) ^ 2 ≤ (B * B') ^ 2 := by
    refine (sum_mul_sq_le_sq_mul_sq O z z').trans ?_
    rw [mul_pow]
    exact mul_le_mul h.le h'.le (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  have h2 := abs_le_of_sq_le_sq' h1 (mul_nonneg h.nonneg h'.nonneg)
  have h3 : ∑ o ∈ O, (z o + z' o) ^ 2 = ∑ o ∈ O, z o ^ 2 + 2 * ∑ o ∈ O, z o * z' o + ∑ o ∈ O, z' o ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun o _ => by ring
  rw [h3]
  nlinarith [h.le, h'.le, h2.2]

theorem L2.neg {O : Finset α} {z : α → ℝ} {B : ℝ} (h : L2 O z B) : L2 O (fun o => -z o) B :=
  ⟨h.nonneg, by simpa using h.le⟩

theorem L2.mono {O : Finset α} {z : α → ℝ} {B B' : ℝ} (h : L2 O z B) (hB : B ≤ B') : L2 O z B' :=
  ⟨h.nonneg.trans hB, h.le.trans (by gcongr; exact h.nonneg)⟩

theorem L2.congr {O : Finset α} {z z' : α → ℝ} {B : ℝ} (h : L2 O z B) (e : ∀ o ∈ O, z' o = z o) : L2 O z' B :=
  ⟨h.nonneg, by rw [sum_congr rfl fun o ho => by rw [e o ho]]; exact h.le⟩

theorem L2.of_le {O : Finset α} {z z' : α → ℝ} {B : ℝ} (h : L2 O z B) (e : ∀ o ∈ O, |z' o| ≤ z o) : L2 O z' B :=
  ⟨h.nonneg, (sum_le_sum fun o ho => sq_le_sq' (abs_le.1 (e o ho)).1 (abs_le.1 (e o ho)).2).trans h.le⟩

/-! ## The inequality of Cauchy and Schwarz for pairs and for neighbours -/

theorem SE_cs (a b : ℕ → ℕ → ℝ) : SE N (fun i j => a i j * b i j) ^ 2 ≤ SE N (fun i j => a i j ^ 2) * SE N (fun i j => b i j ^ 2) :=
  sum_mul_sq_le_sq_mul_sq _ _ _

theorem cs2 {a b A B A' B' : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hA' : 0 ≤ A') (hB' : 0 ≤ B') (h : a ^ 2 ≤ A * B) (h' : b ^ 2 ≤ A' * B') :
    (a + b) ^ 2 ≤ (A + A') * (B + B') := by
  have h1 : (a * b) ^ 2 ≤ ((A * B' + A' * B) / 2) ^ 2 := by
    have e : (a * b) ^ 2 ≤ (A * B) * (A' * B') := by
      rw [mul_pow]; exact mul_le_mul h h' (sq_nonneg _) (mul_nonneg hA hB)
    nlinarith [sq_nonneg (A * B' - A' * B)]
  have h2 := (abs_le_of_sq_le_sq' h1 (by positivity)).2
  nlinarith

/-- For a number and two families. -/
theorem cs3 (s : Finset ℕ) {r₀ a₀ b₀ : ℝ} {r a b r' a' b' : ℕ → ℝ} (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k)
    (ha' : ∀ k, 0 ≤ a' k) (hb' : ∀ k, 0 ≤ b' k) (h₀ : r₀ ^ 2 = a₀ * b₀) (h : ∀ k, r k ^ 2 = a k * b k) (h' : ∀ k, r' k ^ 2 = a' k * b' k) :
    (r₀ + ∑ k ∈ s, (r k + r' k)) ^ 2 ≤ (a₀ + ∑ k ∈ s, (a k + a' k)) * (b₀ + ∑ k ∈ s, (b k + b' k)) := by
  have h1 := sum_sq_le_sum_mul_sum_of_sq_eq_mul s (fun k _ => ha k) (fun k _ => hb k) fun k _ => h k
  have h2 := sum_sq_le_sum_mul_sum_of_sq_eq_mul s (fun k _ => ha' k) (fun k _ => hb' k) fun k _ => h' k
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have p1 := sum_nonneg fun k (_ : k ∈ s) => ha k
  have p2 := sum_nonneg fun k (_ : k ∈ s) => hb k
  have p3 := sum_nonneg fun k (_ : k ∈ s) => ha' k
  have p4 := sum_nonneg fun k (_ : k ∈ s) => hb' k
  exact cs2 ha₀ hb₀ (add_nonneg p1 p3) (add_nonneg p2 p4) h₀.le (cs2 p1 p2 p3 p4 h1 h2)

/-- The sum of the squares of the coefficients of a pair. -/
noncomputable def Fr (N : ℕ) (e : ℕ → ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := e i j ^ 2 + ∑ k ∈ oth N i j, (f i j k ^ 2 + f j i k ^ 2)

theorem Op_sq_le (e : ℕ → ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) {x : ℕ → ℕ → ℝ} (hx : Sym x) {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    Op N e f x i j ^ 2 ≤ Fr N e f i j * SE N fun i j => x i j ^ 2 := by
  have h1 := cs3 (oth N i j) (r₀ := e i j * x i j) (r := fun k => f i j k * x i k) (r' := fun k => f j i k * x j k) (sq_nonneg (e i j)) (sq_nonneg (x i j))
    (fun k => sq_nonneg (f i j k)) (fun k => sq_nonneg (x i k)) (fun k => sq_nonneg (f j i k)) (fun k => sq_nonneg (x j k)) (mul_pow _ _ _)
    (fun k => mul_pow _ _ _) fun k => mul_pow _ _ _
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact adj_le (y := fun i j => x i j ^ 2) (fun i j => by dsimp only; rw [hx i j]) (fun i j => sq_nonneg _) hi hj hij
  · exact add_nonneg (sq_nonneg _) (sum_nonneg fun k _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The coefficients without signs. -/
def ab1 (e : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := |e i j|
def ab2 (f : ℕ → ℕ → ℕ → ℝ) (i j k : ℕ) : ℝ := |f i j k|

theorem Op_nonneg {e x : ℕ → ℕ → ℝ} {f : ℕ → ℕ → ℕ → ℝ} (he : ∀ i j, 0 ≤ e i j) (hf : ∀ i j k, 0 ≤ f i j k) (hx : ∀ i j, 0 ≤ x i j) (i j : ℕ) :
    0 ≤ Op N e f x i j :=
  add_nonneg (mul_nonneg (he _ _) (hx _ _)) (sum_nonneg fun k _ => add_nonneg (mul_nonneg (hf _ _ _) (hx _ _)) (mul_nonneg (hf _ _ _) (hx _ _)))

/-- The weighted form. -/
theorem Op_sq_le_wt (e : ℕ → ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) (x : ℕ → ℕ → ℝ) {G : ℕ → ℕ → ℝ} (hG : ∀ i j, 0 < G i j) (i j : ℕ) :
    Op N e f x i j ^ 2 ≤ Op N (ab1 e) (ab2 f) G i j * Op N (ab1 e) (ab2 f) (fun i j => x i j ^ 2 / G i j) i j := by
  have a : ∀ u v g : ℝ, 0 < g → (u * v) ^ 2 = |u| * g * (|u| * (v ^ 2 / g)) := by
    intro u v g hg
    have : |u| * g * (|u| * (v ^ 2 / g)) = |u| ^ 2 * v ^ 2 := by field_simp
    rw [this, sq_abs, mul_pow]
  have n1 : ∀ u g : ℝ, 0 < g → 0 ≤ |u| * g := fun u g hg => mul_nonneg (abs_nonneg _) hg.le
  have n2 : ∀ u v g : ℝ, 0 < g → 0 ≤ |u| * (v ^ 2 / g) := fun u v g hg => mul_nonneg (abs_nonneg _) (div_nonneg (sq_nonneg _) hg.le)
  exact cs3 (oth N i j) (n1 _ _ (hG _ _)) (n2 _ _ _ (hG _ _)) (fun k => n1 _ _ (hG _ _)) (fun k => n2 _ _ _ (hG _ _)) (fun k => n1 _ _ (hG _ _))
    (fun k => n2 _ _ _ (hG _ _)) (a _ _ _ (hG _ _)) (fun k => a _ _ _ (hG _ _)) fun k => a _ _ _ (hG _ _)

/-! ## The quadratic part -/

/-- The part on `w`, with a weighted test for the matrices without signs. -/
theorem quad_ww {O : Finset α} {e : α → ℕ → ℕ → ℝ} {h : α → ℕ → ℕ → ℕ → ℝ} (he : ∀ o, Sym (e o)) (hh : ∀ o i j k, h o i j k = h o i k j)
    {G : ℕ → ℕ → ℝ} (hG : ∀ i j, 0 < G i j) (hGs : Sym G) {q : ℝ} (hq : 0 ≤ q)
    (hT : ∀ i j, i < N → j < N → i < j → ∑ o ∈ O, Op N (ab1 (e o)) (ab2 (h o)) (Op N (ab1 (e o)) (ab2 (h o)) G) i j ≤ q ^ 2 * G i j)
    {w : ℕ → ℕ → ℝ} (hw : Sym w) {W : ℝ} (hW : 0 ≤ W) (h1 : SE N (fun i j => w i j ^ 2) ≤ W ^ 2) :
    L2 O (fun o => SE N fun i j => w i j * Op N (e o) (h o) w i j) (q * W ^ 2) := by
  refine ⟨by positivity, ?_⟩
  have hwG : Sym fun i j => w i j ^ 2 / G i j := fun i j => by dsimp only; rw [hw i j, hGs i j]
  have hsum : ∑ o ∈ O, SE N (fun i j => Op N (e o) (h o) w i j ^ 2) ≤ q ^ 2 * W ^ 2 := by
    have h2 : ∀ o ∈ O, SE N (fun i j => Op N (e o) (h o) w i j ^ 2)
        ≤ SE N fun i j => w i j ^ 2 / G i j * Op N (ab1 (e o)) (ab2 (h o)) (Op N (ab1 (e o)) (ab2 (h o)) G) i j := by
      intro o _
      have hs : Sym (ab1 (e o)) := fun i j => by unfold ab1; rw [he o i j]
      refine (SE_le fun i j _ _ _ => Op_sq_le_wt (e o) (h o) w hG i j).trans (le_of_eq ?_)
      rw [SE_op hwG (Op_symm hs hGs _) (ab2 (h o))]
      have : (fun i j k => ab2 (h o) i k j) = ab2 (h o) := by funext i j k; unfold ab2; rw [hh o i j k]
      rw [this]
    refine (sum_le_sum h2).trans ?_
    rw [← SE_sum]
    calc SE N (fun i j => ∑ o ∈ O, w i j ^ 2 / G i j * Op N (ab1 (e o)) (ab2 (h o)) (Op N (ab1 (e o)) (ab2 (h o)) G) i j)
        ≤ SE N fun i j => q ^ 2 * w i j ^ 2 := by
          refine SE_le fun i j hi hj hij => ?_
          rw [← mul_sum]
          refine (mul_le_mul_of_nonneg_left (hT i j hi hj hij) (div_nonneg (sq_nonneg _) (hG i j).le)).trans (le_of_eq ?_)
          have := (hG i j).ne'
          field_simp
      _ = q ^ 2 * SE N fun i j => w i j ^ 2 := SE_mul _ _
      _ ≤ q ^ 2 * W ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  have h0 : 0 ≤ SE N fun i j => w i j ^ 2 := SE_nonneg fun _ _ => sq_nonneg _
  calc ∑ o ∈ O, (SE N fun i j => w i j * Op N (e o) (h o) w i j) ^ 2
      ≤ ∑ o ∈ O, SE N (fun i j => w i j ^ 2) * SE N (fun i j => Op N (e o) (h o) w i j ^ 2) := sum_le_sum fun o _ => SE_cs _ _
    _ = SE N (fun i j => w i j ^ 2) * ∑ o ∈ O, SE N (fun i j => Op N (e o) (h o) w i j ^ 2) := (mul_sum _ _ _).symm
    _ ≤ W ^ 2 * (q ^ 2 * W ^ 2) := mul_le_mul h1 hsum (sum_nonneg fun o _ => SE_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ = (q * W ^ 2) ^ 2 := by ring

/-- The mixed part. -/
theorem quad_wy {O : Finset α} {n : ℕ} {z : α → ℕ → ℕ → ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q)
    (hT : ∑ o ∈ O, ∑ m ∈ range n, SE N (fun i j => z o m i j ^ 2) ≤ q ^ 2)
    {w : ℕ → ℕ → ℝ} {W : ℝ} (hW : 0 ≤ W) (h1 : SE N (fun i j => w i j ^ 2) ≤ W ^ 2)
    {y : ℕ → ℝ} {Y : ℝ} (hY : 0 ≤ Y) (h2 : ∑ m ∈ range n, y m ^ 2 ≤ Y ^ 2) :
    L2 O (fun o => ∑ m ∈ range n, y m * SE N fun i j => w i j * z o m i j) (q * W * Y) := by
  refine ⟨by positivity, ?_⟩
  have h3 : ∀ o ∈ O, (∑ m ∈ range n, y m * SE N fun i j => w i j * z o m i j) ^ 2 ≤ Y ^ 2 * (W ^ 2 * ∑ m ∈ range n, SE N fun i j => z o m i j ^ 2) := by
    intro o _
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul h2 ?_ (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    rw [mul_sum]
    exact sum_le_sum fun m _ => (SE_cs _ _).trans (mul_le_mul_of_nonneg_right h1 (SE_nonneg fun _ _ => sq_nonneg _))
  refine (sum_le_sum h3).trans ?_
  rw [← mul_sum, ← mul_sum]
  calc Y ^ 2 * (W ^ 2 * ∑ o ∈ O, ∑ m ∈ range n, SE N fun i j => z o m i j ^ 2) ≤ Y ^ 2 * (W ^ 2 * q ^ 2) := by gcongr
    _ = (q * W * Y) ^ 2 := by ring

/-- The part on `y`. -/
theorem quad_yy {O : Finset α} {n : ℕ} {b : α → ℕ → ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) (hT : ∑ o ∈ O, ∑ m ∈ range n, ∑ l ∈ range n, b o m l ^ 2 ≤ q ^ 2)
    {y : ℕ → ℝ} {Y : ℝ} (hY : 0 ≤ Y) (h2 : ∑ m ∈ range n, y m ^ 2 ≤ Y ^ 2) :
    L2 O (fun o => ∑ m ∈ range n, y m * ∑ l ∈ range n, y l * b o m l) (q * Y ^ 2) := by
  refine ⟨by positivity, ?_⟩
  have h3 : ∀ o ∈ O, (∑ m ∈ range n, y m * ∑ l ∈ range n, y l * b o m l) ^ 2 ≤ Y ^ 2 * (Y ^ 2 * ∑ m ∈ range n, ∑ l ∈ range n, b o m l ^ 2) := by
    intro o _
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul h2 ?_ (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
    rw [mul_sum]
    exact sum_le_sum fun m _ => (sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_mul_of_nonneg_right h2 (sum_nonneg fun _ _ => sq_nonneg _))
  refine (sum_le_sum h3).trans ?_
  rw [← mul_sum, ← mul_sum]
  calc Y ^ 2 * (Y ^ 2 * ∑ o ∈ O, ∑ m ∈ range n, ∑ l ∈ range n, b o m l ^ 2) ≤ Y ^ 2 * (Y ^ 2 * q ^ 2) := by gcongr
    _ = (q * Y ^ 2) ^ 2 := by ring

/-- The cubic part. -/
theorem cubic_le {O : Finset α} {C : α → ℕ → ℕ → ℝ} {B : ℝ} (hC : ∀ i j, i < N → j < N → i < j → L2 O (fun o => C o i j) B) (hB : 0 ≤ B)
    {x : ℕ → ℕ → ℝ} {r : ℝ} (h1 : SE N (fun i j => x i j ^ 2) ≤ r ^ 2) :
    L2 O (fun o => SE N fun i j => x i j ^ 2 * C o i j) (r ^ 2 * B) := by
  refine ⟨by positivity, ?_⟩
  have h0 : 0 ≤ SE N fun i j => x i j ^ 2 := SE_nonneg fun _ _ => sq_nonneg _
  have h3 : ∀ o ∈ O, (SE N fun i j => x i j ^ 2 * C o i j) ^ 2 ≤ r ^ 2 * SE N fun i j => x i j ^ 2 * C o i j ^ 2 := by
    intro o _
    refine (sum_sq_le_sum_mul_sum_of_sq_eq_mul (Ed N) (f := fun e => x e.1 e.2 ^ 2) (g := fun e => x e.1 e.2 ^ 2 * C o e.1 e.2 ^ 2)
      (fun _ _ => sq_nonneg _) (fun _ _ => by positivity) fun e _ => by ring).trans ?_
    exact mul_le_mul_of_nonneg_right h1 (sum_nonneg fun _ _ => by positivity)
  refine (sum_le_sum h3).trans ?_
  rw [← mul_sum, ← SE_sum]
  have h4 : SE N (fun i j => ∑ o ∈ O, x i j ^ 2 * C o i j ^ 2) ≤ r ^ 2 * B ^ 2 := by
    calc SE N (fun i j => ∑ o ∈ O, x i j ^ 2 * C o i j ^ 2) ≤ SE N fun i j => B ^ 2 * x i j ^ 2 := by
          refine SE_le fun i j hi hj hij => ?_
          rw [← mul_sum, mul_comm]
          exact mul_le_mul_of_nonneg_right (hC i j hi hj hij).le (sq_nonneg _)
      _ = B ^ 2 * SE N fun i j => x i j ^ 2 := SE_mul _ _
      _ ≤ B ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = r ^ 2 * B ^ 2 := mul_comm _ _
  calc r ^ 2 * SE N (fun i j => ∑ o ∈ O, x i j ^ 2 * C o i j ^ 2) ≤ r ^ 2 * (r ^ 2 * B ^ 2) := mul_le_mul_of_nonneg_left h4 (sq_nonneg _)
    _ = (r ^ 2 * B) ^ 2 := by ring

end HE.L11
