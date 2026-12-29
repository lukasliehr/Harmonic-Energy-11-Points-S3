module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The local lemma for eleven points: the expansion of the balance equations

The points have the numbers `0, …, N - 1`, functions of pairs are symmetric matrices `ℕ → ℕ → ℝ`, and `SE N g` is the sum over the pairs
`i < j`. For a row of multipliers `κ i k`, the sum of the balance equations is a sum over the pairs, and with `t = c + x`, `P = 1 / (1 - c)` it is a
sum of a constant, a linear form, a quadratic form and a cubic remainder in `x` (`master`).
-/

@[expose] public section

namespace HE.L11

open Finset

/-- The numbers below `N` except `i` and `j`. -/
def oth (N i j : ℕ) : Finset ℕ := (range N).filter fun k => k ≠ i ∧ k ≠ j

/-- The pairs `i < j`. -/
def Ed (N : ℕ) : Finset (ℕ × ℕ) := (range N ×ˢ range N).filter fun e => e.1 < e.2

/-- The sum over the pairs. -/
noncomputable def SE (N : ℕ) (g : ℕ → ℕ → ℝ) : ℝ := ∑ e ∈ Ed N, g e.1 e.2

/-- Symmetric functions of pairs. -/
def Sym (x : ℕ → ℕ → ℝ) : Prop := ∀ i j, x i j = x j i

variable {N : ℕ}

theorem SE_eq (g : ℕ → ℕ → ℝ) : SE N g = ∑ i ∈ range N, ∑ j ∈ range N, if i < j then g i j else 0 := by
  rw [SE, Ed, sum_filter, sum_product]

theorem SE_congr {g h : ℕ → ℕ → ℝ} (H : ∀ i j, i < N → j < N → i < j → g i j = h i j) : SE N g = SE N h := by
  refine sum_congr rfl fun e he => ?_
  rw [Ed, mem_filter, mem_product, mem_range, mem_range] at he
  exact H _ _ he.1.1 he.1.2 he.2

theorem SE_le {g h : ℕ → ℕ → ℝ} (H : ∀ i j, i < N → j < N → i < j → g i j ≤ h i j) : SE N g ≤ SE N h := by
  refine sum_le_sum fun e he => ?_
  rw [Ed, mem_filter, mem_product, mem_range, mem_range] at he
  exact H _ _ he.1.1 he.1.2 he.2

theorem SE_nonneg {g : ℕ → ℕ → ℝ} (H : ∀ i j, 0 ≤ g i j) : 0 ≤ SE N g := sum_nonneg fun _ _ => H _ _

theorem SE_add (g h : ℕ → ℕ → ℝ) : SE N (fun i j => g i j + h i j) = SE N g + SE N h := sum_add_distrib

theorem SE_mul (a : ℝ) (g : ℕ → ℕ → ℝ) : SE N (fun i j => a * g i j) = a * SE N g := (mul_sum _ _ _).symm

theorem SE_sum {α : Type} (s : Finset α) (g : α → ℕ → ℕ → ℝ) : SE N (fun i j => ∑ a ∈ s, g a i j) = ∑ a ∈ s, SE N (g a) := sum_comm

/-- The sum over the ordered pairs. -/
theorem sum_ordered (g : ℕ → ℕ → ℝ) : ∑ i ∈ range N, ∑ j ∈ (range N).filter (· ≠ i), g i j = SE N fun i j => g i j + g j i := by
  rw [SE_add, SE_eq, SE_eq, sum_comm (s := range N) (t := range N) (f := fun i j => if i < j then g j i else 0), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · rw [if_pos h.ne', if_pos h, if_neg h.not_gt, add_zero]
  · subst h; simp
  · rw [if_pos h.ne, if_neg h.not_gt, if_pos h, zero_add]

/-- Exchange of the last two indices. -/
theorem sum_triple (T : ℕ → ℕ → ℕ → ℝ) : ∑ i ∈ range N, ∑ j ∈ (range N).filter (· ≠ i), ∑ k ∈ oth N i j, T i j k
    = ∑ i ∈ range N, ∑ j ∈ (range N).filter (· ≠ i), ∑ k ∈ oth N i j, T i k j := by
  have h : ∀ T : ℕ → ℕ → ℕ → ℝ, ∀ i, ∑ j ∈ (range N).filter (· ≠ i), ∑ k ∈ oth N i j, T i j k
      = ∑ j ∈ range N, ∑ k ∈ range N, if j ≠ i ∧ k ≠ i ∧ k ≠ j then T i j k else 0 := by
    intro T i
    rw [sum_filter]
    refine sum_congr rfl fun j _ => ?_
    unfold oth
    rw [sum_filter]
    by_cases hj : j ≠ i
    · rw [if_pos hj]; exact sum_congr rfl fun k _ => by simp [hj]
    · rw [if_neg hj]; exact (sum_eq_zero fun k _ => by simp [hj]).symm
  refine sum_congr rfl fun i _ => ?_
  rw [h, h (fun i j k => T i k j), sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  exact if_congr ⟨fun h => ⟨h.2.1, h.1, h.2.2.symm⟩, fun h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩ rfl rfl

theorem oth_comm (i j : ℕ) : oth N i j = oth N j i := by
  unfold oth
  exact filter_congr fun k _ => and_comm

/-- The sum over `k ≠ i` is the term for `j` and the sum over the others. -/
theorem sum_ne (f : ℕ → ℝ) {i j : ℕ} (hj : j < N) (hij : j ≠ i) : ∑ k ∈ (range N).filter (· ≠ i), f k = f j + ∑ k ∈ oth N i j, f k := by
  rw [← add_sum_erase _ f (mem_filter.2 ⟨mem_range.2 hj, hij⟩)]
  congr 1
  refine sum_congr ?_ fun _ _ => rfl
  unfold oth
  ext k
  simp only [mem_erase, mem_filter]
  tauto

/-! ## Linear maps that connect neighbouring pairs -/

/-- The linear map with the diagonal `e` and the entries `f i j k` for the pairs `ij`, `ik`. -/
noncomputable def Op (N : ℕ) (e : ℕ → ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) (x : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  e i j * x i j + ∑ k ∈ oth N i j, (f i j k * x i k + f j i k * x j k)

theorem Op_symm {e x : ℕ → ℕ → ℝ} (he : Sym e) (hx : Sym x) (f : ℕ → ℕ → ℕ → ℝ) : Sym (Op N e f x) := by
  intro i j
  unfold Op
  rw [he i j, hx i j, oth_comm]
  congr 1
  exact sum_congr rfl fun k _ => add_comm _ _

theorem Op_add (e : ℕ → ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) (x y : ℕ → ℕ → ℝ) (i j : ℕ) :
    Op N e f (fun i j => x i j + y i j) i j = Op N e f x i j + Op N e f y i j := by
  unfold Op
  rw [add_add_add_comm, ← sum_add_distrib, ← mul_add]
  congr 1
  exact sum_congr rfl fun k _ => by ring

theorem Op_mul (e : ℕ → ℕ → ℝ) (f : ℕ → ℕ → ℕ → ℝ) (a : ℝ) (x : ℕ → ℕ → ℝ) (i j : ℕ) :
    Op N e f (fun i j => a * x i j) i j = a * Op N e f x i j := by
  unfold Op
  rw [mul_add, mul_sum]
  congr 1
  · ring
  · exact sum_congr rfl fun k _ => by ring

/-- The transposed map. -/
theorem SE_op {e x z : ℕ → ℕ → ℝ} (hx : Sym x) (hz : Sym z) (f : ℕ → ℕ → ℕ → ℝ) :
    SE N (fun i j => z i j * Op N e f x i j) = SE N fun i j => x i j * Op N e (fun i j k => f i k j) z i j := by
  have h : ∀ (f : ℕ → ℕ → ℕ → ℝ) (x z : ℕ → ℕ → ℝ), Sym z → SE N (fun i j => z i j * Op N e f x i j)
      = SE N (fun i j => e i j * x i j * z i j) + ∑ i ∈ range N, ∑ j ∈ (range N).filter (· ≠ i), ∑ k ∈ oth N i j, z i j * f i j k * x i k := by
    intro f x z hz
    rw [sum_ordered, ← SE_add]
    refine SE_congr fun i j _ _ _ => ?_
    unfold Op
    rw [oth_comm j i, ← sum_add_distrib, mul_add, mul_sum]
    congr 1
    · ring
    · exact sum_congr rfl fun k _ => by rw [hz j i]; ring
  rw [h f x z hz, h _ z x hx, sum_triple fun i j k => z i j * f i j k * x i k]
  congr 1
  · exact SE_congr fun i j _ _ _ => by ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- A pair and its neighbours are different pairs. -/
theorem adj_le {y : ℕ → ℕ → ℝ} (hy : Sym y) (h0 : ∀ i j, 0 ≤ y i j) {i j : ℕ} (hi : i < N) (hj : j < N) (hij : i ≠ j) :
    y i j + ∑ k ∈ oth N i j, (y i k + y j k) ≤ SE N y := by
  have h2 : ∑ p ∈ range N, ∑ q ∈ (range N).filter (· ≠ p), y p q = 2 * SE N y := by
    rw [sum_ordered, ← SE_mul]
    exact SE_congr fun i j _ _ _ => by rw [hy j i]; ring
  have h3 : ∑ p ∈ range N, ∑ q ∈ (range N).filter (· ≠ p), y p q
      = ∑ q ∈ (range N).filter (· ≠ i), y i q + (∑ q ∈ (range N).filter (· ≠ j), y j q
        + ∑ p ∈ oth N i j, ∑ q ∈ (range N).filter (· ≠ p), y p q) := by
    rw [← add_sum_erase _ _ (mem_range.2 hi), ← sum_ne (fun p => ∑ q ∈ (range N).filter (· ≠ p), y p q) hj hij.symm]
    congr 1
    refine sum_congr ?_ fun _ _ => rfl
    ext k
    simp only [mem_erase, mem_filter]
    tauto
  have h4 : ∑ p ∈ oth N i j, (y p i + y p j) ≤ ∑ p ∈ oth N i j, ∑ q ∈ (range N).filter (· ≠ p), y p q := by
    refine sum_le_sum fun p hp => ?_
    rw [oth, mem_filter] at hp
    rw [sum_ne (y p) hi hp.2.1.symm]
    have : y p j ≤ ∑ q ∈ oth N p i, y p q :=
      single_le_sum (f := fun q => y p q) (fun _ _ => h0 _ _) (mem_filter.2 ⟨mem_range.2 hj, hp.2.2.symm, hij.symm⟩)
    linarith
  rw [sum_ne (y i) hj hij.symm, sum_ne (y j) hi hij, h2] at h3
  have h5 : ∑ p ∈ oth N i j, (y p i + y p j) = ∑ k ∈ oth N i j, (y i k + y j k) := sum_congr rfl fun k _ => by rw [hy k i, hy k j]
  rw [h5] at h4
  rw [oth_comm j i, hy j i] at h3
  rw [sum_add_distrib] at h4 ⊢
  linarith

/-! ## The balance equations -/

/-- The numbers of a row `κ` for a pair. -/
def sK (κ : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := κ i j + κ j i
noncomputable def UK (N : ℕ) (κ c : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := ∑ k ∈ oth N i j, (κ i k - κ j k) * (c j k - c i k)
noncomputable def VK (N : ℕ) (κ c : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := ∑ k ∈ oth N i j, (κ i k * c i k + κ j k * c j k)

/-- The sum of the balance equations as a sum over the pairs. -/
theorem base {t : ℕ → ℕ → ℝ} (ht : Sym t) (h1 : ∀ i < N, t i i = 1) (hne : ∀ i < N, ∀ j < N, i ≠ j → t i j ≠ 1)
    (hb : ∀ i < N, ∀ k < N, k ≠ i → ∑ j ∈ (range N).filter (· ≠ i), ((1 - t i j)⁻¹) ^ 2 * (t j k - t i j * t i k) = 0) (κ : ℕ → ℕ → ℝ) :
    SE N (fun i j => sK κ i j * (2 * (1 - t i j)⁻¹ - 1) + ((1 - t i j)⁻¹) ^ 2 * UK N κ t i j + (1 - t i j)⁻¹ * VK N κ t i j) = 0 := by
  have e : ∑ i ∈ range N, ∑ j ∈ (range N).filter (· ≠ i), ∑ k ∈ (range N).filter (· ≠ i), κ i k * (((1 - t i j)⁻¹) ^ 2 * (t j k - t i j * t i k)) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [sum_comm]
    refine sum_eq_zero fun k hk => ?_
    rw [mem_filter, mem_range] at hk
    rw [← mul_sum, hb i (mem_range.1 hi) k hk.1 hk.2, mul_zero]
  rw [sum_ordered] at e
  rw [← e]
  refine SE_congr fun i j hi hj hij => ?_
  rw [sum_ne _ hj hij.ne', sum_ne _ hi hij.ne, oth_comm j i, ht j i, h1 i hi, h1 j hj]
  have hp : (1 - t i j)⁻¹ * (1 - t i j) = 1 := inv_mul_cancel₀ (sub_ne_zero.2 (hne i hi j hj hij.ne).symm)
  generalize (1 - t i j)⁻¹ = p at hp ⊢
  have a : p ^ 2 * (1 - t i j * t i j) = 2 * p - 1 := by linear_combination (2 * p - p * (1 - t i j) - 1) * hp
  have b : p ^ 2 * t i j = p ^ 2 - p := by linear_combination -p * hp
  have hs : ∑ k ∈ oth N i j, κ i k * (p ^ 2 * (t j k - t i j * t i k)) + ∑ k ∈ oth N i j, κ j k * (p ^ 2 * (t i k - t i j * t j k))
      = p ^ 2 * UK N κ t i j + p * VK N κ t i j := by
    unfold UK VK
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    linear_combination (-(κ i k * t i k) - κ j k * t j k) * b
  unfold sK
  linear_combination -hs - (κ i j + κ j i) * a

/-! ## The expansion -/

section expansion

variable (N) (κ c P : ℕ → ℕ → ℝ)

/-- The constant term. -/
noncomputable def gK (i j : ℕ) : ℝ := sK κ i j * (2 * P i j - 1) + P i j ^ 2 * UK N κ c i j + P i j * VK N κ c i j
/-- The linear part. -/
noncomputable def eL (i j : ℕ) : ℝ := 2 * P i j ^ 2 * sK κ i j + 2 * P i j ^ 3 * UK N κ c i j + P i j ^ 2 * VK N κ c i j
def fL (i j k : ℕ) : ℝ := P i j ^ 2 * (κ j k - κ i k) + P i j * κ i k
/-- The quadratic part. -/
noncomputable def eQ (i j : ℕ) : ℝ := 2 * P i j ^ 3 * sK κ i j + 3 * P i j ^ 4 * UK N κ c i j + P i j ^ 3 * VK N κ c i j
def fQ (i j k : ℕ) : ℝ := 2 * P i j ^ 3 * (κ j k - κ i k) + P i j ^ 2 * κ i k
/-- The symmetric form of the quadratic part. -/
noncomputable def hQ (i j k : ℕ) : ℝ := (fQ κ P i j k + fQ κ P i k j) / 2

/-- The cubic remainder. -/
noncomputable def cK (x : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (1 / (1 - P i j * x i j) * (P i j ^ 4 * (2 * sK κ i j + VK N κ c i j))
    + (4 - 3 * (P i j * x i j)) / (1 - P i j * x i j) ^ 2 * (P i j ^ 5 * UK N κ c i j)) * x i j
    + (3 - 2 * (P i j * x i j)) / (1 - P i j * x i j) ^ 2 * (P i j ^ 4 * UK N κ x i j)
    + 1 / (1 - P i j * x i j) * (P i j ^ 3 * VK N κ x i j)

variable {N κ c P}

theorem UK_add (x : ℕ → ℕ → ℝ) (i j : ℕ) : UK N κ (fun i j => c i j + x i j) i j = UK N κ c i j + UK N κ x i j := by
  unfold UK; rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring
theorem VK_add (x : ℕ → ℕ → ℝ) (i j : ℕ) : VK N κ (fun i j => c i j + x i j) i j = VK N κ c i j + VK N κ x i j := by
  unfold VK; rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => by ring

/-- A combination of the two linear forms as a map of neighbours. -/
theorem op_of (hP : Sym P) (e : ℕ → ℕ → ℝ) (C D : ℕ → ℕ → ℝ) (hC : Sym C) (hD : Sym D) (x : ℕ → ℕ → ℝ) (i j : ℕ) :
    Op N e (fun i j k => C i j * (κ j k - κ i k) + D i j * κ i k) x i j = e i j * x i j + C i j * UK N κ x i j + D i j * VK N κ x i j := by
  unfold Op UK VK
  rw [mul_sum, mul_sum, add_assoc, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun k _ => by dsimp only; rw [hC j i, hD j i]; ring

/-- The balance equation of a pair around the centre `c`. -/
theorem expand (hP : Sym P) {x : ℕ → ℕ → ℝ} {i j : ℕ} (h : P i j * (1 - c i j) = 1) (h1 : 1 - P i j * x i j ≠ 0) :
    sK κ i j * (2 * (1 - (c i j + x i j))⁻¹ - 1) + ((1 - (c i j + x i j))⁻¹) ^ 2 * UK N κ (fun i j => c i j + x i j) i j
        + (1 - (c i j + x i j))⁻¹ * VK N κ (fun i j => c i j + x i j) i j
      = gK N κ c P i j + Op N (eL N κ c P) (fL κ P) x i j + x i j * Op N (eQ N κ c P) (fQ κ P) x i j + x i j ^ 2 * cK N κ c P x i j := by
  have hp : (1 - (c i j + x i j))⁻¹ = P i j / (1 - P i j * x i j) := by
    have h2 : (1 - (c i j + x i j)) * (P i j / (1 - P i j * x i j)) = 1 := by
      rw [mul_div_assoc', div_eq_one_iff_eq h1]
      linear_combination h
    exact inv_eq_of_mul_eq_one_right h2
  have o1 : Op N (eL N κ c P) (fL κ P) x i j = eL N κ c P i j * x i j + P i j ^ 2 * UK N κ x i j + P i j * VK N κ x i j :=
    op_of hP _ (fun i j => P i j ^ 2) P (fun i j => by dsimp only; rw [hP i j]) hP x i j
  have o2 : Op N (eQ N κ c P) (fQ κ P) x i j = eQ N κ c P i j * x i j + 2 * P i j ^ 3 * UK N κ x i j + P i j ^ 2 * VK N κ x i j :=
    op_of hP _ (fun i j => 2 * P i j ^ 3) (fun i j => P i j ^ 2) (fun i j => by dsimp only; rw [hP i j]) (fun i j => by dsimp only; rw [hP i j]) x i j
  rw [hp, UK_add, VK_add, o1, o2]
  unfold gK eL eQ cK
  generalize UK N κ c i j = U
  generalize VK N κ c i j = V
  generalize UK N κ x i j = U'
  generalize VK N κ x i j = V'
  generalize sK κ i j = s
  generalize P i j = p at h1 ⊢
  generalize x i j = y at h1 ⊢
  field_simp
  ring

/-- **The expansion of the balance equations.** -/
theorem master {t x : ℕ → ℕ → ℝ} (hc : Sym c) (hP : Sym P) (hx : Sym x) (hc1 : ∀ i < N, c i i = 1) (hx0 : ∀ i < N, x i i = 0)
    (hPc : ∀ i < N, ∀ j < N, i ≠ j → P i j * (1 - c i j) = 1) (hs : ∀ i < N, ∀ j < N, i ≠ j → 0 < 1 - P i j * x i j)
    (ht : ∀ i j, t i j = c i j + x i j)
    (hb : ∀ i < N, ∀ k < N, k ≠ i → ∑ j ∈ (range N).filter (· ≠ i), ((1 - t i j)⁻¹) ^ 2 * (t j k - t i j * t i k) = 0) :
    SE N (gK N κ c P) + SE N (fun i j => x i j * Op N (eL N κ c P) (fun i j k => fL κ P i k j) (fun _ _ => 1) i j)
      + SE N (fun i j => x i j * Op N (eQ N κ c P) (hQ κ P) x i j) + SE N (fun i j => x i j ^ 2 * cK N κ c P x i j) = 0 := by
  have e : t = fun i j => c i j + x i j := by funext i j; exact ht i j
  subst e
  have h1 := base (t := fun i j => c i j + x i j) (fun i j => by dsimp only; rw [hc i j, hx i j]) (fun i hi => by rw [hc1 i hi, hx0 i hi, add_zero])
    (fun i hi j hj hij h => by
      have a := hPc i hi j hj hij
      have b := hs i hi j hj hij
      have : 1 - P i j * x i j = 0 := by linear_combination P i j * h.symm - a + 0 * h
      linarith) hb κ
  have h2 : SE N (fun i j => Op N (eL N κ c P) (fL κ P) x i j) = SE N (fun i j => x i j * Op N (eL N κ c P) (fun i j k => fL κ P i k j) (fun _ _ => 1) i j) := by
    rw [← SE_op hx (z := fun _ _ => 1) (fun _ _ => rfl)]
    exact SE_congr fun i j _ _ _ => (one_mul _).symm
  have h3 : SE N (fun i j => x i j * Op N (eQ N κ c P) (fQ κ P) x i j) = SE N (fun i j => x i j * Op N (eQ N κ c P) (hQ κ P) x i j) := by
    have a := SE_op (N := N) (e := eQ N κ c P) hx hx (fQ κ P)
    have b : SE N (fun i j => x i j * Op N (eQ N κ c P) (hQ κ P) x i j)
        = 1 / 2 * (SE N (fun i j => x i j * Op N (eQ N κ c P) (fQ κ P) x i j) + SE N (fun i j => x i j * Op N (eQ N κ c P) (fun i j k => fQ κ P i k j) x i j)) := by
      rw [← SE_add, ← SE_mul]
      refine SE_congr fun i j _ _ _ => ?_
      unfold Op hQ
      have : ∀ k, (fQ κ P i j k + fQ κ P i k j) / 2 * x i k + (fQ κ P j i k + fQ κ P j k i) / 2 * x j k
          = 1 / 2 * ((fQ κ P i j k * x i k + fQ κ P j i k * x j k) + (fQ κ P i k j * x i k + fQ κ P j k i * x j k)) := fun k => by ring
      rw [sum_congr rfl fun k _ => this k, ← mul_sum, sum_add_distrib]
      ring
    rw [b, ← a]
    ring
  rw [← h2, ← h3, ← SE_add, ← SE_add, ← SE_add, ← h1]
  exact SE_congr fun i j hi hj hij => (expand hP (hPc i hi j hj hij.ne) (hs i hi j hj hij.ne).ne').symm

end expansion

end HE.L11
