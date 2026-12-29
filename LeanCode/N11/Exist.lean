module

public import HE.Statement
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A minimizer of the harmonic energy exists

For every number `N` of points. `Kset N δ` is the set of the configurations of the unit sphere of `ℝ⁴` whose points have
pairwise squared distances at least `δ`. It is compact, and the energy is continuous on it if `δ > 0`.
A configuration of distinct points with energy at most `B` has pairwise squared distances at least `1 / B`
(`sep_of_energy_le`), so a minimizer on `Kset N (1 / B)` is a minimizer among all configurations
(`exists_minimizer`).
-/

@[expose] public section

namespace HE

open Finset

variable {N : ℕ}

/-- `x` consists of distinct points of the unit sphere, and no such configuration has less energy. -/
def IsMinimizer (x : Fin N → Fin 4 → ℝ) : Prop :=
  OnSphere x ∧ Function.Injective x ∧ ∀ y : Fin N → Fin 4 → ℝ, OnSphere y → Function.Injective y → energy x ≤ energy y

/-- The configurations of the sphere whose points have pairwise squared distances at least `δ`. -/
def Kset (N : ℕ) (δ : ℝ) : Set (Fin N → Fin 4 → ℝ) :=
  {x | (∀ i, ∑ k, x i k ^ 2 = 1) ∧ ∀ i j, i ≠ j → δ ≤ ∑ k, (x i k - x j k) ^ 2}

theorem isClosed_Kset (δ : ℝ) : IsClosed (Kset N δ) := by
  have e : Kset N δ = (⋂ i, {x : Fin N → Fin 4 → ℝ | ∑ k, x i k ^ 2 = 1}) ∩
      ⋂ i, ⋂ j, ⋂ (_ : i ≠ j), {x : Fin N → Fin 4 → ℝ | δ ≤ ∑ k, (x i k - x j k) ^ 2} := by
    ext x
    simp only [Kset, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
  rw [e]
  exact IsClosed.inter (isClosed_iInter fun i => isClosed_eq (by fun_prop) (by fun_prop))
    (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop))

theorem isCompact_Kset (δ : ℝ) : IsCompact (Kset N δ) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin N => Set.pi Set.univ fun _ : Fin 4 => Set.Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine hbox.of_isClosed_subset (isClosed_Kset δ) ?_
  intro x hx
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro i k
  have h1 := hx.1 i
  have h2 : x i k ^ 2 ≤ 1 ^ 2 := by
    rw [one_pow, ← h1]
    exact single_le_sum (f := fun k => x i k ^ 2) (fun k _ => sq_nonneg _) (mem_univ k)
  exact abs_le.mp (abs_le_of_sq_le_sq h2 zero_le_one)

theorem continuousOn_energy {δ : ℝ} (hδ : 0 < δ) : ContinuousOn energy (Kset N δ) := by
  unfold energy
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j hj => ?_
  have hij : i ≠ j := ne_of_lt (mem_filter.mp hj).2
  exact ContinuousOn.div continuousOn_const (Continuous.continuousOn (by fun_prop)) fun x hx =>
    (lt_of_lt_of_le hδ (hx.2 i j hij)).ne'

theorem sum_sq_sub_comm (x : Fin N → Fin 4 → ℝ) (i j : Fin N) :
    ∑ k, (x j k - x i k) ^ 2 = ∑ k, (x i k - x j k) ^ 2 := sum_congr rfl fun k _ => by ring

theorem sum_sq_sub_pos {x : Fin N → Fin 4 → ℝ} (hx : Function.Injective x) {i j : Fin N} (hij : i ≠ j) :
    0 < ∑ k, (x i k - x j k) ^ 2 := by
  refine lt_of_le_of_ne (sum_nonneg fun k _ => sq_nonneg _) fun h0 => hij (hx ?_)
  funext k
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (x i k - x j k))).mp h0.symm k (mem_univ k)
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1)

/-- One term of the energy is at most the energy. -/
theorem term_le_energy (x : Fin N → Fin 4 → ℝ) {i j : Fin N} (hij : i < j) :
    1 / ∑ k, (x i k - x j k) ^ 2 ≤ energy x := by
  unfold energy
  have hnn : ∀ a b : Fin N, 0 ≤ 1 / ∑ k, (x a k - x b k) ^ 2 := fun a b =>
    one_div_nonneg.mpr (sum_nonneg fun k _ => sq_nonneg _)
  calc 1 / ∑ k, (x i k - x j k) ^ 2
      ≤ ∑ b with i < b, 1 / ∑ k, (x i k - x b k) ^ 2 :=
        single_le_sum (f := fun b => 1 / ∑ k, (x i k - x b k) ^ 2) (fun b _ => hnn i b)
          (mem_filter.mpr ⟨mem_univ j, hij⟩)
    _ ≤ ∑ a, ∑ b with a < b, 1 / ∑ k, (x a k - x b k) ^ 2 :=
        single_le_sum (f := fun a => ∑ b with a < b, 1 / ∑ k, (x a k - x b k) ^ 2)
          (fun a _ => sum_nonneg fun b _ => hnn a b) (mem_univ i)

/-- The points of a configuration of distinct points with energy at most `B` have pairwise squared distances at
least `1 / B`. -/
theorem sep_of_energy_le {B : ℝ} (hB : 0 < B) {x : Fin N → Fin 4 → ℝ} (hx : Function.Injective x)
    (hE : energy x ≤ B) : ∀ i j, i ≠ j → 1 / B ≤ ∑ k, (x i k - x j k) ^ 2 := by
  have key : ∀ a b : Fin N, a < b → 1 / B ≤ ∑ k, (x a k - x b k) ^ 2 := by
    intro a b hab
    have hpos := sum_sq_sub_pos hx (ne_of_lt hab)
    have ht := le_trans (term_le_energy x hab) hE
    rw [div_le_iff₀ hpos] at ht
    rw [div_le_iff₀ hB, mul_comm]
    exact ht
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · rw [← sum_sq_sub_comm]
    exact key j i h

/-- **A minimizer of the energy exists**, if there is a configuration of distinct points at all. -/
theorem exists_minimizer {x₀ : Fin N → Fin 4 → ℝ} (h0 : OnSphere x₀) (hi0 : Function.Injective x₀) :
    ∃ X : Fin N → Fin 4 → ℝ, IsMinimizer X := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max (energy x₀) 1 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hE0 : energy x₀ ≤ B := by rw [hB]; exact le_max_left _ _
  have hδ : (0 : ℝ) < 1 / B := by positivity
  have hx0 : x₀ ∈ Kset N (1 / B) := ⟨h0, sep_of_energy_le hB0 hi0 hE0⟩
  obtain ⟨X, hX, hmin⟩ := (isCompact_Kset (1 / B)).exists_isMinOn ⟨x₀, hx0⟩ (continuousOn_energy hδ)
  have hmin' := isMinOn_iff.mp hmin
  have hXinj : Function.Injective X := by
    intro i j hij
    by_contra hne
    have h1 := hX.2 i j hne
    rw [hij] at h1
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero] at h1
    linarith
  refine ⟨X, hX.1, hXinj, fun y hy hinj => ?_⟩
  by_contra hlt'
  have hlt := not_le.mp hlt'
  exact absurd (hmin' y ⟨hy, sep_of_energy_le hB0 hinj (le_trans hlt.le (le_trans (hmin' x₀ hx0) hE0))⟩)
    (not_le.mpr hlt)

end HE
