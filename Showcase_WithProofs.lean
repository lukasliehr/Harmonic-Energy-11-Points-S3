import Mathlib
import HE.Euclidean
import N11.Main

/-!
# The minimal harmonic energy of 11 points on the three-sphere

The *harmonic energy* of distinct points on the unit sphere `S³` of `ℝ⁴` is the sum of `1 / |x - y|²`
over all pairs of points. Which positions of `n` points have the least energy? This file states the
solution for `n = 11`: five points on a great sphere and three pairs of points that lie symmetrically
to it form the best configuration. It is unique up to orthogonal transformations and relabelling of
the points, and its energy is `28.208956505018…` (`minimal_energy_11_points`). There is no simple
formula for its coordinates, so the theorem gives them by decimals.

The definitions and the statement are the same as in `Showcase.lean`. The proof uses the theorem
`HE.harmonic11` of the library, which says the same in terms of coordinates and orthogonal matrices;
`HE.Euclidean` translates it into the language of Euclidean space.
-/

noncomputable section

namespace HarmonicEnergy11

/-! ## Configurations and their energy -/

/-- Four-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 4)

/-- Eleven distinct points on the unit sphere `S³` of `ℝ⁴`. The points have the labels `0, …, 10`,
and `Y i` is the point with the label `i`. -/
def IsConfiguration (Y : Fin 11 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The harmonic energy: the sum of `1 / |x - y|²` over all pairs of points. -/
def energy (Y : Fin 11 → Point) : ℝ :=
  ∑ i, ∑ j with i < j, 1 / ‖Y i - Y j‖ ^ 2

/-- The points of `Y` arise from those of `Z` by an orthogonal transformation and a permutation of
the labels. Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ⁴` onto itself, that
is, of the orthogonal transformations, and `Equiv.Perm (Fin 11)` is the type of the permutations
of the labels `0, …, 10`. -/
def Congruent (Y Z : Fin 11 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 11)), ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration with the least possible energy, and the configurations with the same
energy are exactly its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 11 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    energy Z ≤ energy Y ∧ (energy Y = energy Z ↔ Congruent Y Z)

/-! ## Five points on a great sphere and three pairs -/

/-- The coordinates of the best configuration, rounded to twelve decimal places. The first five points
have the last coordinate `0`. The other six form three pairs of points that differ only in the sign
of the last coordinate. Here `!₂[x, y, z, w]` is the Euclidean vector with coordinates `(x, y, z, w)`,
and `![x₀, …, x₁₀]` is the family with the entries `x₀, …, x₁₀`. -/
def X₀ : Fin 11 → Point :=
  ![!₂[1, 0, 0, 0],
    !₂[0.204454030967, -0.572648350007, -0.793896981009, 0],
    !₂[0.037534199607, 0.999295343660, 0, 0],
    !₂[0.329635517510, 0.162161623544, 0.930077434112, 0],
    !₂[-0.802319025204, -0.018255183326, -0.596616233502, 0],
    !₂[0.036946433900, -0.755382624726, 0.262788742166, 0.599144496991],
    !₂[0.036946433900, -0.755382624726, 0.262788742166, -0.599144496991],
    !₂[0.222436360676, 0.291555630657, -0.457910355427, 0.809836703338],
    !₂[0.222436360676, 0.291555630657, -0.457910355427, -0.809836703338],
    !₂[-0.639541758191, 0.181824347166, 0.425355742370, 0.614002230240],
    !₂[-0.639541758191, 0.181824347166, 0.425355742370, -0.614002230240]]

/-- The configuration `X` is a critical point of the energy: for every `i` the vector
`∑ j ≠ i, |X i - X j|⁻⁴ • X j` is a multiple of `X i`. This says that the derivative of the energy
vanishes in all directions tangent to the spheres. -/
def IsCritical (X : Fin 11 → Point) : Prop :=
  ∀ i, ∃ c : ℝ, ∑ j with j ≠ i, (1 / ‖X i - X j‖ ^ 4) • X j = c • X i

/-! ## The main theorem -/

/-- **The minimal harmonic energy of 11 points on `S³`.** There is a configuration `X` with the
following properties.

* No 11 distinct points of the sphere have a smaller energy than `X`, and a configuration `Y` has
  the same energy exactly when it arises from `X` by an orthogonal transformation and a relabelling
  of the points.
* Every coordinate of `X` agrees with the table `X₀` up to `10⁻¹¹`.
* `X` is a critical point of the energy.
* The energy of `X` is `28.208956505018…`. -/
theorem minimal_energy_11_points :
    ∃ X : Fin 11 → Point,
      IsUniqueMinimizer X ∧
      (∀ i k, |X i k - X₀ i k| ≤ 1 / 10 ^ 11) ∧
      IsCritical X ∧
      28.2089565050185 < energy X ∧ energy X < 28.2089565050187 := by
  obtain ⟨x, near, critical, unique, lower, upper⟩ := HE.harmonic11
  -- the same points as vectors of the Euclidean space
  let X : Fin 11 → Point := fun i => !₂[x i 0, x i 1, x i 2, x i 3]
  have coordinates : ∀ i k, X i k = x i k := fun i k => by
    fin_cases k <;> rfl
  have value : energy X = HE.energy x :=
    (HE.euclideanEnergy_eq X).trans
      (congrArg HE.energy (funext fun i => funext fun k => coordinates i k))
  refine ⟨X, HE.euclidean unique coordinates, fun i k => ?_, fun i => ?_, ?_, ?_⟩
  · have table : X₀ i k = HE.table11 i k := by
      fin_cases i <;> fin_cases k <;> norm_num [X₀, HE.table11]
    rw [coordinates, table]
    exact near i k
  · obtain ⟨c, hc⟩ := critical i
    refine ⟨c, PiLp.ext fun k => ?_⟩
    have distance : ∀ j, ‖X i - X j‖ ^ 4 = (∑ l, (x i l - x j l) ^ 2) ^ 2 := fun j => by
      have h : ‖X i - X j‖ ^ 2 = ∑ l, (x i l - x j l) ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, coordinates]
      rw [← h]
      ring
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, coordinates, distance]
    exact hc k
  · rw [value]
    exact lt_of_lt_of_le (by norm_num) lower
  · rw [value]
    exact lt_of_le_of_lt upper (by norm_num)

end HarmonicEnergy11

/-- info: 'HarmonicEnergy11.minimal_energy_11_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms HarmonicEnergy11.minimal_energy_11_points
