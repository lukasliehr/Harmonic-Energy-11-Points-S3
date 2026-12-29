import N11.Roots
import N11.Upper
import N11.Cert.CentralCov
import HE.Eleven

/-!
# Eleven points: the theorem from the covering

`harmonic11_of_cover`: the theorem from (1) every minimizer has the type `Typ`, (2) the boxes of the roots are covered, where `PC x` is: in some order of the points
`x` is in the central box.
-/

namespace HE.N11

open HE HE.N11.Cover HE.N11.Dag HE.N11.Cert Finset

/-- in some order the points are in the central box -/
def PC (x : Conf) : Prop := ∃ σ : Equiv.Perm (Fin 11), InF (bLo central_0.bx) (bHi central_0.bx) fun i => x (σ i)

theorem inv_PC : Inv PC := inv_self _ _
theorem cov_PC : Cov PC (bLo central_0.bx) (bHi central_0.bx) := Cov.self _ _

theorem near11_of_cover (hT : ∀ x : Conf, IsMinimizer x → Typ x) (hr : ∀ r ∈ Enum.rs, CovW PC (rootW r)) : HE.L11.Near11 := by
  intro x hx
  obtain ⟨σ, h⟩ := root_cover inv_PC hr hx (hT x hx)
  exact ⟨σ, central_ball ub (minimizer_perm hx σ) h⟩

/-- **Eleven points: the theorem from the types and the covering.** -/
theorem harmonic11_of_cover (hT : ∀ x : Conf, IsMinimizer x → Typ x) (hr : ∀ r ∈ Enum.rs, CovW PC (rootW r)) : Harmonic11 :=
  HE.L11.harmonic11_of (near11_of_cover hT hr)

end HE.N11
#print axioms HE.N11.harmonic11_of_cover
