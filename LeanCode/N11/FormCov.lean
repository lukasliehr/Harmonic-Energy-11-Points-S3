import Lean
import N11.BoxLoad
import N11.FormBound

/-!
# From accepted certificates to covered boxes

`UB`: the energy of a minimizer is below `U = 28.20895651`. `cov0`, `cov1`: an accepted certificate (without / with the forms M1, M2, M3) whose bound is at least `U` covers its box.
`central`: the certificate with the penalty bounds the distance from the centre of its box.
`cov_certs k`: collects the certificates `k0, k1, ...` of an imported module into `k_cov : UB → AllCov [bx of k0, bx of k1, ...]`.
-/

namespace HE.N11.Cover

open HE HE.N11.Box Finset

/-- the energy of the minimizers is below `28.20895651` -/
def UB : Prop := ∀ x : Conf, IsMinimizer x → energy x < 28.20895651
/-- all boxes of the list are covered, for every goal -/
def AllCov (l : List ℕ) : Prop := ∀ b ∈ l, ∀ P : Conf → Prop, Cov P (bLo b) (bHi b)

/-- the bound of a certificate is at least `28.20895651 * 2^142` -/
def okT (tgt : ℕ) : Bool := Nat.ble (Nat.mul 2820895651 (Nat.shiftLeft 1 142)) (Nat.mul tgt 100000000)

theorem okT_real {tgt : ℕ} (h : okT tgt = true) : (28.20895651 : ℝ) ≤ (tgt : ℝ) / 2 ^ 142 := by
  have h1 : 2820895651 * Nat.shiftLeft 1 142 ≤ tgt * 100000000 := Nat.le_of_ble_eq_true h
  rw [show Nat.shiftLeft 1 142 = 2 ^ 142 from Nat.one_shiftLeft _] at h1
  have h2 : ((2820895651 * 2 ^ 142 : ℕ) : ℝ) ≤ ((tgt * 100000000 : ℕ) : ℝ) := Nat.cast_le.mpr h1
  push_cast at h2
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- a point set whose inner products lie between the ends of the box of a certificate lies in its box -/
theorem inBox_of {C : Cert} (hp : parOk C = true) {x : Conf} (hb : InF (bLo C.bx) (bHi C.bx) x) : inBox C x := by
  intro i j hij
  obtain ⟨b1, b2⟩ := hb i j hij
  have hc : boxOk C i j := (par_of C hp).2 i j hij j.2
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

theorem par1 {G : GForm} {C : Cert} {tgt : ℕ} (h : check1 G C tgt = true) : parOk C = true :=
  ((Bool.and_eq_true _ _).mp (show (parOk C && _) = true from ((Bool.and_eq_true _ _).mp (show (gOk G && check C _ _ _ tgt) = true from h)).2)).1

theorem cov0 (hU : UB) {C : Cert} {tgt b : ℕ} (h : check0 C tgt = true) (ht : okT tgt = true) (hb : b = C.bx) (P : Conf → Prop) : Cov P (bLo b) (bHi b) := by
  rw [hb]; exact Cov.cert P h fun x hx => (hU x hx).trans_le (okT_real ht)

theorem cov1 (hU : UB) {G : GForm} {C : Cert} {tgt b : ℕ} (h : check1 G C tgt = true) (ht : okT tgt = true) (hb : b = C.bx) (P : Conf → Prop) : Cov P (bLo b) (bHi b) := by
  rw [hb]
  intro x hx hi
  have h1 := form_bound C h hx (inBox_of (par1 h) hi)
  have h2 : (0 : ℝ) ≤ G.pn * ∑ i : Fin 11, ∑ j : Fin 11 with i < j, (2 ^ 23 * (1 + dt (x i) (x j)) - ((cc C i j : ℕ) : ℝ)) ^ 2 := by positivity
  have h3 := okT_real ht
  rw [le_div_iff₀ (by positivity)] at h3
  have h4 := hU x hx
  have h5 : energy x * 2 ^ 142 < 28.20895651 * 2 ^ 142 := mul_lt_mul_of_pos_right h4 (by positivity)
  exact absurd (h3.trans (by linarith)) (not_le.mpr h5)

/-- **The central box**: the sum of the squared distances from the centre is small. -/
theorem central (hU : UB) {G : GForm} {C : Cert} {tgt : ℕ} (h : check1 G C tgt = true) {x : Conf} (hx : IsMinimizer x) (hb : InF (bLo C.bx) (bHi C.bx) x) :
    (G.pn : ℝ) * ∑ i : Fin 11, ∑ j : Fin 11 with i < j, (2 ^ 23 * (1 + dt (x i) (x j)) - ((cc C i j : ℕ) : ℝ)) ^ 2 ≤ 2 ^ 142 * (28.20895651 : ℝ) - (tgt : ℝ) := by
  have h1 := form_bound C h hx (inBox_of (par1 h) hb)
  exact le_sub_iff_add_le'.mpr (h1.trans (mul_le_mul_of_nonneg_left (hU x hx).le (by positivity)))

theorem AllCov.nil : AllCov [] := fun _ h => absurd h List.not_mem_nil
theorem AllCov.cons {b : ℕ} {l : List ℕ} (h : ∀ P : Conf → Prop, Cov P (bLo b) (bHi b)) (t : AllCov l) : AllCov (b :: l) := fun c hc => by
  rcases List.mem_cons.mp hc with e | e
  · rw [e]; exact h
  · exact t c e

open Lean Elab Command Meta

/-- see the head of the file -/
elab "cov_certs " n:ident : command => do
  let env ← getEnv
  let base := (← getCurrNamespace) ++ n.getId
  let mut cs : Array (Name × Expr × Expr × Option Name) := #[]
  for i in [0:100000] do
    let nm := base.appendAfter (toString i)
    let some (.defnInfo d) := env.find? nm | break
    let some ok := env.find? (nm.appendAfter "_ok") | throwError "no theorem {nm}_ok"
    let chk := ok.type.getArg! 1
    let f := if chk.isAppOf ``check1 then some (nm.appendAfter "_f") else none
    cs := cs.push (nm, d.value.getArg! 0, chk.appArg!, f)
  if cs.isEmpty then throwError "no certificates"
  let nat := mkConst ``Nat
  let hU := mkFVar ⟨`hU⟩
  let mut l := mkApp (mkConst ``List.nil [0]) nat
  let mut p := mkConst ``AllCov.nil
  for (nm, b, tgt, f) in cs.reverse do
    let ok := mkConst (nm.appendAfter "_ok")
    let tr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
    let hb := mkApp2 (mkConst ``Eq.refl [1]) nat b
    let h := match f with
      | none => mkAppN (mkConst ``cov0) #[hU, mkConst nm, tgt, b, ok, tr, hb]
      | some g => mkAppN (mkConst ``cov1) #[hU, mkConst g, mkConst nm, tgt, b, ok, tr, hb]
    p := mkAppN (mkConst ``AllCov.cons) #[b, l, h, p]
    l := mkApp3 (mkConst ``List.cons [0]) nat b l
  let ub := mkConst ``UB
  let val := Expr.lam `hU ub (p.abstract #[hU]) .default
  let ty := Expr.forallE `hU ub (mkApp (mkConst ``AllCov) l) .default
  liftCoreM <| addDecl <| .thmDecl { name := base.appendAfter "_cov", levelParams := [], type := ty, value := val }
  logInfo m!"{cs.size} certificates"

end HE.N11.Cover
#print axioms HE.N11.Cover.cov1
#print axioms HE.N11.Cover.central
