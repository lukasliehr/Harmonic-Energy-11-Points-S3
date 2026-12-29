import Lean
import N11.FormKernel

/-! `box_cert name "file"`: reads the fields of a `Cert` (hexadecimal numbers, one line for each field in the order of the structure) and declares them; no axioms, plain declarations. -/

open Lean Elab Command

namespace HE.N11.Box

partial def hexNat (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi ≤ lo then 0 else
  if hi - lo ≤ 12 then Id.run do
    let mut r := 0
    for i in [lo:hi] do
      let c := (b.get! i).toNat
      r := r * 16 + (if c ≥ 97 then c - 87 else c - 48)
    return r
  else
    let k := (hi - lo) / 2
    (hexNat b lo (hi - k) <<< (4 * k)) + hexNat b (hi - k) hi

def readNats (file : String) : IO (Array Nat) := do
  let b ← IO.FS.readBinFile file
  let mut r := #[]
  let mut s := 0
  for i in [0:b.size] do
    if b.get! i == 10 then
      r := r.push (hexNat b s i); s := i + 1
  return r

elab "box_cert " n:ident f:str : command => do
  let a ← readNats f.getString
  let name := (← getCurrNamespace) ++ n.getId
  let v := mkAppN (mkConst ``Cert.mk) ((a.extract 0 18).map fun x => mkRawNatLit x)
  liftCoreM <| addDecl <| .defnDecl { name, levelParams := [], type := mkConst ``Cert, value := v, hints := .abbrev, safety := .safe }

/-- bytes with the lowest first -/
partial def byteNat (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi ≤ lo then 0 else
  if hi - lo ≤ 7 then Id.run do
    let mut r := 0
    for i in [0:hi - lo] do r := r * 256 + (b.get! (hi - 1 - i)).toNat
    return r
  else
    let k := (hi - lo) / 2
    (byteNat b (lo + k) hi <<< (8 * k)) + byteNat b lo (lo + k)

/-- `box_certs k "file"`: a binary file with the number of certificates (4 bytes), then for each of them 23 numbers (length in 4 bytes, bytes, lowest first):
the fields of `Cert`, `tgt`, the fields of `GForm` (`nq = 0`: no global forms). Declares `k0, k1, ...` (and `k0_f, ...` for the forms) and the theorems
`k0_ok : check0 k0 tgt = true` or `k0_ok : check1 k0_f k0 tgt = true`, checked by the kernel; no axioms. -/
elab "box_certs " n:ident f:str : command => do
  let b ← IO.FS.readBinFile f.getString
  let mut p := 4
  for c in [0:byteNat b 0 4] do
    let mut a := #[]
    for _ in [0:23] do
      let l := byteNat b p (p + 4)
      a := a.push (byteNat b (p + 4) (p + 4 + l)); p := p + 4 + l
    let name := (← getCurrNamespace) ++ n.getId.appendAfter (toString c)
    let def' := fun (name : Name) (t : Name) (v : Expr) => liftCoreM <| addDecl <| .defnDecl { name, levelParams := [], type := mkConst t, value := v, hints := .abbrev, safety := .safe }
    def' name ``Cert (mkAppN (mkConst ``Cert.mk) ((a.extract 0 18).map fun x => mkRawNatLit x))
    let mut chk := mkApp2 (mkConst ``check0) (mkConst name) (mkRawNatLit a[18]!)
    if a[19]! != 0 then
      let nf := name.appendAfter "_f"
      def' nf ``GForm (mkAppN (mkConst ``GForm.mk) ((a.extract 19 23).map fun x => mkRawNatLit x))
      chk := mkApp3 (mkConst ``check1) (mkConst nf) (mkConst name) (mkRawNatLit a[18]!)
    let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) chk (mkConst ``Bool.true)
    liftCoreM <| addDecl <| .thmDecl { name := name.appendAfter "_ok", levelParams := [], type := ty, value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) chk }

/-- the value of a Boolean or natural number in the kernel, with the time -/
elab "kernel_time " t:term : command => liftTermElabM do
  let e ← Term.elabTerm t none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let t0 ← IO.monoMsNow
  match Kernel.whnf (← getEnv) {} e with
  | .ok v => logInfo m!"{v} {(← IO.monoMsNow) - t0} ms"
  | .error _ => logInfo m!"error"
end HE.N11.Box
