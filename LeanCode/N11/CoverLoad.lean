import Lean
import N11.CoverKernel

/-!
# Reading the data of a covering

`cover_table T "file"`: a file with words of 330 bytes (lowest byte first) becomes the table `T : Tr` (with definitions `T_0, …, T_255` for the parts).
`cover_run T ps name k0 "file" a n`: the instructions `a, …, a + n - 1` of a file with 5 bytes each become the theorem `name : run T ps [...] (k0 + a) = true`,
checked by the kernel. Plain declarations, no axioms.
-/

open Lean Elab Command

namespace HE.N11.Dag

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

/-- the tree of the words `i, i + s, i + 2 s, …` below `n` -/
partial def treeExpr (b : ByteArray) (w n i s : Nat) : Expr :=
  if i + s ≥ n then mkApp (mkConst ``Tr.leaf) (mkRawNatLit (if i < n then byteNat b (w * i) (w * (i + 1)) else 0))
  else mkApp2 (mkConst ``Tr.node) (treeExpr b w n i (2 * s)) (treeExpr b w n (i + s) (2 * s))

/-- the upper part of the tree, with constants at the depth 8 -/
partial def topExpr (f : Nat → Expr) (i s : Nat) : Expr :=
  if s = 256 then f i else mkApp2 (mkConst ``Tr.node) (topExpr f i (2 * s)) (topExpr f (i + s) (2 * s))

elab "cover_table " n:ident f:str : command => do
  let b ← IO.FS.readBinFile f.getString
  let N := b.size / 330
  let name := (← getCurrNamespace) ++ n.getId
  for i in [0:256] do
    liftCoreM <| addDecl <| .defnDecl { name := name.appendAfter s!"_{i}", levelParams := [], type := mkConst ``Tr, value := treeExpr b 330 N i 256, hints := .abbrev, safety := .safe }
  liftCoreM <| addDecl <| .defnDecl { name, levelParams := [], type := mkConst ``Tr, value := topExpr (fun i => mkConst (name.appendAfter s!"_{i}")) 0 1, hints := .abbrev, safety := .safe }

def natList (l : List Nat) : Expr :=
  l.foldr (fun x e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (mkRawNatLit x) e) (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))

elab "cover_list " n:ident f:str w:num : command => do
  let b ← IO.FS.readBinFile f.getString
  let w := w.getNat
  let name := (← getCurrNamespace) ++ n.getId
  liftCoreM <| addDecl <| .defnDecl { name, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Nat), value := natList ((List.range (b.size / w)).map fun i => byteNat b (w * i) (w * (i + 1))), hints := .abbrev, safety := .safe }

elab "cover_run " T:ident ps:ident n:ident k0:num f:str a:num l:num : command => do
  let b ← IO.FS.readBinFile f.getString
  let T ← liftCoreM <| realizeGlobalConstNoOverload T
  let ps ← liftCoreM <| realizeGlobalConstNoOverload ps
  let a := a.getNat
  let l := min l.getNat (b.size / 5 - a)
  let name := (← getCurrNamespace) ++ n.getId
  let cs := name.appendAfter "_code"
  liftCoreM <| addDecl <| .defnDecl { name := cs, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Nat), value := natList ((List.range l).map fun i => byteNat b (5 * (a + i)) (5 * (a + i + 1))), hints := .abbrev, safety := .safe }
  let t := mkApp4 (mkConst ``run) (mkConst T) (mkConst ps) (mkConst cs) (mkRawNatLit (k0.getNat + a))
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) t (mkConst ``Bool.true), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) t }

end HE.N11.Dag
