import N11.CoverLoad
import N11.RootKernel

/-!
# Reading the data of the enumeration

`word_table T "file" w`: a file with words of `w` bytes (lowest byte first) becomes a table `T : Tr`.
`enum_run T tg fin name n "file" a l`: the trees for the graphs `a, …, a + l - 1` (files `file.bin`, `file.idx`) become the theorem
`name : lvl tg fin T n [...] a = true`, checked by the kernel. Plain declarations, no axioms.
-/

open Lean Elab Command

namespace HE.N11.Dag

elab "word_table " n:ident f:str w:num : command => do
  let b ← IO.FS.readBinFile f.getString
  let w := w.getNat
  let name := (← getCurrNamespace) ++ n.getId
  liftCoreM <| addDecl <| .defnDecl { name, levelParams := [], type := mkConst ``Tr, value := treeExpr b w (b.size / w) 0 1, hints := .abbrev, safety := .safe }

/-- a tree at the position `p`, and the position behind it -/
partial def ptExpr (b : ByteArray) (p : Nat) : Expr × Nat :=
  let u (i : Nat) := mkRawNatLit (b.get! (p + i)).toNat
  match (b.get! p).toNat with
  | 0 => (mkApp2 (mkConst ``Pt.adj) (u 1) (u 2), p + 3)
  | 1 => (mkApp4 (mkConst ``Pt.cod) (u 1) (u 2) (u 3) (u 4), p + 5)
  | 2 => (mkApp (mkConst ``Pt.deg) (u 1), p + 2)
  | 3 => (mkApp4 (mkConst ``Pt.tri) (u 1) (u 2) (u 3) (u 4), p + 5)
  | 4 => (mkConst ``Pt.cnt, p + 1)
  | 5 => (mkConst ``Pt.emp, p + 1)
  | 6 => (mkApp2 (mkConst ``Pt.leaf) (mkRawNatLit (byteNat b (p + 1) (p + 3))) (mkRawNatLit (byteNat b (p + 3) (p + 14))), p + 14)
  | _ =>
    let (x, p1) := ptExpr b (p + 1)
    let (y, p2) := ptExpr b p1
    (mkApp2 (mkConst ``Pt.node) x y, p2)

elab "enum_run " T:ident tg:term:max fin:term:max n:ident nn:num f:str a:num l:num : command => do
  let b ← IO.FS.readBinFile (f.getString ++ ".bin")
  let ix ← IO.FS.readBinFile (f.getString ++ ".idx")
  let T ← liftCoreM <| realizeGlobalConstNoOverload T
  let a := a.getNat
  let l := min l.getNat (ix.size / 4 - 1 - a)
  let name := (← getCurrNamespace) ++ n.getId
  let ps := name.appendAfter "_trees"
  let v := (List.range l).foldr (fun i e => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Pt) (ptExpr b (byteNat ix (4 * (a + i)) (4 * (a + i + 1)))).1 e) (mkApp (mkConst ``List.nil [0]) (mkConst ``Pt))
  liftCoreM <| addDecl <| .defnDecl { name := ps, levelParams := [], type := mkApp (mkConst ``List [0]) (mkConst ``Pt), value := v, hints := .abbrev, safety := .safe }
  let (tg, fin) ← liftTermElabM do
    let tg ← Term.elabTermEnsuringType tg (some (.forallE `t (mkConst ``Nat) (.forallE `x (mkConst ``Nat) (mkConst ``Bool) .default) .default))
    let fin ← Term.elabTermEnsuringType fin (some (mkConst ``Bool))
    Term.synthesizeSyntheticMVarsNoPostponing
    return (← instantiateMVars tg, ← instantiateMVars fin)
  let t := mkAppN (mkConst ``lvl) #[tg, fin, mkConst T, mkRawNatLit nn.getNat, mkConst ps, mkRawNatLit a]
  liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) t (mkConst ``Bool.true), value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) t }

end HE.N11.Dag
