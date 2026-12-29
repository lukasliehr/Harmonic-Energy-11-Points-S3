/-!
# Covering by boxes: the kernel program for a graph of joins and relabellings

A table `T` contains one word for every node of the graph: 55 fields of 48 bits, for the pair number `a` the lower end `lo_a` (24 bits, units of `2^-23` for
`1 + t`) and the number `2^24 - hi_a` (24 bits). A larger digit means a smaller interval, in both cases. The first `S` nodes are sources (boxes of certificates and the central
box). Every other node `k` has an instruction `c = e + 64 i + 2^22 j`:

* `e < 55`: the box of `k` is contained in the join of the boxes of the earlier nodes `i`, `j` at the pair `e`;
* otherwise the box of `k` is the box of the node `i` after the relabelling number `j`.

All words are stored, so nothing is computed in an order: every instruction is a test of its own (`step`), and the tests can be distributed over theorems and
modules as one likes. The proof is an induction over the number of the node (`HE.N11.CoverSound`).

This is a file without Mathlib. The recursors are written directly, because the kernel is faster with them.
-/

namespace HE.N11.Dag

/-- A table of numbers. The index is read from its lowest binary digit. -/
inductive Tr where
  | leaf (w : Nat)
  | node (l r : Tr)

/-- The entry `k`. -/
noncomputable def Tr.get (t : Tr) : Nat → Nat :=
  Tr.rec (fun w _ => w) (fun _ _ gl gr k => Nat.rec (gl (Nat.div k 2)) (fun _ _ => gr (Nat.div k 2)) (Nat.mod k 2)) t

/-- The conjunction, from the left. -/
noncomputable def an (a b : Bool) : Bool := Bool.rec false b a

/-- `∑_{a < 55} (2^24 - 1) 2^(48 a)` -/
def Me : Nat := 0xffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff000000ffffff
/-- `∑_{a < 55} 2^(48 a + 24)` -/
def Gd : Nat := 0x1000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000

/-- The lower ends and the upper ends. -/
def hL (w : Nat) : Nat := Nat.land w Me
def hU (w : Nat) : Nat := Nat.land (Nat.shiftRight w 24) Me

/-- Every digit of `a` is at least the digit of `b`; `x` marks fields without condition. -/
def ge (a b x : Nat) : Bool := Nat.beq (Nat.lor (Nat.land (Nat.sub (Nat.add a Gd) b) Gd) x) Gd

/-- The test of a join at the pair `e`: `w` is contained in the join of `x` and `y`. -/
noncomputable def joinOk (e w x y : Nat) : Bool :=
  an (Nat.ble (Nat.add (Nat.mod (Nat.shiftRight x (Nat.add (Nat.mul 48 e) 24)) 0x1000000) (Nat.mod (Nat.shiftRight y (Nat.mul 48 e)) 0x1000000)) 0x1000000)
    (an (ge (hL w) (hL x) 0) (an (ge (hU w) (hU x) (Nat.shiftLeft 0x1000000 (Nat.mul 48 e)))
      (an (ge (hL w) (hL y) (Nat.shiftLeft 0x1000000 (Nat.mul 48 e))) (ge (hU w) (hU y) 0))))

/-- The test of a relabelling: the field `a` of `x` is the field `p_a` of `w`; `p` has the digits `p_a` with 8 bits. For `a < n`. -/
noncomputable def moveOk (p w x n : Nat) : Bool :=
  Nat.rec true (fun a r => Bool.rec false r
    (Nat.beq (Nat.mod (Nat.shiftRight x (Nat.mul 48 a)) 0x1000000000000) (Nat.mod (Nat.shiftRight w (Nat.mul 48 (Nat.mod (Nat.shiftRight p (Nat.mul 8 a)) 256))) 0x1000000000000))) n

/-- The table of the identity: the digit `a` is `a`. -/
def idp : Nat := 0x363534333231302f2e2d2c2b2a292827262524232221201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100
/-- The entry `k` of a list of tables. -/
noncomputable def nth (l : List Nat) : Nat → Nat := List.rec (fun _ => idp) (fun x _ g k => Nat.rec x (fun m _ => g m) k) l

/-- The test of the node `k` with the instruction `c`. -/
noncomputable def step (T : Tr) (ps : List Nat) (k c : Nat) : Bool :=
  an (Nat.blt (Nat.mod (Nat.shiftRight c 6) 0x10000) k)
    (Bool.rec
      (moveOk (nth ps (Nat.shiftRight c 22)) (T.get k) (T.get (Nat.mod (Nat.shiftRight c 6) 0x10000)) 55)
      (an (Nat.blt (Nat.shiftRight c 22) k) (joinOk (Nat.mod c 64) (T.get k) (T.get (Nat.mod (Nat.shiftRight c 6) 0x10000)) (T.get (Nat.shiftRight c 22))))
      (Nat.blt (Nat.mod c 64) 55))

/-- The tests of the nodes from `k` on. -/
noncomputable def run (T : Tr) (ps : List Nat) (cs : List Nat) : Nat → Bool :=
  List.rec (fun _ => true) (fun c _ g k => an (step T ps k c) (g (Nat.succ k))) cs

/-- The field of the box of a root for the pair `a`: the bit `a` of `r` marks the edges, the interval is `[-.95, -.5]`; the bit `55 + a` marks the pairs that can
be both, the interval is `[-.95, .42]`; for all others it is `[-.5, .42]`. -/
noncomputable def rootF (r a : Nat) : Nat :=
  Nat.rec (Nat.rec 0x4a3d70400000 (fun _ _ => 0xc00000066666) (Nat.mod (Nat.shiftRight r a) 2)) (fun _ _ => 0x4a3d70066666) (Nat.mod (Nat.shiftRight r (Nat.add 55 a)) 2)
/-- The word of the box of a root. -/
noncomputable def rootW (r : Nat) : Nat := Nat.rec 0 (fun a s => Nat.add s (Nat.shiftLeft (rootF r a) (Nat.mul 48 a))) 55
/-- The words of roots. -/
noncomputable def rootWs (rs : List Nat) : List Nat := List.rec [] (fun r _ l => rootW r :: l) rs

/-- The boxes with the words `rs` (the roots) are contained in the boxes of the nodes `ns`. -/
noncomputable def goals (T : Tr) (rs : List Nat) : List Nat → Bool :=
  List.rec (fun ns => List.rec true (fun _ _ _ => false) ns)
    (fun r _ g ns => List.rec false (fun n l _ => an (an (ge (hL r) (hL (T.get n)) 0) (ge (hU r) (hU (T.get n)) 0)) (g l)) ns) rs

/-- The words of the nodes from `k` on are the boxes `bs` of certificates (`c_a`, `h_a` with 24 bits, the interval is `c - h .. c + h`). -/
noncomputable def srcs (T : Tr) (bs : List Nat) : Nat → Bool :=
  List.rec (fun _ => true) (fun b _ g k => an (an (Nat.beq (Nat.add (hL (T.get k)) (hU b)) (hL b)) (Nat.beq (Nat.add (hU (T.get k)) (Nat.add (hL b) (hU b))) Gd)) (g (Nat.succ k))) bs

end HE.N11.Dag
