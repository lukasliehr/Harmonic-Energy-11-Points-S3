import N11.CoverKernel

/-!
# The root boxes cover all minimizers: the kernel program

The graph of a configuration has the edges `t < -1/2`. It has no triangle, no two points with three common neighbours and degrees between 1 and 4. All graphs with
the first two properties and degrees at most 4 on `n + 1` points arise from one on `n` points by a new point whose degree is LEAST. `T n` is a table of graphs on `n`
points. For every graph `H` of the table and every set `S` of neighbours of the new point there is either a reason why `S` cannot occur, or a pointer to the table for `n + 1`
points (for `n = 10` to a root box) with a relabelling. The sets `S` are a binary tree `Pt`: point by point, first the branch "the point is in `S`", then "it is not".

A graph is one number: the pair `a b` has the binary digit `s_a + s_b`, where `s` are the marks of a Golomb ruler (0 1 4 13 28 33 47 54 64 70 72), so the digit
belongs to only one pair. A relabelling is a number `q` with the 8-bit digits `s_(p a)`. This is a file without Mathlib.
-/

namespace HE.N11.Dag

/-- The marks of the ruler, 8 bits each. -/
def sd : Nat := 0x484640362f211c0d040100
/-- The mark of the point `a`. -/
def mk (q a : Nat) : Nat := Nat.mod (Nat.shiftRight q (Nat.mul 8 a)) 256
/-- The binary digit `k`. -/
def bt (g k : Nat) : Nat := Nat.mod (Nat.shiftRight g k) 2
/-- `a b` is an edge (1 or 0). -/
def eg (g a b : Nat) : Nat := bt g (Nat.add (mk sd a) (mk sd b))

/-- The tree of the sets `S`. The first five are reasons why the set of points chosen so far cannot be a part of `S`. -/
inductive Pt where
  /-- two neighbours in `S` -/
  | adj (u w : Nat)
  /-- `u`, `w` in `S` have the common neighbours `a`, `b` -/
  | cod (u w a b : Nat)
  /-- `u` in `S` has degree 4 -/
  | deg (u : Nat)
  /-- `a`, `b`, `c` in `S` are neighbours of `u` -/
  | tri (u a b c : Nat)
  /-- `S` is larger than the degree of a point -/
  | cnt
  /-- `S` is empty, although the degrees must be positive -/
  | emp
  /-- `S` is complete: the target `t` with the relabelling `q` -/
  | leaf (t q : Nat)
  | node (a b : Pt)

/-- The degree of the point `u`. -/
noncomputable def dgr (g n u : Nat) : Nat := Nat.rec 0 (fun w r => Nat.add r (eg g u w)) n

/-- The edges `a b` with `a < b < n`, as `a + 16 b`. -/
noncomputable def edgs (g n : Nat) : List Nat :=
  Nat.rec [] (fun b l => Nat.rec l (fun a l => Nat.rec l (fun _ _ => Nat.add a (Nat.mul 16 b) :: l) (eg g a b)) b) n

/-- The relabelled graph with the edges `es` and the edges from the point `n` to the points of `S`. -/
noncomputable def moved (es : List Nat) (n S q : Nat) : Nat :=
  List.rec
    (Nat.rec 0 (fun a r => Nat.lor r (Nat.shiftLeft (bt S a) (Nat.add (mk q a) (mk q n)))) n)
    (fun e _ r => Nat.lor r (Nat.shiftLeft 1 (Nat.add (mk q (Nat.mod e 16)) (mk q (Nat.div e 16))))) es

/-- The set of the marks of the first `n` points. -/
noncomputable def marks (q n : Nat) : Nat := Nat.rec 0 (fun a r => Nat.lor r (Nat.shiftLeft 1 (mk q a))) n

/-- `x = 1` for a binary digit. -/
noncomputable def one (x : Nat) : Bool := Nat.beq x 1

/-- The test of a tree: `v` points are decided, `S` is the set of the chosen ones, `d` their number, `m` a bound for the size of the whole set. -/
noncomputable def go (tg : Nat → Nat → Bool) (fin : Bool) (g n : Nat) (P : Pt) : Nat → Nat → Nat → Nat → Bool :=
  Pt.rec
    (fun u w _ S _ _ => an (one (bt S u)) (an (one (bt S w)) (one (eg g u w))))
    (fun u w a b _ S _ _ => an (one (bt S u)) (an (one (bt S w)) (an (Nat.blt u w) (an (Nat.blt a b) (an (Nat.blt b n)
      (an (one (eg g u a)) (an (one (eg g u b)) (an (one (eg g w a)) (one (eg g w b))))))))))
    (fun u _ S _ _ => an (one (bt S u)) (Nat.ble 4 (dgr g n u)))
    (fun u a b c _ S _ _ => an (Nat.blt u n) (an (Nat.blt a b) (an (Nat.blt b c) (an (one (bt S a)) (an (one (bt S b)) (an (one (bt S c))
      (an (one (eg g a u)) (an (one (eg g b u)) (one (eg g c u))))))))))
    (fun _ _ d m => Nat.blt m d)
    (fun v _ d m => an fin (an (Nat.beq d 0) (Bool.rec (Nat.ble n v) true (Nat.beq m 0))))
    (fun t q v S d m => an (Bool.rec (Nat.ble n v) true (Nat.ble m d)) (an (Nat.beq (marks q (Nat.succ n)) (marks sd (Nat.succ n))) (tg t (moved (edgs g n) n S q))))
    (fun _ _ ga gb v S d m => an (Nat.blt v n) (an
      (ga (Nat.succ v) (Nat.lor S (Nat.shiftLeft 1 v)) (Nat.succ d) (Bool.rec (Nat.succ (dgr g n v)) m (Nat.ble m (Nat.succ (dgr g n v)))))
      (gb (Nat.succ v) S d (Bool.rec (dgr g n v) m (Nat.ble m (dgr g n v))))))
    P

/-- The target is the graph `t` of a table with `N` graphs. -/
noncomputable def tgT (T : Tr) (N t x : Nat) : Bool := an (Nat.blt t N) (Nat.beq (T.get t) x)
/-- The target is the root `t` of `N` roots: the number `e + 2^160 f` with the edges `e` and all possible edges `f`. -/
noncomputable def tgR (T : Tr) (N t x : Nat) : Bool :=
  an (Nat.blt t N) (an (Nat.beq (Nat.land (Nat.mod (T.get t) 0x10000000000000000000000000000000000000000) x) (Nat.mod (T.get t) 0x10000000000000000000000000000000000000000))
    (Nat.beq (Nat.land (Nat.shiftRight (T.get t) 160) x) x))

/-- The tests for the graphs `k, k + 1, …` of the table `T`. -/
noncomputable def lvl (tg : Nat → Nat → Bool) (fin : Bool) (T : Tr) (n : Nat) (Ps : List Pt) : Nat → Bool :=
  List.rec (fun _ => true) (fun P _ r k => an (go tg fin (T.get k) n P 0 0 0 4) (r (Nat.succ k))) Ps

/-- The two masks of a root in the coordinates of the ruler: the pairs in the order `01, 02, 12, 03, …` have the bits of `r` (edges) and of `r / 2^55` (possible edges). -/
noncomputable def rootS (r : Nat) : Nat :=
  Nat.rec 0 (fun b s => Nat.rec s (fun a s =>
    Nat.lor s (Nat.lor (Nat.shiftLeft (bt r (Nat.add a (Nat.div (Nat.mul b (Nat.pred b)) 2))) (Nat.add (mk sd a) (mk sd b)))
      (Nat.shiftLeft (Nat.lor (bt r (Nat.add a (Nat.div (Nat.mul b (Nat.pred b)) 2))) (bt r (Nat.add 55 (Nat.add a (Nat.div (Nat.mul b (Nat.pred b)) 2)))))
        (Nat.add 160 (Nat.add (mk sd a) (mk sd b)))))) b) 11
/-- The table `T` contains the masks of the roots `rs`. -/
noncomputable def rootsOk (T : Tr) (rs : List Nat) : Nat → Bool :=
  List.rec (fun _ => true) (fun r _ g k => an (Nat.beq (T.get k) (rootS r)) (g (Nat.succ k))) rs

end HE.N11.Dag
