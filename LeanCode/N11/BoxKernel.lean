import CAP.Core.Packed

/-!
# The checker of the labelled bounds on boxes (natural numbers only)

A certificate proves a lower bound for the energy of every minimizer of 11 points whose inner products lie in a given box. Notation: `D = 2^23`;
the box of a pair is given by `c, h` with `D (1 + t) = c + h x`, `|x| ≤ 1`; `Σ = 2^142` is the common scale. A number below stands for a polynomial in
the box variables `X0, X1, X2` of the pairs `ij, ik, jk` of a triple `i < j < k`: the value modulo `2^11712` at `X0 = 2^192, X1 = 2^2112, X2 = 2^2880` (slots of 192 bits at the places `a + 11 b + 15 c`).

* `GA, GC, GD`: Gram matrices of the rooted forms of degree 0, 1, 2 (digits of 108 bits at the places `r + 23 s`, offset `2^77`).
* `E0`: the polynomial of a triple; `E1, E2`: its parts with the factors `p` and `p ^ 2`, `p = 1 / (1 - t)`, for each pair of the triple.
* `triOk`: the mixed coefficients are small; `pairOk`: the inequality in one variable for a pair; `totOk`: the sum of the constants.
-/

namespace HE.N11.Box

/-- The data. `bx`: `c, h` of the pairs; `be`: multipliers; `ga, gc, gd`: columns of the rooted forms, three interleaved in a group; `o3, z3`: columns of the triples; `pd`: pairs; `s9, s12, s13`: scales of the columns of M9, M12, M13; `b12`: digits of M12, M13; `k0, k1, k2`: size of the small coefficients. -/
structure Cert where
  bx : Nat
  be : Nat
  na : Nat
  nc : Nat
  nd : Nat
  ga : Nat
  gc : Nat
  gd : Nat
  o3 : Nat
  z3 : Nat
  pd : Nat
  s9 : Nat
  b12 : Nat
  s12 : Nat
  s13 : Nat
  k0 : Nat
  k1 : Nat
  k2 : Nat

noncomputable section

def bits (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
def pM : Nat := Nat.shiftLeft 1 11712
def mM : Nat := bits 11712
def mm (a b : Nat) : Nat := Nat.land (Nat.mul a b) mM
def sb (a b : Nat) : Nat := Nat.sub (Nat.add a pM) (Nat.land b mM)
/-- the digit of `n` bits at the bit `s` -/
def dg (n x s : Nat) : Nat := Nat.land (Nat.shiftRight x s) (bits n)
/-- the sum `f 0 + ... + f (n - 1)` -/
def sumN (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun q ih => Nat.add (f q) ih) n
def allN (f : Nat → Bool) (n : Nat) : Bool := Nat.rec (motive := fun _ => Bool) true (fun q ih => and (f q) ih) n
/-- the sum of `2 ^ s` for `s` in a list, and of `2 ^ (s - w e)` for the entry number `e` -/
def ones (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun s _ ih => Nat.add (Nat.shiftLeft 1 s) ih) l
def onesm (w : Nat) (l : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun s _ ih e => Nat.add (Nat.shiftLeft 1 (Nat.sub s (Nat.mul w e))) (ih (Nat.succ e))) l
/-- digits of `w` bits of `x`, moved to the places `l`, with sign (offset `2 ^ (w - 1)`) -/
def colM (w : Nat) (l : List Nat) : Nat := Nat.mul (bits w) (ones l)
def colN (w : Nat) (l : List Nat) : Nat := Nat.sub pM (Nat.mul (Nat.shiftLeft 1 (Nat.pred w)) (ones l))
def col (w : Nat) (l : List Nat) (x : Nat) : Nat := Nat.add (Nat.land (Nat.mul x (onesm w l 0)) (colM w l)) (colN w l)

/-! ## The box -/
def pr (i j : Nat) : Nat := Nat.add i (Nat.shiftRight (Nat.mul j (Nat.pred j)) 1)
def cc (C : Cert) (i j : Nat) : Nat := dg 24 C.bx (Nat.mul 48 (pr i j))
def hh (C : Cert) (i j : Nat) : Nat := dg 24 C.bx (Nat.add (Nat.mul 48 (pr i j)) 24)
/-- `D t` -/
def T (C : Cert) (i j s : Nat) : Nat := Nat.add (Nat.add (cc C i j) (Nat.sub pM 0x800000)) (Nat.shiftLeft (hh C i j) s)
/-- `D (1 - t) = e - h x` -/
def ee (C : Cert) (i j : Nat) : Nat := Nat.sub 0x1000000 (cc C i j)
def Gg (C : Cert) (i j s : Nat) : Nat := Nat.sub (Nat.add (ee C i j) pM) (Nat.shiftLeft (hh C i j) s)
/-- `D ^ 2 (1 - t ^ 2)` -/
def Q (C : Cert) (i j s : Nat) : Nat := sb 0x400000000000 (mm (T C i j s) (T C i j s))

/-! ## The rooted forms -/
def gK (n : Nat) : Nat := Nat.mul (bits 36) (sumN (fun r => Nat.shiftLeft 1 (Nat.mul 108 r)) n)
def gJ (n : Nat) : Nat := sumN (fun r => Nat.shiftLeft 1 (Nat.mul 108 r)) n
def gM (n : Nat) : Nat := sumN (fun r => Nat.shiftLeft 1 (Nat.mul 108 (Nat.mul n r))) n
def gJ' (n : Nat) : Nat := sumN (fun r => Nat.shiftLeft 1 (Nat.mul 108 (Nat.mul (Nat.succ n) r))) n
def gK' (n : Nat) : Nat := Nat.mul (bits 108) (gJ' n)
/-- the digits at the places `r` moved to the places `(n + 1) r` -/
def spr (n u : Nat) : Nat := Nat.land (Nat.mul u (gM n)) (gK' n)
/-- the column number `q` of the matrix `x` with `n` rows -/
def gcol (n x q : Nat) : Nat := Nat.land (Nat.shiftRight x (Nat.add (Nat.mul 36 (Nat.mod q 3)) (Nat.mul (Nat.mul 108 n) (Nat.div q 3)))) (gK n)
def gsq (n u : Nat) : Nat := Nat.mul u (spr n u)
def gsum (n x m : Nat) : Nat := sumN (gcol n x) m
/-- the Gram matrix of `m` columns: the digit `r + (n + 1) s` is `2 ^ 77 +` the entry `(r, s)` -/
def gram (n x m : Nat) : Nat :=
  Nat.sub (Nat.add (sumN (fun q => gsq n (gcol n x q)) m) (Nat.mul (Nat.add (Nat.mul m 0x400000000000000000) 0x20000000000000000000) (Nat.mul (gJ n) (gJ' n))))
    (Nat.mul 0x800000000 (Nat.add (Nat.mul (gJ n) (spr n (gsum n x m))) (Nat.mul (gsum n x m) (gJ' n))))
def GA (C : Cert) (i : Nat) : Nat := gram 22 (Nat.shiftRight C.ga (Nat.mul (Nat.mul 792 C.na) i)) C.na
def GC (C : Cert) (i : Nat) : Nat := gram 22 (Nat.shiftRight C.gc (Nat.mul (Nat.mul 792 C.nc) i)) C.nc
def GD (C : Cert) (i : Nat) : Nat := gram 11 (Nat.shiftRight C.gd (Nat.mul (Nat.mul 396 C.nd) i)) C.nd
/-- the four entries of the neighbours with the variables at `sp, sq`, times the monomial at `s0` -/
def fourN (s0 sp sq : Nat) : Nat := Nat.sub pM (Nat.shiftLeft (Nat.mul (Nat.succ (Nat.shiftLeft 1 sp)) (Nat.succ (Nat.shiftLeft 1 sq))) (Nat.add s0 77))
def four (g s0 sp sq : Nat) : Nat :=
  Nat.add (Nat.shiftLeft (Nat.add (Nat.add (dg 78 g 0) (Nat.shiftLeft (dg 78 g 108) sp)) (Nat.shiftLeft (Nat.add (dg 78 g 2484) (Nat.shiftLeft (dg 78 g 2592) sp)) sq)) s0) (fourN s0 sp sq)
def at2 (g j k : Nat) : Nat := Nat.shiftRight g (Nat.add (Nat.mul 216 j) (Nat.mul 4968 k))
def at1 (g j k : Nat) : Nat := dg 78 g (Nat.add (Nat.mul 108 j) (Nat.mul 1296 k))
/-- the part of the root `r` with the neighbours `a < b`; `y` stands for `D ^ 2 y`, `d1, d2` for `D ^ 2 (1 - t ^ 2)` -/
def rootA (C : Cert) (r a b sp sq : Nat) : Nat := four (at2 (GA C r) a b) (Nat.add sp sq) sp sq
def rootC (C : Cert) (r a b sp sq y : Nat) : Nat := mm y (four (at2 (GC C r) a b) 0 sp sq)
def rootD (C : Cert) (r a b y d1 d2 : Nat) : Nat := mm (Nat.add (at1 (GD C r) a b) (Nat.sub pM 0x20000000000000000000)) (sb (Nat.mul 3 (mm y y)) (mm d1 d2))

def y1 (C : Cert) (i j k : Nat) : Nat := sb (Nat.shiftLeft (T C j k 2880) 23) (Nat.mul (T C i j 192) (T C i k 2112))
def y2 (C : Cert) (i j k : Nat) : Nat := sb (Nat.shiftLeft (T C i k 2112) 23) (Nat.mul (T C i j 192) (T C j k 2880))
def y3 (C : Cert) (i j k : Nat) : Nat := sb (Nat.shiftLeft (T C i j 192) 23) (Nat.mul (T C i k 2112) (T C j k 2880))
def roots (C : Cert) (i j k : Nat) : Nat :=
  Nat.add (Nat.add
    (Nat.shiftLeft (Nat.add (rootA C i j k 192 2112) (Nat.add (rootA C j i k 192 2880) (rootA C k i j 2112 2880))) 93)
    (Nat.shiftLeft (Nat.add (rootC C i j k 192 2112 (y1 C i j k)) (Nat.add (rootC C j i k 192 2880 (y2 C i j k)) (rootC C k i j 2112 2880 (y3 C i j k)))) 47))
    (Nat.add (rootD C i j k (y1 C i j k) (Q C i j 192) (Q C i k 2112)) (Nat.add (rootD C j i k (y2 C i j k) (Q C i j 192) (Q C j k 2880))
      (rootD C k i j (y3 C i j k) (Q C i k 2112) (Q C j k 2880))))

/-! ## The columns of a triple -/
def ti (i j k : Nat) : Nat := Nat.add (pr i j) (Nat.div (Nat.mul k (Nat.mul (Nat.pred k) (Nat.sub k 2))) 6)
def zz (C : Cert) (i j k : Nat) : Nat := Nat.shiftRight C.z3 (dg 24 C.o3 (Nat.mul 48 (ti i j k)))
def hd (C : Cert) (i j k b s : Nat) : Nat := dg b C.o3 (Nat.add (Nat.mul 48 (ti i j k)) (Nat.add 24 s))
/-- the monomials `y^2, x^2, yz, xy, x, xz, y, z, 1, z^2` -/
def mon9 : List Nat := [4224, 384, 4992, 2304, 192, 3072, 2112, 2880, 0, 5760]
def sq (v : Nat) : Nat := Nat.mul v v
/-- the sum of `2 ^ (s + 28 (9 - e))` for the entry number `e` of the list -/
def mu9 : Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun s _ ih e => Nat.add (Nat.shiftLeft 1 (Nat.add s (Nat.mul 28 e))) (ih (Nat.pred e))) mon9 9
/-- squares of triangular columns: a column has the monomials `l` (`n` of them); its digits begin at the bit `s` of `z` -/
def tri9 (z : Nat) (mu : Nat) : List Nat → Nat → Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun m l ih n s => Nat.add (sq (Nat.add (Nat.land (Nat.shiftRight (Nat.mul (dg (Nat.mul 28 n) z s) mu) (Nat.mul 28 (Nat.pred n))) (colM 28 (m :: l))) (colN 28 (m :: l))))
      (ih (Nat.pred n) (Nat.add s (Nat.mul 28 n))))
def S9 (z : Nat) : Nat := tri9 z mu9 mon9 10 0
def lin : List Nat := [0, 192, 2112, 2880]
/-- squares of `n` columns with the monomials `1, x, y, z` from the bit `s` on -/
def S10 (z s n : Nat) : Nat := sumN (fun q => sq (col 24 lin (dg 96 z (Nat.add s (Nat.mul 96 q))))) n
/-- `1 - x ^ 2` for the variable at `s` -/
def om (s : Nat) : Nat := Nat.sub (Nat.succ pM) (Nat.shiftLeft 1 (Nat.shiftLeft s 1))
def o10 (C : Cert) (i j k r : Nat) : Nat := Nat.add 1580 (Nat.mul 96 (sumN (fun q => hd C i j k 3 (Nat.mul 3 q)) r))
def M10 (C : Cert) (i j k r s : Nat) : Nat := mm (om s) (S10 (zz C i j k) (o10 C i j k r) (hd C i j k 3 (Nat.mul 3 r)))
/-- the determinant `D ^ 3 + 2 u v w - D (u ^ 2 + v ^ 2 + w ^ 2)`, times a factor of 40 bits -/
def M11 (C : Cert) (i j k : Nat) : Nat :=
  Nat.mul (dg 40 (zz C i j k) 1540) (sb (Nat.shiftLeft (mm (T C i j 192) (Nat.mul (T C i k 2112) (T C j k 2880))) 1)
    (Nat.shiftLeft (Nat.sub (Nat.add (Nat.add (mm (T C i j 192) (T C i j 192)) (mm (T C i k 2112) (T C i k 2112))) (Nat.add (mm (T C j k 2880) (T C j k 2880)) pM)) 0x400000000000) 23))
def poly9 (C : Cert) (i j k : Nat) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (S9 (zz C i j k)) C.s9) (Nat.shiftLeft (Nat.add (M10 C i j k 0 192) (Nat.add (M10 C i j k 1 2112) (M10 C i j k 2 2880))) 100)) (Nat.shiftLeft (M11 C i j k) 33)

/-! ## The parts with `p` -/
/-- the monomials `1, x_b, x_c` of the two other pairs -/
def oth (r : Nat) : List Nat := Nat.rec (motive := fun _ => List Nat) [0, 2112, 2880] (fun n _ => Nat.rec (motive := fun _ => List Nat) [0, 192, 2880] (fun _ _ => [0, 192, 2112]) n) r
def o12 (C : Cert) (i j k r : Nat) : Nat := Nat.add (o10 C i j k 3) (Nat.mul (Nat.mul 9 C.b12) (sumN (fun q => hd C i j k 2 (Nat.add 9 (Nat.mul 2 q))) r))
def o13 (C : Cert) (i j k r : Nat) : Nat := Nat.add (o12 C i j k 3) (Nat.mul (Nat.mul 6 C.b12) (sumN (fun q => hd C i j k 2 (Nat.add 15 (Nat.mul 2 q))) r))
/-- part `l` of the column `q` of M12 / M13 -/
def v12 (C : Cert) (i j k r q l : Nat) : Nat := col C.b12 (oth r) (dg (Nat.mul 3 C.b12) (zz C i j k) (Nat.add (o12 C i j k r) (Nat.mul C.b12 (Nat.add (Nat.mul 9 q) (Nat.mul 3 l)))))
def v13 (C : Cert) (i j k r q l : Nat) : Nat := col C.b12 (oth r) (dg (Nat.mul 3 C.b12) (zz C i j k) (Nat.add (o13 C i j k r) (Nat.mul C.b12 (Nat.add (Nat.mul 6 q) (Nat.mul 3 l)))))
def n12 (C : Cert) (i j k r : Nat) : Nat := hd C i j k 2 (Nat.add 9 (Nat.mul 2 r))
def n13 (C : Cert) (i j k r : Nat) : Nat := hd C i j k 2 (Nat.add 15 (Nat.mul 2 r))
def A00 (C : Cert) (i j k r : Nat) : Nat := sumN (fun q => sq (v12 C i j k r q 0)) (n12 C i j k r)
def A01 (C : Cert) (i j k r : Nat) : Nat := sumN (fun q => Nat.mul (v12 C i j k r q 0) (v12 C i j k r q 1)) (n12 C i j k r)
/-- `2 D^2 M0 M2 + (D M1 + G M2)^2`; `g` stands for `G` -/
def A11 (C : Cert) (i j k r g : Nat) : Nat :=
  sumN (fun q => Nat.add (Nat.shiftLeft (Nat.mul (v12 C i j k r q 0) (v12 C i j k r q 2)) 47) (sq (Nat.add (Nat.shiftLeft (v12 C i j k r q 1) 23) (mm (v12 C i j k r q 2) g)))) (n12 C i j k r)
def B00 (C : Cert) (i j k r : Nat) : Nat := Nat.land (sumN (fun q => sq (v13 C i j k r q 0)) (n13 C i j k r)) mM
def B01 (C : Cert) (i j k r : Nat) : Nat := Nat.land (sumN (fun q => Nat.mul (v13 C i j k r q 0) (v13 C i j k r q 1)) (n13 C i j k r)) mM
def B11 (C : Cert) (i j k r : Nat) : Nat := Nat.land (sumN (fun q => sq (v13 C i j k r q 1)) (n13 C i j k r)) mM
/-- the part of M12, M13 without `p` for the pair `a < b` with the number `r` and the variable at `s` -/
def pp0 (C : Cert) (i j k r a b s : Nat) : Nat :=
  Nat.add (Nat.shiftLeft (A11 C i j k r (Gg C a b s)) C.s12)
    (Nat.shiftLeft (Nat.add (Nat.add (Nat.mul (Nat.mul (sq (hh C a b)) (om s)) (B11 C i j k r)) (Nat.shiftLeft (Nat.mul (B01 C i j k r) (Nat.add (ee C a b) (Nat.shiftLeft (hh C a b) s))) 24))
      (Nat.shiftLeft (Nat.sub pM (B00 C i j k r)) 46)) C.s13)
/-- the multiplier `mu + mu' x` of the root `i` and the point `k`, with the variable at `s` -/
def mu (C : Cert) (i k s : Nat) : Nat :=
  Nat.add (Nat.add (dg 56 C.be (Nat.mul 112 (Nat.add (Nat.mul 11 i) k))) (Nat.shiftLeft (dg 56 C.be (Nat.add (Nat.mul 112 (Nat.add (Nat.mul 11 i) k)) 56)) s))
    (Nat.sub pM (Nat.shiftLeft (Nat.succ (Nat.shiftLeft 1 s)) 55))
/-- `h ^ 2 - e ^ 2` -/
def kk (C : Cert) (a b : Nat) : Nat := Nat.sub (Nat.add (sq (hh C a b)) pM) (sq (ee C a b))
/-- `F1` for the pair `a < b` (number `r`), third point `d`, with `ta, tb` = `D t` of the pairs `ad`, `bd`, whose variables are at `sa`, `sb'` -/
def F1 (C : Cert) (i j k r a b d ta tb sa sb' : Nat) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (A01 C i j k r) (Nat.add C.s12 47)) (Nat.shiftLeft (Nat.add (Nat.mul (Nat.shiftLeft (ee C a b) 24) (B00 C i j k r)) (Nat.shiftLeft (Nat.mul (kk C a b) (B01 C i j k r)) 1)) C.s13))
    (Nat.shiftLeft (Nat.add (Nat.mul (mu C a d sa) ta) (Nat.mul (mu C b d sb') tb)) 79)
def F2 (C : Cert) (i j k r a b d ta tb sa sb' : Nat) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (A00 C i j k r) (Nat.add C.s12 46)) (Nat.shiftLeft (Nat.mul (kk C a b) (B00 C i j k r)) C.s13))
    (Nat.shiftLeft (Nat.mul (sb (mu C a d sa) (mu C b d sb')) (sb tb ta)) 79)

/-! ## The tests of a triple -/
def pure0 : List Nat := [0, 192, 384, 576, 768, 2112, 4224, 6336, 8448, 2880, 5760, 8640, 11520]
/-- the 22 mixed monomials of degree at most 4 -/
def mix0 : List Nat := [2304, 2496, 2688, 4416, 4608, 6528, 3072, 3264, 3456, 5952, 6144, 8832, 4992, 7104, 9216, 7872, 9984, 10752, 5184, 5376, 7296, 8064]
def mix1 (r : Nat) : List Nat := Nat.rec (motive := fun _ => List Nat) [2112, 2880, 4224, 4992, 5760] (fun n _ => Nat.rec (motive := fun _ => List Nat) [192, 2880, 384, 3072, 5760] (fun _ _ => [192, 2112, 384, 2304, 4224]) n) r
def half : Nat := Nat.shiftLeft 1 183
/-- the number of a polynomial with the offset `2^183` at the monomials `p` and `2^k` at the monomials `m` -/
def off (p m : List Nat) (k n : Nat) : Nat := Nat.land (Nat.add n (Nat.add (Nat.mul half (ones p)) (Nat.shiftLeft (ones m) k))) mM
/-- all coefficients at `m` are between `-2^k` and `2^k`, all others outside `p` are zero -/
def small (p m : List Nat) (k e : Nat) : Bool := Nat.beq (Nat.add (Nat.land e (Nat.mul (bits 184) (ones p))) (Nat.land e (Nat.mul (bits (Nat.succ k)) (ones m)))) e

/-- `gq`: the quadratic terms of the forms M1 to M4 -/
def E0 (C : Cert) (gq : Nat → Nat → Nat → Nat) (i j k : Nat) : Nat :=
  off pure0 mix0 C.k0 (Nat.add (Nat.add (Nat.add (roots C i j k) (poly9 C i j k)) (gq i j k)) (Nat.add (pp0 C i j k 0 i j 192) (Nat.add (pp0 C i j k 1 i k 2112) (pp0 C i j k 2 j k 2880))))
def E1 (C : Cert) (i j k r : Nat) : Nat :=
  off [0] (mix1 r) C.k1 (Nat.rec (motive := fun _ => Nat) (F1 C i j k 0 i j k (T C i k 2112) (T C j k 2880) 2112 2880)
    (fun n _ => Nat.rec (motive := fun _ => Nat) (F1 C i j k 1 i k j (T C i j 192) (T C j k 2880) 192 2880) (fun _ _ => F1 C i j k 2 j k i (T C i j 192) (T C i k 2112) 192 2112) n) r)
def E2 (C : Cert) (i j k r : Nat) : Nat :=
  off [0] (mix1 r) C.k2 (Nat.rec (motive := fun _ => Nat) (F2 C i j k 0 i j k (T C i k 2112) (T C j k 2880) 2112 2880)
    (fun n _ => Nat.rec (motive := fun _ => Nat) (F2 C i j k 1 i k j (T C i j 192) (T C j k 2880) 192 2880) (fun _ _ => F2 C i j k 2 j k i (T C i j 192) (T C i k 2112) 192 2112) n) r)
def triOk (C : Cert) (gq : Nat → Nat → Nat → Nat) (i j k : Nat) : Bool :=
  and (small pure0 mix0 C.k0 (E0 C gq i j k)) (allN (fun r => and (small [0] (mix1 r) C.k1 (E1 C i j k r)) (small [0] (mix1 r) C.k2 (E2 C i j k r))) 3)

/-! ## The inequality of a pair: polynomials in one variable at `2^256`, modulo `2^43264` -/
def pN : Nat := Nat.shiftLeft 1 43264
def mN : Nat := bits 43264
/-- the four pure coefficients of the variable at `s` -/
def sh4 (e s : Nat) : Nat := Nat.add (Nat.add (Nat.shiftLeft (dg 184 e s) 256) (Nat.shiftLeft (dg 184 e (Nat.mul 2 s)) 512)) (Nat.add (Nat.shiftLeft (dg 184 e (Nat.mul 3 s)) 768) (Nat.shiftLeft (dg 184 e (Nat.mul 4 s)) 1024))
/-- the sum over the third points of a pair `i < j` -/
def third (f : Nat → Nat → Nat → Nat → Nat) (i j : Nat) : Nat :=
  sumN (fun k => cond (Nat.blt k i) (f k i j 2) (cond (Nat.beq k i) 0 (cond (Nat.blt k j) (f i k j 1) (cond (Nat.beq k j) 0 (f i j k 0))))) 11
def sOf (r : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 192 (fun n _ => Nat.rec (motive := fun _ => Nat) 2112 (fun _ _ => 2880) n) r
def Qs (C : Cert) (gq : Nat → Nat → Nat → Nat) (i j : Nat) : Nat := third (fun a b c r => sh4 (E0 C gq a b c) (sOf r)) i j
def Q1 (C : Cert) (i j : Nat) : Nat := Nat.add (third (fun a b c r => dg 184 (E1 C a b c r) 0) i j) (Nat.mul 45 (Nat.shiftLeft 1 C.k1))
def Q2 (C : Cert) (i j : Nat) : Nat := Nat.add (third (fun a b c r => dg 184 (E2 C a b c r) 0) i j) (Nat.mul 45 (Nat.shiftLeft 1 C.k2))
/-- digit `(r, s)` of a Gram matrix of order 22 -/
def g2 (g r s : Nat) : Nat := dg 78 g (Nat.add (Nat.mul 108 r) (Nat.mul 2484 s))
/-- degree 0, root `i`, point `j`: `2 a01 x + (2 a02 + a11) x^2 + 2 a12 x^3 + a22 x^4` -/
def dA (C : Cert) (i j : Nat) : Nat :=
  Nat.add (Nat.add (Nat.shiftLeft (g2 (GA C i) (Nat.mul 2 i) (Nat.mul 2 j)) 257)
      (Nat.shiftLeft (Nat.add (Nat.shiftLeft (g2 (GA C i) (Nat.mul 2 i) (Nat.succ (Nat.mul 2 j))) 1) (g2 (GA C i) (Nat.mul 2 j) (Nat.mul 2 j))) 512))
    (Nat.add (Nat.shiftLeft (g2 (GA C i) (Nat.mul 2 j) (Nat.succ (Nat.mul 2 j))) 769) (Nat.shiftLeft (g2 (GA C i) (Nat.succ (Nat.mul 2 j)) (Nat.succ (Nat.mul 2 j))) 1024))
/-- degree 1: `c11 + 2 c12 x + c22 x^2`, to be multiplied by `1 - t^2` -/
def dC (C : Cert) (i j : Nat) : Nat :=
  Nat.add (Nat.add (g2 (GC C i) (Nat.mul 2 j) (Nat.mul 2 j)) (Nat.shiftLeft (g2 (GC C i) (Nat.mul 2 j) (Nat.succ (Nat.mul 2 j))) 257))
    (Nat.shiftLeft (g2 (GC C i) (Nat.succ (Nat.mul 2 j)) (Nat.succ (Nat.mul 2 j))) 512)
def dD (C : Cert) (i j : Nat) : Nat := at1 (GD C i) j j
/-- the constant of a pair, with the offset `2^183` -/
def cst (C : Cert) (i j : Nat) : Nat := dg 184 C.pd (Nat.add (Nat.mul 576 (pr i j)) 392)
def ge (C : Cert) (i j : Nat) : Nat := Nat.sub (Nat.add (ee C i j) pN) (Nat.shiftLeft (hh C i j) 256)
def te (C : Cert) (i j : Nat) : Nat := Nat.add (Nat.add (cc C i j) (Nat.sub pN 0x800000)) (Nat.shiftLeft (hh C i j) 256)
/-- `D^2 (1 - t^2)` -/
def qe (C : Cert) (i j : Nat) : Nat := Nat.sub (Nat.add 0x400000000000 pN) (Nat.land (sq (te C i j)) mN)
def mue (C : Cert) (i k : Nat) : Nat :=
  Nat.add (dg 56 C.be (Nat.mul 112 (Nat.add (Nat.mul 11 i) k))) (Nat.shiftLeft (dg 56 C.be (Nat.add (Nat.mul 112 (Nat.add (Nat.mul 11 i) k)) 56)) 256)
/-- minus the offsets of the coefficients of `X` : `9 * 2^183`, `2^183`, `2^77 * 2 * 2^92` -/
def offX : Nat := Nat.sub pN (Nat.add (Nat.add (Nat.shiftLeft 1 183) (Nat.mul (Nat.shiftLeft 9 183) (ones [256, 512, 768, 1024])))
  (Nat.shiftLeft (Nat.add (Nat.add (Nat.shiftLeft 2 256) (Nat.shiftLeft 3 512)) (Nat.add (Nat.shiftLeft 2 768) (Nat.shiftLeft 1 1024))) 170))
def offC : Nat := Nat.sub pN (Nat.shiftLeft (Nat.add (Nat.add 1 (Nat.shiftLeft 2 256)) (Nat.shiftLeft 1 512)) 78)
/-- everything that is multiplied by `(1 - t)^2` -/
def Xe (C : Cert) (gq : Nat → Nat → Nat → Nat) (gl : Nat → Nat → Nat) (i j : Nat) : Nat :=
  Nat.land (Nat.add (Nat.add (Nat.add (cst C i j) (Qs C gq i j)) (Nat.add (Nat.shiftLeft (Nat.add (dA C i j) (dA C j i)) 92) offX))
    (Nat.add (gl i j) (Nat.add (Nat.shiftLeft (Nat.mul (qe C i j) (Nat.add (Nat.add (dC C i j) (dC C j i)) offC)) 46)
      (Nat.mul (Nat.land (sq (qe C i j)) mN) (Nat.add (Nat.add (dD C i j) (dD C j i)) (Nat.sub pN 0x40000000000000000000)))))) mN
def Ne (C : Cert) (gq : Nat → Nat → Nat → Nat) (gl : Nat → Nat → Nat) (i j : Nat) : Nat :=
  Nat.add (Nat.add (Nat.mul (Nat.land (sq (ge C i j)) mN) (Xe C gq gl i j)) (Nat.shiftLeft (Nat.mul (ge C i j) (Nat.add (Q1 C i j) (Nat.sub pN (Nat.shiftLeft 9 183)))) 23))
    (Nat.add (Nat.shiftLeft (Nat.add (Q2 C i j) (Nat.sub pN (Nat.shiftLeft 9 183))) 46)
      (Nat.shiftLeft (Nat.mul (qe C i j) (Nat.add (Nat.add (mue C i j) (mue C j i)) (Nat.sub pN (Nat.shiftLeft (Nat.succ (Nat.shiftLeft 1 256)) 56)))) 102))
/-- digits of 56 bits as a polynomial in one variable -/
def colP (l : List Nat) (x : Nat) : Nat := Nat.add (Nat.land (Nat.mul x (onesm 56 l 0)) (Nat.mul (bits 56) (ones l))) (Nat.sub pN (Nat.shiftLeft (ones l) 55))
def sqA (C : Cert) (i j : Nat) : Nat := sq (colP [0, 256, 512, 768] (dg 224 C.pd (Nat.mul 576 (pr i j))))
def sqB (C : Cert) (i j : Nat) : Nat := sq (colP [0, 256, 512] (dg 168 C.pd (Nat.add (Nat.mul 576 (pr i j)) 224)))
def J7 : List Nat := [0, 256, 512, 768, 1024, 1280, 1536]
/-- `2^164 G - N - 2^83 (A^2 + (1 - x^2) B^2) - 2^155`, with the offset `2^152` at every coefficient -/
def Re (C : Cert) (gq : Nat → Nat → Nat → Nat) (gl : Nat → Nat → Nat) (i j : Nat) : Nat :=
  Nat.land (Nat.add (Nat.add (Nat.shiftLeft (ge C i j) 164) (Nat.sub pN (Nat.shiftLeft 1 155)))
    (Nat.add (Nat.sub pN (Nat.land (Nat.add (Nat.add (Ne C gq gl i j) (Nat.shiftLeft (sqA C i j) 83)) (Nat.shiftLeft (Nat.mul (Nat.sub (Nat.succ pN) (Nat.shiftLeft 1 512)) (sqB C i j)) 83)) mN))
      (Nat.shiftLeft (ones J7) 152))) mN
def pairOk (C : Cert) (gq : Nat → Nat → Nat → Nat) (gl : Nat → Nat → Nat) (i j : Nat) : Bool :=
  Nat.beq (Nat.land (Re C gq gl i j) (Nat.mul (bits 153) (ones J7))) (Re C gq gl i j)

/-! ## The sum -/
def pairs (f : Nat → Nat → Nat) : Nat := sumN (fun j => sumN (fun i => f i j) j) 11
def trips (f : Nat → Nat → Nat → Nat) : Nat := sumN (fun k => sumN (fun j => sumN (fun i => f i j k) j) k) 11
/-- the box is contained in `[-1, 1]`, and the parameters have the sizes that the proof needs -/
def boxOkB (C : Cert) (i j : Nat) : Bool := and (Nat.ble (hh C i j) (cc C i j)) (Nat.ble (Nat.add (cc C i j) (hh C i j)) 0x1000000)
def parOk (C : Cert) : Bool :=
  and (allN (fun j => allN (fun i => boxOkB C i j) j) 11) (and (and (Nat.ble C.na 64) (and (Nat.ble C.nc 64) (Nat.ble C.nd 64)))
    (and (and (Nat.ble C.s9 90) (and (Nat.ble 1 C.b12) (Nat.ble C.b12 64)))
      (and (and (Nat.ble (Nat.add (Nat.mul 2 C.b12) C.s12) 133) (Nat.ble (Nat.add (Nat.mul 2 C.b12) C.s13) 133)) (and (Nat.ble C.k0 182) (and (Nat.ble C.k1 182) (Nat.ble C.k2 182))))))
/-- the sum of the constants is at least `tgt`; `g0` is the constant of the forms M1 to M4, with the offset `2^183` -/
def totOk (C : Cert) (gq : Nat → Nat → Nat → Nat) (g0 tgt : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add (Nat.add tgt (Nat.shiftLeft 55 183)) (Nat.add g0 (Nat.mul (Nat.mul 165 22) (Nat.shiftLeft 1 C.k0))))
      (Nat.add (trips fun i j k => dg 184 (E0 C gq i j k) 0) (Nat.shiftLeft (sumN (fun i => g2 (GA C i) (Nat.mul 2 i) (Nat.mul 2 i)) 11) 92)))
    (Nat.add (Nat.add (pairs (cst C)) (Nat.shiftLeft 1 183)) (Nat.add (Nat.shiftLeft 165 183) (Nat.shiftLeft 11 169)))
def check (C : Cert) (gq : Nat → Nat → Nat → Nat) (gl : Nat → Nat → Nat) (g0 tgt : Nat) : Bool :=
  and (parOk C) (and (allN (fun k => allN (fun j => allN (fun i => triOk C gq i j k) j) k) 11)
    (and (allN (fun j => allN (fun i => pairOk C gq gl i j) j) 11) (totOk C gq g0 tgt)))
/-- without the forms M1 to M4 -/
def check0 (C : Cert) (tgt : Nat) : Bool := check C (fun _ _ _ => 0) (fun _ _ => 0) (Nat.shiftLeft 1 183) tgt
end
end HE.N11.Box
