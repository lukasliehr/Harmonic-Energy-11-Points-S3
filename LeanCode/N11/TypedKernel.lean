/-!
# Typed three-point certificates: the kernel program

For the types `d1, d2, d3` of the pairs `01, 02, 12` of three points the certificate gives a polynomial in three variables `x_0, x_1, x_2` (`cleared`): the function of
the typed three-point bound times `(s_0 s_1 s_2)^2`, where `D` times the inner product of the pair `h` is `w_h = c + r x_h`, `|x_h| ≤ 1`, and `s_h = D - w_h`.
`resid` is `cleared` minus the weighted sums of squares of the certificate. All polynomials are expressions (`Ex`), and the kernel computes the value of `resid` at
`x_0 = 2^W, x_1 = 2^(W k1), x_2 = 2^(W k2)`; the digits of this number are the coefficients of the polynomial, and they have to be tiny.

This is a file without Mathlib.
-/

namespace HE.N11.Ty

/-- `x_0^a x_1^b x_2^c`, with the number `i` of the digit of its coefficient -/
structure Mon where
  i : Nat
  a : Nat
  b : Nat
  c : Nat

/-- Polynomials in three variables. The coefficients in `p1` and `sqs` are digits of `w` bits minus `2^(w-1)`. -/
inductive Ex where
  | cst (z : Int)
  | var (v : Nat)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  /-- a polynomial of the variable `v` with `n` coefficients -/
  | p1 (v w n h : Nat)
  /-- the sum of the squares of the polynomials `hs` with the monomials `ms` -/
  | sqs (ms : List Mon) (w : Nat) (hs : List Nat)

/-- `W`, `k1`, `k2`: the variables are `2^W, 2^(W k1), 2^(W k2)` -/
structure Lay where
  W : Nat
  k1 : Nat
  k2 : Nat

/-- the exponent of the variable `v` -/
noncomputable def Lay.e (L : Lay) (v : Nat) : Nat := Nat.mul L.W (Nat.rec 1 (fun n _ => Nat.rec L.k1 (fun _ _ => L.k2) n) v)
/-- the exponent of a monomial -/
noncomputable def Lay.m (L : Lay) (m : Mon) : Nat := Nat.mul L.W (Nat.add m.a (Nat.add (Nat.mul L.k1 m.b) (Nat.mul L.k2 m.c)))

/-- the digit `i` -/
noncomputable def dgt (w h i : Nat) : Nat := Nat.mod (Nat.shiftRight h (Nat.mul w i)) (Nat.shiftLeft 1 w)

/-- the digits of `h` at the places `s i` -/
noncomputable def up (s w h n : Nat) : Nat := Nat.rec 0 (fun i r => Nat.add r (Nat.shiftLeft (dgt w h i) (Nat.mul s i))) n
noncomputable def bi (s w n : Nat) : Nat := Nat.rec 0 (fun i r => Nat.add r (Nat.shiftLeft (Nat.shiftLeft 1 (Nat.pred w)) (Nat.mul s i))) n
noncomputable def up3 (L : Lay) (w h : Nat) (ms : List Mon) : Nat := List.rec 0 (fun m _ r => Nat.add (Nat.shiftLeft (dgt w h m.i) (L.m m)) r) ms
noncomputable def bi3 (L : Lay) (w : Nat) (ms : List Mon) : Nat := List.rec 0 (fun m _ r => Nat.add (Nat.shiftLeft (Nat.shiftLeft 1 (Nat.pred w)) (L.m m)) r) ms

/-- `f x`, where the kernel computes `x` first -/
noncomputable def fc (x : Nat) (f : Nat → Nat) : Nat := Nat.rec (f 0) (fun k _ => f (Nat.succ k)) x

/-- `(p - b)^2` -/
noncomputable def sq1 (p b : Nat) : Nat := fc p fun p => fc (Nat.add (Nat.sub p b) (Nat.sub b p)) fun d => Nat.mul d d
noncomputable def sqsum (L : Lay) (w : Nat) (ms : List Mon) (hs : List Nat) : Nat :=
  fc (bi3 L w ms) fun b => List.rec 0 (fun h _ r => Nat.add (sq1 (up3 L w h ms) b) r) hs

/-- the value of a polynomial -/
noncomputable def ek (L : Lay) (e : Ex) : Int :=
  Ex.rec (fun z => z) (fun v => Int.ofNat (Nat.shiftLeft 1 (L.e v))) (fun _ _ a b => Int.add a b) (fun _ _ a b => Int.sub a b) (fun _ _ a b => Int.mul a b)
    (fun v w n h => Int.subNatNat (up (L.e v) w h n) (bi (L.e v) w n)) (fun ms w hs => Int.ofNat (sqsum L w ms hs)) e

noncomputable def len {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ r => Nat.succ r) l
/-- the degree of a monomial, at most `d` for all monomials of the list -/
noncomputable def mdg (ms : List Mon) : Nat := List.rec 0 (fun m _ r => Nat.max (Nat.add m.a (Nat.add m.b m.c)) r) ms
/-- a bound for the sum of the absolute values of the coefficients -/
noncomputable def nb (e : Ex) : Nat :=
  Ex.rec (fun z => z.natAbs) (fun _ => 1) (fun _ _ a b => Nat.add a b) (fun _ _ a b => Nat.add a b) (fun _ _ a b => Nat.mul a b)
    (fun _ w n _ => Nat.mul n (Nat.shiftLeft 1 (Nat.pred w)))
    (fun ms w hs => Nat.mul (len hs) (Nat.pow (Nat.mul (len ms) (Nat.shiftLeft 1 (Nat.pred w))) 2)) e
/-- a bound for the degree -/
noncomputable def dg (e : Ex) : Nat :=
  Ex.rec (fun _ => 0) (fun _ => 1) (fun _ _ a b => Nat.max a b) (fun _ _ a b => Nat.max a b) (fun _ _ a b => Nat.add a b)
    (fun _ _ n _ => Nat.pred n) (fun ms _ _ => Nat.mul (mdg ms) 2) e

noncomputable def an (a b : Bool) : Bool := Bool.rec false b a

/-- `2^(W i)`, summed over `i < n` -/
noncomputable def ones (W n : Nat) : Nat := Nat.div (Nat.pred (Nat.shiftLeft 1 (Nat.mul W n))) (Nat.pred (Nat.shiftLeft 1 W))
/-- all `n` digits of `v` (of `W` bits) are between `-2^d` and `2^d` -/
noncomputable def small (W n d : Nat) (v : Int) : Bool :=
  Int.rec (fun t => an (Nat.blt t (Nat.shiftLeft 1 (Nat.mul W n))) (Nat.beq (Nat.land t (Nat.mul (ones W n) (Nat.sub (Nat.shiftLeft 1 W) (Nat.shiftLeft 1 (Nat.succ d))))) 0)) (fun _ => false)
    (Int.add v (Int.ofNat (Nat.shiftLeft (ones W n) d)))

/-! ## The data of a certificate -/

/-- a directed type: the classes of the two points, the number of the reversed type, and the interval `(c ± r) / D` -/
structure Dt where
  a : Nat
  b : Nat
  rev : Nat
  c : Int
  r : Nat
/-- a polynomial in one variable: digits of `w` bits, `n` coefficients -/
structure P1 where
  w : Nat
  n : Nat
  h : Nat
/-- polynomials in one variable with the same `w` and `n` -/
structure PL where
  w : Nat
  n : Nat
  hs : List Nat

structure Cert where
  D : Nat
  dt : List Dt
  /-- the weights of the kernels `Q_k` -/
  co : List Nat
  /-- for every directed type and every `k`: the rows of the matrix `L`, as polynomials, one for each column -/
  ker : List (List PL)
  mu : List P1
  /-- for every directed type and every class of the third point -/
  sh : List (List P1)
  cb : Nat
  cm : Nat
  ca : Nat
  cs : Nat

/-- a pattern: three directed types, the constant, and the squares -/
structure Pat where
  d1 : Nat
  d2 : Nat
  d3 : Nat
  lam : Int
  /-- the coefficients of the remainder are at most `2^d` -/
  d : Nat
  zd : Nat
  zq : Nat
  m0 : List Mon
  w0 : Nat
  h0 : List Nat
  m1 : List Mon
  w1 : Nat
  h1 : List Nat
  m2 : List Mon
  w2 : Nat
  h2 : List Nat
  m3 : List Mon
  w3 : Nat
  h3 : List Nat
  m4 : List Mon
  w4 : Nat
  h4 : List Nat

noncomputable def nt {α : Type} (l : List α) (i : Nat) (z : α) : α := List.rec (fun _ => z) (fun x _ g i => Nat.rec x (fun j _ => g j) i) l i

noncomputable def Cert.t (C : Cert) (d : Nat) : Dt := nt C.dt d ⟨0, 0, 0, 0, 0⟩
noncomputable def Cert.k (C : Cert) (d : Nat) : List PL := nt C.ker d []
noncomputable def Cert.u (C : Cert) (d : Nat) : P1 := nt C.mu d ⟨0, 0, 0⟩
noncomputable def Cert.s (C : Cert) (d c : Nat) : P1 := nt (nt C.sh d []) c ⟨0, 0, 0⟩

/-! ## The polynomial of a pattern -/

def nn (n : Nat) : Ex := .cst (Int.ofNat n)
def P1.ex (p : P1) (v : Nat) : Ex := .p1 v p.w p.n p.h
def sqr (a : Ex) : Ex := .mul a a

/-- `D` times the inner product -/
noncomputable def Cert.w (C : Cert) (v d : Nat) : Ex := .add (.cst (C.t d).c) (.mul (nn (C.t d).r) (.var v))

/-- `∑ p(x_v) q(x_v')` over the columns -/
noncomputable def cols (v v' : Nat) (A B : PL) : Ex :=
  List.rec (fun _ => .cst 0) (fun h _ g l => List.rec (.cst 0) (fun h' t _ => .add (.mul (.p1 v A.w A.n h) (.p1 v' B.w B.n h')) (g t)) l) A.hs B.hs

/-- the sum over `k`: `co_k Q_k ∑ ...`, where `q0, q1` are the kernels for `k` and `k + 1` -/
noncomputable def rootS (E V : Ex) (v v' : Nat) (co : List Nat) : List PL → List PL → Nat → Ex → Ex → Ex :=
  List.rec (fun _ _ _ _ _ => .cst 0)
    (fun c _ g A B k q0 q1 => List.rec (.cst 0) (fun a A' _ => List.rec (.cst 0) (fun b B' _ =>
      .add (.mul (.mul (nn c) q0) (cols v v' a b))
        (g A' B' (Nat.succ k) q1 (.sub (.mul (.mul (nn (Nat.add (Nat.mul 2 k) 3)) E) q1) (.mul (.mul (nn (Nat.mul (Nat.succ k) (Nat.succ k))) V) q0)))) B) A) co

/-- the rooted form for the types `a, b`, with `x = D u`, `y = D v`, `z = D w` -/
noncomputable def Cert.S (C : Cert) (a b v v' : Nat) (x y z : Ex) : Ex :=
  rootS (.sub (.mul (nn C.D) z) (.mul x y)) (.mul (.sub (nn (Nat.mul C.D C.D)) (sqr x)) (.sub (nn (Nat.mul C.D C.D)) (sqr y))) v v' C.co (C.k a) (C.k b) 0 (.cst 1)
    (.sub (.mul (nn C.D) z) (.mul x y))

/-- the part of a pair of the type `d` with a third point of the class `c` -/
noncomputable def Cert.pair (C : Cert) (v d c : Nat) (x : Ex) : Ex :=
  .add (.sub (.mul (.mul (nn C.cm) (.sub (nn (Nat.mul C.D C.D)) (sqr x))) (.add ((C.u d).ex v) ((C.u (C.t d).rev).ex v)))
    (.mul (nn C.cb) (.add (C.S d d v v x x (nn C.D)) (C.S (C.t d).rev (C.t d).rev v v x x (nn C.D))))) (.mul (nn C.cs) ((C.s d c).ex v))

/-- the balance term: `(D z - x y) μ_d(x) s_x^4 s_z^2` -/
noncomputable def Cert.B (C : Cert) (v d : Nat) (x y z : Ex) : Ex :=
  .mul (.mul (.sub (.mul (nn C.D) z) (.mul x y)) ((C.u d).ex v)) (.mul (sqr (sqr (.sub (nn C.D) x))) (sqr (.sub (nn C.D) z)))

noncomputable def Cert.cleared (C : Cert) (d1 d2 d3 : Nat) (lam : Int) : Ex :=
  (fun x y z : Ex => (fun s t u : Ex =>
    .add (.mul (.sub (.add (.add (C.pair 0 d1 (C.t d2).b x) (C.pair 1 d2 (C.t d1).b y)) (C.pair 2 d3 (C.t d1).a z))
        (.add (.mul (nn (Nat.mul 18 C.cb)) (.add (.add (C.S d1 d2 0 1 x y z) (C.S (C.t d1).rev d3 0 2 x z y)) (C.S (C.t d2).rev (C.t d3).rev 1 2 y z x))) (.cst lam)))
        (sqr (.mul s (.mul t u))))
      (.add (.mul (nn (Nat.mul 9 C.cm)) (.add (.add (.add (C.B 0 d1 x y z) (C.B 1 d2 y x z)) (.add (C.B 0 (C.t d1).rev x z y) (C.B 2 d3 z x y)))
          (.add (C.B 1 (C.t d2).rev y z x) (C.B 2 (C.t d3).rev z y x))))
        (.mul (nn C.ca) (.add (.add (.mul s (sqr (.mul t u))) (.mul t (sqr (.mul s u)))) (.mul u (sqr (.mul s t)))))))
    (.sub (nn C.D) x) (.sub (nn C.D) y) (.sub (nn C.D) z)) (C.w 0 d1) (C.w 1 d2) (C.w 2 d3)

/-- `1 - x_v^2` -/
def one1 (v : Nat) : Ex := .sub (.cst 1) (sqr (.var v))
/-- `D^3 det` for `x = D u`, `y = D v`, `z = D w` -/
def det (D : Nat) (x y z : Ex) : Ex :=
  .sub (.add (nn (Nat.mul D (Nat.mul D D))) (.mul (nn 2) (.mul x (.mul y z)))) (.mul (nn D) (.add (.add (sqr x) (sqr y)) (sqr z)))

/-- the weighted sums of squares -/
noncomputable def Cert.squares (C : Cert) (P : Pat) : Ex :=
  .add (.mul (nn P.zd) (.add (.add (.sqs P.m0 P.w0 P.h0) (.mul (one1 0) (.sqs P.m1 P.w1 P.h1))) (.add (.mul (one1 1) (.sqs P.m2 P.w2 P.h2)) (.mul (one1 2) (.sqs P.m3 P.w3 P.h3)))))
    (.mul (nn P.zq) (.mul (det C.D (C.w 0 P.d1) (C.w 1 P.d2) (C.w 2 P.d3)) (.sqs P.m4 P.w4 P.h4)))

/-- **The test of a pattern.** `W`: bits of a digit, `G`: the degree, `k1, k2`: the layout. -/
noncomputable def patOk (C : Cert) (W G k1 k2 : Nat) (P : Pat) : Bool :=
  (fun e : Ex => an (Nat.ble (dg e) G) (an (Nat.blt (nb e) (Nat.shiftLeft 1 (Nat.pred W))) (small W (Nat.succ (Nat.mul k2 G)) P.d (ek ⟨W, k1, k2⟩ e))))
    (.sub (C.cleared P.d1 P.d2 P.d3 P.lam) (C.squares P))

/-- all patterns -/
noncomputable def patsOk (C : Cert) (W G k1 k2 : Nat) (Ps : List Pat) : Bool := List.rec true (fun P _ r => an (patOk C W G k1 k2 P) r) Ps

end HE.N11.Ty
