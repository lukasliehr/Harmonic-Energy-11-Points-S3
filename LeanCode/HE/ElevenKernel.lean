module

public import HE.ElevenData

/-!
# The local lemma for eleven points: the kernel program

The numbers of the finite inequalities `Crt`, as natural numbers. `D` is the denominator of the centre `c` and of `P`, the matrices `S` and `κ` have
the denominator `R = 2 ^ 56`. A signed number is a difference: `fooP - fooN`. (In the kernel, integers are about hundred times slower than natural
numbers.) The entries of `c`, `S`, `κ` are stored with an offset: `C' = D (1 + c)`, `S' = R (1 + S)`, `κ' = R (64 + κ)`.

`val o q` is the part of the row `o` in the inequality with the number `q`: 0 the constants, 1 the linear part, 2 the mixed quadratic part, 3 the
quadratic part on `S`, `4 + a`, `59 + a`, `114 + a` the three inequalities for the pair `a`.

This is a file without Mathlib.
-/

@[expose] public noncomputable section

namespace HE.L11

/-- The digit `k` with `w` bits. -/
def dig (w N k : Nat) : Nat := Nat.mod (Nat.shiftRight N (Nat.mul w k)) (Nat.pow 2 w)

/-- The number of a pair. -/
def tri (i j : Nat) : Nat :=
  match Nat.blt i j with
  | true => Nat.add i (Nat.div (Nat.mul j (Nat.sub j 1)) 2)
  | false => Nat.add j (Nat.div (Nat.mul i (Nat.sub i 1)) 2)

def gC (i j : Nat) : Nat := dig 128 CT (tri i j)
def gQ (i j : Nat) : Nat := dig 128 QT (tri i j)
def gS (m i j : Nat) : Nat := dig 57 (match m with | 0 => ST0 | _ => ST1) (tri i j)
def gG (f i j : Nat) : Nat := Nat.succ (dig 8 (match f with | 0 => GT0 | _ => GT1) (tri i j))

def nthN : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, n + 1 => nthN l n

/-- The rows of multipliers. -/
def kap (o i k : Nat) : Nat := dig 63 (nthN KT o) (Nat.add (Nat.mul 11 i) k)

/-- The sum over the numbers below `n` except `i` and `j`. -/
def soN (i j : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => match Nat.beq n i || Nat.beq n j with
    | true => soN i j f n
    | false => Nat.add (soN i j f n) (f n)
def so (i j : Nat) (f : Nat → Nat) : Nat := soN i j f 11

/-- The pairs. -/
def pl : List (Nat × Nat) :=
  [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5), (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 6),
   (4, 6), (5, 6), (0, 7), (1, 7), (2, 7), (3, 7), (4, 7), (5, 7), (6, 7), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8), (0, 9), (1, 9),
   (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9), (0, 10), (1, 10), (2, 10), (3, 10), (4, 10), (5, 10), (6, 10), (7, 10), (8, 10), (9, 10)]

def sumP (g : Nat → Nat → Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (i, j) :: l => Nat.add (g i j) (sumP g l)
/-- The sum over the pairs. -/
def se (g : Nat → Nat → Nat) : Nat := sumP g pl

def sq (x : Nat) : Nat := Nat.mul x x
/-- The absolute value of the difference. -/
def di (p n : Nat) : Nat := Nat.add (Nat.sub p n) (Nat.sub n p)

def D2 : Nat := Nat.mul D D
def D3 : Nat := Nat.mul D2 D
def D4 : Nat := Nat.mul D2 D2
/-- `R`, the offset of `κ'`, and `18` times its products with the other offsets -/
def R : Nat := Nat.pow 2 56
def B : Nat := Nat.pow 2 62
def BD : Nat := Nat.mul 18 (Nat.mul B D)
def BR : Nat := Nat.mul 18 (Nat.mul B R)
def q2 (i j : Nat) : Nat := sq (gQ i j)
def q3 (i j : Nat) : Nat := Nat.mul (q2 i j) (gQ i j)
def q4 (i j : Nat) : Nat := sq (q2 i j)
def q5 (i j : Nat) : Nat := Nat.mul (q4 i j) (gQ i j)
/-- The products of the powers of `D` and of `Q = D P`. -/
def a1 (i j : Nat) : Nat := Nat.mul 2 (Nat.mul D2 (gQ i j))
def a2 (i j : Nat) : Nat := Nat.mul D2 (q2 i j)
def a3 (i j : Nat) : Nat := Nat.mul 2 (Nat.mul D2 (q3 i j))
def a4 (i j : Nat) : Nat := Nat.mul D3 (gQ i j)
def a5 (i j : Nat) : Nat := Nat.mul D3 (q2 i j)
def a6 (i j : Nat) : Nat := Nat.mul 322 (Nat.mul D2 (q4 i j))
def a7 (i j : Nat) : Nat := Nat.mul 104 (Nat.mul D3 (q3 i j))

section rows

variable (o : Nat)

/-- `R s`, `R D U`, `R D V`, `R² U(S)`, `R² V(S)` -/
def sP (i j : Nat) : Nat := Nat.add (kap o i j) (kap o j i)
def sN : Nat := Nat.mul 2 B
def uP (i j : Nat) : Nat := so i j fun k => Nat.add (Nat.mul (kap o i k) (gC j k)) (Nat.mul (kap o j k) (gC i k))
def uN (i j : Nat) : Nat := so i j fun k => Nat.add (Nat.mul (kap o i k) (gC i k)) (Nat.mul (kap o j k) (gC j k))
def vP (i j : Nat) : Nat := Nat.add (uN o i j) BD
def vN (i j : Nat) : Nat := so i j fun k => Nat.add (Nat.mul D (Nat.add (kap o i k) (kap o j k))) (Nat.mul B (Nat.add (gC i k) (gC j k)))
def usP (m i j : Nat) : Nat := so i j fun k => Nat.add (Nat.mul (kap o i k) (gS m j k)) (Nat.mul (kap o j k) (gS m i k))
def usN (m i j : Nat) : Nat := so i j fun k => Nat.add (Nat.mul (kap o i k) (gS m i k)) (Nat.mul (kap o j k) (gS m j k))
def vsP (m i j : Nat) : Nat := Nat.add (usN o m i j) BR
def vsN (m i j : Nat) : Nat := so i j fun k => Nat.add (Nat.mul R (Nat.add (kap o i k) (kap o j k))) (Nat.mul B (Nat.add (gS m i k) (gS m j k)))

/-- `R D³ g` -/
def gP (i j : Nat) : Nat := Nat.add (Nat.add (Nat.mul (a1 i j) (sP o i j)) (Nat.mul D3 sN)) (Nat.add (Nat.mul (q2 i j) (uP o i j)) (Nat.mul (Nat.mul D (gQ i j)) (vP o i j)))
def gN (i j : Nat) : Nat := Nat.add (Nat.add (Nat.mul (a1 i j) sN) (Nat.mul D3 (sP o i j))) (Nat.add (Nat.mul (q2 i j) (uN o i j)) (Nat.mul (Nat.mul D (gQ i j)) (vN o i j)))
/-- `R D⁴ eL`, `R D⁴ fL` -/
def lP (i j : Nat) : Nat := Nat.add (Nat.mul (Nat.mul 2 (a2 i j)) (sP o i j)) (Nat.add (Nat.mul (Nat.mul 2 (q3 i j)) (uP o i j)) (Nat.mul (Nat.mul D (q2 i j)) (vP o i j)))
def lN (i j : Nat) : Nat := Nat.add (Nat.mul (Nat.mul 2 (a2 i j)) sN) (Nat.add (Nat.mul (Nat.mul 2 (q3 i j)) (uN o i j)) (Nat.mul (Nat.mul D (q2 i j)) (vN o i j)))
def fP (i j k : Nat) : Nat := Nat.add (Nat.mul (a2 i j) (kap o j k)) (Nat.mul (a4 i j) (kap o i k))
def fN (i j k : Nat) : Nat := Nat.add (Nat.mul (a2 i j) (kap o i k)) (Nat.mul (a4 i j) B)
/-- `2 R D⁵ eQ`, `R D⁵ fQ`, `2 R D⁵ hQ` -/
def eP (i j : Nat) : Nat := Nat.mul 2 (Nat.add (Nat.mul (a3 i j) (sP o i j)) (Nat.add (Nat.mul (Nat.mul 3 (q4 i j)) (uP o i j)) (Nat.mul (Nat.mul D (q3 i j)) (vP o i j))))
def eN (i j : Nat) : Nat := Nat.mul 2 (Nat.add (Nat.mul (a3 i j) sN) (Nat.add (Nat.mul (Nat.mul 3 (q4 i j)) (uN o i j)) (Nat.mul (Nat.mul D (q3 i j)) (vN o i j))))
def cP (i j k : Nat) : Nat := Nat.add (Nat.mul (a3 i j) (kap o j k)) (Nat.mul (a5 i j) (kap o i k))
def cN (i j k : Nat) : Nat := Nat.add (Nat.mul (a3 i j) (kap o i k)) (Nat.mul (a5 i j) B)
def hP (i j k : Nat) : Nat := Nat.add (cP o i j k) (cP o i k j)
def hN (i j k : Nat) : Nat := Nat.add (cN o i j k) (cN o i k j)
/-- `100 R D⁶ e3`, `100 R D⁶ f3`, `100 R² D⁶ b3` -/
def e3N (i j : Nat) : Nat := Nat.add (Nat.mul (Nat.mul 104 (Nat.mul D (q4 i j))) (di (Nat.add (Nat.mul (Nat.mul 2 D) (sP o i j)) (vP o i j)) (Nat.add (Nat.mul (Nat.mul 2 D) sN) (vN o i j))))
  (Nat.mul (Nat.mul 430 (q5 i j)) (di (uP o i j) (uN o i j)))
def f3N (i j k : Nat) : Nat := Nat.add (Nat.mul (a6 i j) (di (kap o j k) (kap o i k))) (Nat.mul (a7 i j) (di (kap o i k) B))
def b3N (m i j : Nat) : Nat := Nat.add (Nat.mul (e3N o i j) (di (gS m i j) R)) (Nat.add (Nat.mul (a6 i j) (di (usP o m i j) (usN o m i j)))
  (Nat.mul (a7 i j) (di (vsP o m i j) (vsN o m i j))))

/-- The number of the family. -/
def fam : Nat := match Nat.blt o 55 with | true => 0 | false => 1

/-- The intended linear part, times `R²`. -/
def tP (i j : Nat) : Nat :=
  match Nat.blt o 55 with
  | true => Nat.add (match Nat.beq o (tri i j) with | true => sq R | false => 0)
      (match pl.getD o (0, 0) with | (a, b) => Nat.mul R (Nat.add (Nat.add (gS 0 a b) (gS 0 i j)) (Nat.add (gS 1 a b) (gS 1 i j))))
  | false => Nat.mul R (gS (Nat.sub o 55) i j)
def tN (i j : Nat) : Nat :=
  match Nat.blt o 55 with
  | true => (match pl.getD o (0, 0) with | (a, b) => Nat.add (Nat.add (Nat.mul (gS 0 a b) (gS 0 i j)) (Nat.mul (gS 1 a b) (gS 1 i j))) (Nat.mul 2 (sq R)))
  | false => sq R
/-- The linear part minus the intended one, times `R² D⁴`. -/
def linP (i j : Nat) : Nat := Nat.add (Nat.mul R (Nat.add (lP o i j) (so i j fun k => Nat.add (fP o i k j) (fP o j k i)))) (Nat.mul D4 (tN o i j))
def linN (i j : Nat) : Nat := Nat.add (Nat.mul R (Nat.add (lN o i j) (so i j fun k => Nat.add (fN o i k j) (fN o j k i)))) (Nat.mul D4 (tP o i j))
/-- The quadratic part applied to `S m`, times `2 R² D⁵`. -/
def oP (m i j : Nat) : Nat := Nat.add (Nat.add (Nat.mul (eP o i j) (gS m i j)) (Nat.mul (eN o i j) R))
  (so i j fun k => Nat.add (Nat.add (Nat.mul (hP o i j k) (gS m i k)) (Nat.mul (hP o j i k) (gS m j k))) (Nat.mul R (Nat.add (hN o i j k) (hN o j i k))))
def oN (m i j : Nat) : Nat := Nat.add (Nat.add (Nat.mul (eN o i j) (gS m i j)) (Nat.mul (eP o i j) R))
  (so i j fun k => Nat.add (Nat.add (Nat.mul (hN o i j k) (gS m i k)) (Nat.mul (hN o j i k) (gS m j k))) (Nat.mul R (Nat.add (hP o i j k) (hP o j i k))))
/-- times `2 R³ D⁵` -/
def yy (m l : Nat) : Nat := di (se fun i j => Nat.add (Nat.mul (gS m i j) (oP o l i j)) (Nat.mul R (oN o l i j)))
  (se fun i j => Nat.add (Nat.mul (gS m i j) (oN o l i j)) (Nat.mul R (oP o l i j)))
/-- The matrix without signs applied to the weights once and twice, times `2 R D⁵` and `4 R² D¹⁰`. -/
def hA (i j k : Nat) : Nat := di (hP o i j k) (hN o i j k)
def eA (i j : Nat) : Nat := di (eP o i j) (eN o i j)
def w1 (i j : Nat) : Nat := Nat.add (Nat.mul (eA o i j) (gG (fam o) i j))
  (so i j fun k => Nat.add (Nat.mul (hA o i j k) (gG (fam o) i k)) (Nat.mul (hA o j i k) (gG (fam o) j k)))
def w2 (i j : Nat) : Nat := Nat.add (Nat.mul (eA o i j) (w1 o i j))
  (so i j fun k => Nat.add (Nat.mul (hA o i j k) (w1 o i k)) (Nat.mul (hA o j i k) (w1 o j k)))
def fr (i j : Nat) : Nat := Nat.add (sq (e3N o i j)) (so i j fun k => Nat.add (sq (f3N o i j k)) (sq (f3N o j i k)))

/-- The part of the row `o` in the inequality `q`. -/
def val (q : Nat) : Nat :=
  match q with
  | 0 => sq (di (se (gP o)) (se (gN o)))
  | 1 => se fun i j => sq (di (linP o i j) (linN o i j))
  | 2 => Nat.add (se fun i j => sq (di (oP o 0 i j) (oN o 0 i j))) (se fun i j => sq (di (oP o 1 i j) (oN o 1 i j)))
  | 3 => Nat.add (Nat.add (sq (yy o 0 0)) (sq (yy o 0 1))) (Nat.add (sq (yy o 1 0)) (sq (yy o 1 1)))
  | q + 4 =>
    match Nat.blt q 55, Nat.blt q 110 with
    | true, _ => match pl.getD q (0, 0) with | (i, j) => w2 o i j
    | false, true => match pl.getD (Nat.sub q 55) (0, 0) with | (i, j) => fr o i j
    | false, false => match pl.getD (Nat.sub q 110) (0, 0) with | (i, j) => Nat.add (sq (b3N o 0 i j)) (sq (b3N o 1 i j))

end rows

/-- The units of the rounded bounds. -/
def unit (q : Nat) : Nat :=
  match q with
  | 0 => 750 | 1 => 1128 | 2 => 1443 | 3 => 1523
  | q + 4 => match Nat.blt q 55, Nat.blt q 110 with | true, _ => 1339 | false, true => 1595 | false, false => 1703

/-- The sum of the parts of the rows `a, …, a + n - 1`. -/
def sumR (q a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => Nat.add (sumR q a n) (val (Nat.add a n) q)

def allB (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => match f n with | true => allB f n | false => false

/-- The check for some rows: `T` contains the rounded bounds. -/
def chk (T a n : Nat) : Bool := allB (fun q => Nat.ble (sumR q a n) (Nat.shiftLeft (dig 64 T q) (unit q))) 169

end HE.L11
