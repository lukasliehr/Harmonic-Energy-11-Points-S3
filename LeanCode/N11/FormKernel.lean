import N11.BoxKernel

/-!
# The forms M1, M2, M3 in the checker of the labelled bounds (natural numbers only)

For matrices `w c` (`11 x 11`) and symmetric matrices `m c`, `c < nq`, and the Gram matrix `T` of 11 points in `R^4`:
`∑ c, (32 ‖X' w X‖^2 - 8 (tr (w T))^2 + 8 (tr (m T))^2) ≥ 0`. `ZG p q r s` is the symmetric coefficient of `T p q * T r s`, with the offset `3 nq 2^130`.
Coefficients of pairs without a common point are at most `2^kg`; the others go to the triples (`gqG`), to the pairs (`glG`) and to the constant (`g0G`).
`pn` is the factor of a penalty `∑ (D (1 + t) - c)^2` (zero for ordinary certificates).
-/

namespace HE.N11.Box

/-- `gx`: digits of 64 bits, rows of `nq` digits: 121 rows `w p q` (number `11 p + q`), then 66 rows `m p q`, `p ≤ q` (number `p + q (q + 1) / 2`). -/
structure GForm where
  nq : Nat
  gx : Nat
  kg : Nat
  pn : Nat

noncomputable section
variable (G : GForm)

def rwG (r : Nat) : Nat := dg (Nat.mul 64 G.nq) G.gx (Nat.mul (Nat.mul 64 G.nq) r)
/-- a row with digits at the distance 144, in both orders -/
def fwG (r : Nat) : Nat := sumN (fun q => Nat.shiftLeft (dg 64 (rwG G r) (Nat.mul 64 q)) (Nat.mul 144 q)) G.nq
def bwG (r : Nat) : Nat := sumN (fun q => Nat.shiftLeft (dg 64 (rwG G r) (Nat.mul 64 q)) (Nat.mul 144 (Nat.sub (Nat.pred G.nq) q))) G.nq
/-- `2^64` at every digit -/
def JG : Nat := sumN (fun q => Nat.shiftLeft 1 (Nat.add (Nat.mul 144 q) 64)) G.nq
def ix (p q : Nat) : Nat := Nat.add (Nat.mul 11 p) q
def iy (p q : Nat) : Nat := Nat.add 121 (Nat.add p (Nat.shiftRight (Nat.mul q (Nat.succ q)) 1))
/-- `a b + a' b'` with the complements: twice the product of the rows plus a constant -/
def d2 (J a b : Nat) : Nat := Nat.add (Nat.mul a b) (Nat.mul (Nat.sub J a) (Nat.sub J b))
def dm (J a b : Nat) : Nat := Nat.add (Nat.mul a (Nat.sub J b)) (Nat.mul (Nat.sub J a) b)
def dw (p q r s : Nat) : Nat := d2 (JG G) (fwG G (ix p q)) (bwG G (ix r s))
def ZG (p q r s : Nat) : Nat :=
  dg 144 (Nat.add (Nat.add (Nat.shiftLeft (Nat.add (Nat.add (dw G p r q s) (dw G q r p s)) (Nat.add (dw G r p s q) (dw G s p r q))) 2)
      (dm (Nat.shiftLeft (JG G) 1) (Nat.add (fwG G (ix p q)) (fwG G (ix q p))) (Nat.add (bwG G (ix r s)) (bwG G (ix s r)))))
    (Nat.shiftLeft (d2 (JG G) (fwG G (iy p q)) (bwG G (iy r s))) 2)) (Nat.mul 144 (Nat.pred G.nq))
def KG : Nat := Nat.shiftLeft (Nat.mul 3 G.nq) 130
/-- the coefficient is between `-2^k` and `2^k` -/
def near (k p q r s : Nat) : Bool :=
  and (Nat.ble (KG G) (Nat.add (ZG G p q r s) (Nat.shiftLeft 1 k))) (Nat.ble (ZG G p q r s) (Nat.add (KG G) (Nat.shiftLeft 1 k)))
/-- the coefficient with the offset `2^128` -/
def zt (p q r s : Nat) : Nat := Nat.sub (Nat.add (ZG G p q r s) (Nat.shiftLeft 1 128)) (KG G)

def gqG (C : Cert) (i j k : Nat) : Nat :=
  Nat.shiftLeft (Nat.add (Nat.add (Nat.mul (Nat.add (zt G i j i k) (Nat.sub pM (Nat.shiftLeft 1 128))) (mm (T C i j 192) (T C i k 2112)))
      (Nat.mul (Nat.add (zt G i j j k) (Nat.sub pM (Nat.shiftLeft 1 128))) (mm (T C i j 192) (T C j k 2880))))
    (Nat.mul (Nat.add (zt G i k j k) (Nat.sub pM (Nat.shiftLeft 1 128))) (mm (T C i k 2112) (T C j k 2880)))) 2
def glG (C : Cert) (i j : Nat) : Nat :=
  Nat.add (Nat.shiftLeft (Nat.add (Nat.mul (Nat.add (zt G i j i j) (Nat.sub pN (Nat.shiftLeft 1 128))) (Nat.land (sq (te C i j)) mN))
      (Nat.shiftLeft (Nat.mul (Nat.add (sumN (fun r => zt G i j r r) 11) (Nat.sub pN (Nat.shiftLeft 11 128))) (te C i j)) 23)) 1)
    (Nat.shiftLeft (Nat.mul G.pn (sq (hh C i j))) 512)
def g0G : Nat :=
  Nat.sub (Nat.add (Nat.add (Nat.shiftLeft 1 183) (Nat.shiftLeft (sumN (fun s => sumN (fun r => zt G r r s s) 11) 11) 45)) (Nat.shiftLeft 7321 (Nat.add G.kg 46)))
    (Nat.shiftLeft 121 173)

/-- the sizes of all coefficients -/
def gOk : Bool :=
  and (and (and (Nat.ble 1 G.nq) (Nat.ble G.nq 66)) (and (Nat.ble G.kg 128) (Nat.ble G.pn (Nat.shiftLeft 1 120))))
    (and (and (allN (fun s => allN (fun r => near G 128 r r s s) 11) 11)
        (allN (fun j => allN (fun i => and (near G 128 i j i j) (allN (fun r => near G 128 i j r r) 11)) j) 11))
      (and (allN (fun k => allN (fun j => allN (fun i => and (near G 128 i j i k) (and (near G 128 i j j k) (near G 128 i k j k))) j) k) 11)
        (allN (fun s => allN (fun r => allN (fun q => cond (or (Nat.beq q r) (Nat.beq q s)) true (allN (fun p => cond (Nat.blt p r) (near G G.kg p q r s) true) q)) 11) s) 11)))
def check1 (C : Cert) (tgt : Nat) : Bool := and (gOk G) (check C (gqG G C) (glG G C) (g0G G) tgt)
end
end HE.N11.Box
