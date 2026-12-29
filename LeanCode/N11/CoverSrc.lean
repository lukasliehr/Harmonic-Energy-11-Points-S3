import N11.CoverSound
import N11.FormCov

/-!
# The sources of a covering graph

`Got P T K`: the boxes of all nodes `m` of the table `T` with binary digit `m` of `K` equal to 1 are covered. `Got.add`: a list of certificates (`AllCov`, made by
`cov_certs`) for the nodes `ks`, in any order. `Got.sub`: nodes whose boxes are contained in the boxes of nodes of another graph. `Got.self`: the box where `P`
holds by definition. `Got.all`: all nodes below `S`.
-/

namespace HE.N11.Dag

open HE HE.N11.Cover Finset

variable {P : Conf → Prop}

/-- the box `b` of a certificate is the box of the word `w` -/
noncomputable def src1 (w b : Nat) : Bool := an (Nat.beq (Nat.add (hL w) (hU b)) (hL b)) (Nat.beq (Nat.add (hU w) (Nat.add (hL b) (hU b))) Gd)
/-- the boxes `bs` are the boxes of the nodes `ks` -/
noncomputable def srcsAt (T : Tr) (bs : List Nat) : List Nat → Bool :=
  List.rec (fun ks => List.rec true (fun _ _ _ => false) ks) (fun b _ g ks => List.rec false (fun k l _ => an (src1 (T.get k) b) (g l)) ks) bs
/-- the boxes of the nodes `ms` of `T` are contained in the boxes of the nodes `ns` of `T'` -/
noncomputable def subsAt (T T' : Tr) (ms : List Nat) : List Nat → Bool :=
  List.rec (fun ks => List.rec true (fun _ _ _ => false) ks)
    (fun m _ g ks => List.rec false (fun k l _ => an (an (ge (hL (T.get m)) (hL (T'.get k)) 0) (ge (hU (T.get m)) (hU (T'.get k)) 0)) (g l)) ks) ms
/-- the set `K` with the elements of a list -/
noncomputable def setOf (ks : List Nat) (K : Nat) : Nat := List.rec K (fun k _ s => Nat.lor (Nat.shiftLeft 1 k) s) ks

theorem setOf_bit (K m : ℕ) : ∀ ks : List ℕ, (setOf ks K).testBit m = true ↔ m ∈ ks ∨ K.testBit m = true
  | [] => ⟨Or.inr, fun h => h.resolve_left List.not_mem_nil⟩
  | k :: ks => by
    show (Nat.shiftLeft 1 k ||| setOf ks K).testBit m = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, setOf_bit K m ks, bit_iff, List.mem_cons, or_assoc, eq_comm]

/-- the nodes in the set `K` are covered -/
def Got (P : Conf → Prop) (T : Tr) (K : ℕ) : Prop := ∀ m, K.testBit m = true → CovW P (T.get m)

theorem Got.zero {T : Tr} : Got P T 0 := fun m h => absurd h (by simp)

theorem Got.list {T : Tr} {K K' : ℕ} {ks : List ℕ} (h : Got P T K) (h1 : ∀ k ∈ ks, CovW P (T.get k)) (hK : Nat.beq (setOf ks K) K' = true) : Got P T K' := by
  intro m hm
  rw [← Nat.eq_of_beq_eq_true hK, setOf_bit] at hm
  exact hm.elim (h1 m) (h m)

theorem srcsAt_sound {T : Tr} : ∀ {bs ks : List ℕ}, srcsAt T bs ks = true → AllCov bs → ∀ k ∈ ks, CovW P (T.get k)
  | [], [], _, _, _, h => absurd h List.not_mem_nil
  | [], _ :: _, h, _, _, _ => absurd (show false = true from h) Bool.false_ne_true
  | _ :: _, [], _, _, _, h => absurd h List.not_mem_nil
  | b :: bs, k :: ks, h, hb, m, hm => by
    have h' : an (an (Nat.beq (hL (T.get k) + hU b) (hL b)) (Nat.beq (hU (T.get k) + (hL b + hU b)) Gd)) (srcsAt T bs ks) = true := h
    rw [an_iff, an_iff] at h'
    rcases List.mem_cons.1 hm with rfl | g
    · exact src_sound (Nat.eq_of_beq_eq_true h'.1.1) (Nat.eq_of_beq_eq_true h'.1.2) (hb b List.mem_cons_self P)
    · exact srcsAt_sound h'.2 (fun c hc => hb c (List.mem_cons_of_mem _ hc)) m g

theorem subsAt_sound {T T' : Tr} {n : ℕ} (hT : ∀ m < n, CovW P (T'.get m)) : ∀ {ms ns : List ℕ}, subsAt T T' ms ns = true → (∀ k ∈ ns, k < n) → ∀ m ∈ ms, CovW P (T.get m)
  | [], _, _, _, _, h => absurd h List.not_mem_nil
  | _ :: _, [], h, _, _, _ => absurd (show false = true from h) Bool.false_ne_true
  | m :: ms, k :: ks, h, hn, r, hr => by
    have h' : an (an (ge (hL (T.get m)) (hL (T'.get k)) 0) (ge (hU (T.get m)) (hU (T'.get k)) 0)) (subsAt T T' ms ks) = true := h
    rw [an_iff] at h'
    rcases List.mem_cons.1 hr with rfl | g
    · exact sub_sound h'.1 (hT k (hn k List.mem_cons_self))
    · exact subsAt_sound hT h'.2 (fun c hc => hn c (List.mem_cons_of_mem _ hc)) r g

/-- **Certificates** for the nodes `ks`. -/
theorem Got.add {T : Tr} {K K' : ℕ} {bs : List ℕ} (h : Got P T K) (hb : AllCov bs) (ks : List ℕ) (h1 : srcsAt T bs ks = true) (hK : Nat.beq (setOf ks K) K' = true) : Got P T K' :=
  h.list (srcsAt_sound h1 hb) hK

/-- **Nodes in boxes of another graph.** -/
theorem Got.sub {T T' : Tr} {K K' n : ℕ} (h : Got P T K) (hT : ∀ m < n, CovW P (T'.get m)) (ms ns : List ℕ) (h1 : subsAt T T' ms ns = true) (hn : ∀ k ∈ ns, k < n)
    (hK : Nat.beq (setOf ms K) K' = true) : Got P T K' :=
  h.list (subsAt_sound hT h1 hn) hK

/-- **The box `b` where `P` holds by definition.** -/
theorem Got.self {T : Tr} {K K' : ℕ} (h : Got P T K) {b : ℕ} (hP : Cov P (bLo b) (bHi b)) (k : ℕ) (h1 : src1 (T.get k) b = true) (hK : Nat.beq (setOf [k] K) K' = true) : Got P T K' :=
  h.list (fun m hm => by
    rw [List.mem_singleton.1 hm]
    have h' : an (Nat.beq (hL (T.get k) + hU b) (hL b)) (Nat.beq (hU (T.get k) + (hL b + hU b)) Gd) = true := h1
    rw [an_iff] at h'
    exact src_sound (Nat.eq_of_beq_eq_true h'.1) (Nat.eq_of_beq_eq_true h'.2) hP) hK

theorem Got.union {T : Tr} {K L M : ℕ} (h : Got P T K) (g : Got P T L) (hM : Nat.beq (Nat.lor K L) M = true) : Got P T M := fun m hm => by
  have e : K ||| L = M := Nat.eq_of_beq_eq_true hM
  rw [← e, Nat.testBit_or, Bool.or_eq_true] at hm
  exact hm.elim (h m) (g m)

theorem Got.all {T : Tr} {K S : ℕ} (h : Got P T K) (hK : Nat.beq (Nat.succ K) (Nat.shiftLeft 1 S) = true) : ∀ m < S, CovW P (T.get m) := fun m hm => by
  have e : K + 1 = 1 <<< S := Nat.eq_of_beq_eq_true hK
  rw [Nat.one_shiftLeft] at e
  refine h m ?_
  rw [show K = 2 ^ S - 1 by omega, Nat.testBit_two_pow_sub_one, decide_eq_true_iff]
  exact hm

end HE.N11.Dag
