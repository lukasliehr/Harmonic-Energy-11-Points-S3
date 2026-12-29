import N11.CoverSrc
import N11.Near

/-!
# Eleven points: the assembly

`Got.to`: the certificates of one module (`AllCov bs`, made by `cov_certs`) for the sources of a covering graph `T` with `S` sources; `ks` are the numbers of the nodes, in the
order of the certificates; a number that is not below `S` marks a certificate that this graph does not use. `near11_of_parts`: the theorem from the three coverings.
-/

namespace HE.N11.Dag

open HE HE.N11.Cover Finset

variable {P : Conf → Prop}

/-- the box `b` of every certificate is the box of its node -/
noncomputable def srcsTo (T : Tr) (S : Nat) (bs : List Nat) : List Nat → Bool :=
  List.rec (fun ks => List.rec true (fun _ _ _ => false) ks)
    (fun b _ g ks => List.rec false (fun k l _ => an (Bool.rec true (src1 (T.get k) b) (Nat.blt k S)) (g l)) ks) bs
/-- the set `K` with the elements of a list that are below `S` -/
noncomputable def setTo (S : Nat) (ks : List Nat) (K : Nat) : Nat :=
  List.rec K (fun k _ s => Bool.rec s (Nat.lor (Nat.shiftLeft 1 k) s) (Nat.blt k S)) ks

theorem setTo_bit (S K m : ℕ) : ∀ ks : List ℕ, (setTo S ks K).testBit m = true → (m ∈ ks ∧ m < S) ∨ K.testBit m = true
  | [] => fun h => Or.inr h
  | k :: ks => fun h => by
    have h' : (Bool.rec (setTo S ks K) (Nat.shiftLeft 1 k ||| setTo S ks K) (Nat.blt k S) : ℕ).testBit m = true := h
    cases hk : Nat.blt k S with
    | false =>
      rw [hk] at h'
      exact (setTo_bit S K m ks h').imp (fun g => ⟨List.mem_cons_of_mem _ g.1, g.2⟩) id
    | true =>
      rw [hk] at h'
      have h2 : (Nat.shiftLeft 1 k ||| setTo S ks K).testBit m = true := h'
      rw [Nat.testBit_or, Bool.or_eq_true, bit_iff] at h2
      rcases h2 with e | g
      · exact Or.inl ⟨e ▸ List.mem_cons_self, e ▸ Nat.le_of_ble_eq_true hk⟩
      · exact (setTo_bit S K m ks g).imp (fun g => ⟨List.mem_cons_of_mem _ g.1, g.2⟩) id

theorem srcsTo_sound {T : Tr} {S : ℕ} : ∀ {bs ks : List ℕ}, srcsTo T S bs ks = true → AllCov bs → ∀ k ∈ ks, k < S → CovW P (T.get k)
  | [], [], _, _, _, h, _ => absurd h List.not_mem_nil
  | [], _ :: _, h, _, _, _, _ => absurd (show false = true from h) Bool.false_ne_true
  | _ :: _, [], _, _, _, h, _ => absurd h List.not_mem_nil
  | b :: bs, k :: ks, h, hb, m, hm, hS => by
    have h' : an (Bool.rec true (src1 (T.get k) b) (Nat.blt k S)) (srcsTo T S bs ks) = true := h
    rw [an_iff] at h'
    rcases List.mem_cons.1 hm with rfl | g
    · have e := h'.1
      rw [show Nat.blt m S = true from Nat.ble_eq_true_of_le hS] at e
      have e' : an (Nat.beq (hL (T.get m) + hU b) (hL b)) (Nat.beq (hU (T.get m) + (hL b + hU b)) Gd) = true := e
      rw [an_iff] at e'
      exact src_sound (Nat.eq_of_beq_eq_true e'.1) (Nat.eq_of_beq_eq_true e'.2) (hb b List.mem_cons_self P)
    · exact srcsTo_sound h'.2 (fun c hc => hb c (List.mem_cons_of_mem _ hc)) m g hS

/-- **The certificates of one module.** -/
theorem Got.to {T : Tr} {K K' : ℕ} {bs : List ℕ} (h : Got P T K) (hb : AllCov bs) (S : ℕ) (ks : List ℕ) (h1 : srcsTo T S bs ks = true)
    (hK : Nat.beq (setTo S ks K) K' = true) : Got P T K' := by
  intro m hm
  rw [← Nat.eq_of_beq_eq_true hK] at hm
  exact (setTo_bit S K m ks hm).elim (fun g => srcsTo_sound h1 hb m g.1 g.2) (h m)

/-- the elements of `rs` are the elements of `a`, `b`, `c` -/
theorem parts {rs a b c : List ℕ} {Q : ℕ → Prop} (h : rs = a ++ (b ++ c)) (ha : ∀ r ∈ a, Q r) (hb : ∀ r ∈ b, Q r) (hc : ∀ r ∈ c, Q r) : ∀ r ∈ rs, Q r := by
  rw [h]
  intro r hr
  rcases List.mem_append.1 hr with g | g
  · exact ha r g
  · exact (List.mem_append.1 g).elim (hb r) (hc r)

end HE.N11.Dag

#print axioms HE.N11.Dag.Got.to
