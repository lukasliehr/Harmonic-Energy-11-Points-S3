import N11.RootKernel
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# The root boxes cover all minimizers: soundness of the enumeration of the graphs

`Gr A`: the graph `A` on 11 points has no triangle, no two points with three common neighbours, and all degrees are between 1 and 4.
`Lev T N n`: every induced subgraph of `A` on `n` points is one of the `N` graphs of the table `T`. `lev_succ`: one step. `lev_roots`: the last step.
-/

namespace HE.N11.Dag

open Finset

/-- The graphs that have to be enumerated. -/
structure Gr (A : Fin 11 → Fin 11 → Prop) : Prop where
  symm : ∀ a b, A a b → A b a
  irr : ∀ a, ¬ A a a
  tri : ∀ a b c, A a b → A b c → A a c → False
  cod : ∀ u w, u ≠ w → ∀ a b c, a ≠ b → a ≠ c → b ≠ c → A a u → A b u → A c u → A a w → A b w → A c w → False
  deg4 : ∀ u, ∀ s : Finset (Fin 11), (∀ w ∈ s, A u w) → s.card ≤ 4
  deg1 : ∀ u, ∃ w, A w u

/-! ## Binary digits -/

theorem an_iff {a b : Bool} : an a b = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide


theorem bt_iff (g k : ℕ) : bt g k = 1 ↔ g.testBit k = true := by
  show (g >>> k) % 2 = 1 ↔ _
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow, decide_eq_true_iff]
theorem bt_cases (g k : ℕ) : bt g k = 0 ∨ bt g k = 1 := Nat.mod_two_eq_zero_or_one _
theorem bt_eq (g k : ℕ) : bt g k = if g.testBit k = true then 1 else 0 := by
  split_ifs with h
  · exact (bt_iff g k).2 h
  · exact (bt_cases g k).resolve_right fun h' => h ((bt_iff g k).1 h')

/-- the edge `a b` of the graph `g` -/
def Ad (g a b : ℕ) : Prop := g.testBit (mk sd a + mk sd b) = true

theorem eg_iff (g a b : ℕ) : eg g a b = 1 ↔ Ad g a b := bt_iff _ _
theorem one_iff (x : ℕ) : one x = true ↔ x = 1 := ⟨Nat.eq_of_beq_eq_true, fun h => by rw [h]; rfl⟩
theorem one_bt (S u : ℕ) : one (bt S u) = true ↔ S.testBit u = true := (one_iff _).trans (bt_iff _ _)
theorem one_eg (g a b : ℕ) : one (eg g a b) = true ↔ Ad g a b := (one_iff _).trans (eg_iff _ _ _)

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem ruler' : ∀ a < 11, ∀ b < 11, ∀ c < 11, ∀ d < 11, a = b ∨ mk sd a + mk sd b ≠ mk sd c + mk sd d ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by decide +kernel
theorem ruler {a b c d : ℕ} (ha : a < 11) (hb : b < 11) (hab : a ≠ b) (hc : c < 11) (hd : d < 11) (h : mk sd a + mk sd b = mk sd c + mk sd d) :
    a = c ∧ b = d ∨ a = d ∧ b = c :=
  ((ruler' a ha b hb c hc d hd).resolve_left hab).resolve_left fun h' => h' h
theorem ruler1 : ∀ a < 11, ∀ b < 11, mk sd a = mk sd b → a = b := by decide +kernel
theorem ruler_lt : ∀ a < 11, ∀ b < 11, mk sd a + mk sd b < 160 := by decide +kernel

open Classical in
/-- the number of `a < n` with `s a` -/
noncomputable def cnt (s : ℕ → Prop) (n : ℕ) : ℕ := ((range n).filter s).card

open Classical in
theorem cnt_succ (s : ℕ → Prop) (n : ℕ) : cnt s (n + 1) = cnt s n + if s n then 1 else 0 := by
  unfold cnt
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

theorem cnt_mono (s : ℕ → Prop) {v n : ℕ} (h : v ≤ n) : cnt s v ≤ cnt s n := by
  classical
  exact card_le_card (filter_subset_filter _ (range_subset_range.2 h))

theorem dgr_eq (g u : ℕ) : ∀ n, dgr g n u = cnt (fun w => Ad g u w) n
  | 0 => by simp [cnt, dgr]
  | n + 1 => by
    have : dgr g (n + 1) u = dgr g n u + eg g u n := rfl
    rw [this, dgr_eq g u n, cnt_succ]
    congr 1
    by_cases h : Ad g u n
    · rw [if_pos h]; exact (eg_iff _ _ _).2 h
    · rw [if_neg h]; exact (bt_cases _ _).resolve_right fun h' => h ((eg_iff _ _ _).1 h')

theorem edgs_mem (g : ℕ) : ∀ n e, e ∈ edgs g n ↔ ∃ a b, a < b ∧ b < n ∧ Ad g a b ∧ e = a + 16 * b := by
  intro n
  induction n with
  | zero => exact fun e => ⟨fun h => absurd h List.not_mem_nil, fun ⟨a, b, _, h, _⟩ => absurd h (Nat.not_lt_zero b)⟩
  | succ n ih =>
    intro e
    have h : ∀ m, e ∈ (Nat.rec (edgs g n) (fun a l => Nat.rec l (fun _ _ => Nat.add a (Nat.mul 16 n) :: l) (eg g a n)) m : List ℕ) ↔
        e ∈ edgs g n ∨ ∃ a < m, Ad g a n ∧ e = a + 16 * n := by
      intro m
      induction m with
      | zero => exact ⟨Or.inl, fun h => h.resolve_right fun ⟨a, h, _⟩ => absurd h (Nat.not_lt_zero a)⟩
      | succ m im =>
        rcases bt_cases g (mk sd m + mk sd n) with h | h
        · have h' : eg g m n = 0 := h
          have hn : ¬ Ad g m n := fun h2 => by rw [← eg_iff, h'] at h2; exact absurd h2 (by norm_num)
          show e ∈ (Nat.rec _ (fun _ _ => _) (eg g m n) : List ℕ) ↔ _
          rw [h']
          refine im.trans (or_congr_right ⟨fun ⟨a, ha, h3⟩ => ⟨a, by omega, h3⟩, fun ⟨a, ha, h3, h4⟩ => ⟨a, ?_, h3, h4⟩⟩)
          rcases Nat.lt_succ_iff_lt_or_eq.1 ha with g1 | rfl
          · exact g1
          · exact absurd h3 hn
        · have h' : eg g m n = 1 := h
          have hn : Ad g m n := (eg_iff _ _ _).1 h'
          show e ∈ (Nat.rec _ (fun _ _ => _) (eg g m n) : List ℕ) ↔ _
          rw [h']
          show e ∈ (m + 16 * n) :: _ ↔ _
          rw [List.mem_cons, im]
          constructor
          · rintro (rfl | h1 | ⟨a, ha, h3⟩)
            · exact Or.inr ⟨m, by omega, hn, rfl⟩
            · exact Or.inl h1
            · exact Or.inr ⟨a, by omega, h3⟩
          · rintro (h1 | ⟨a, ha, h3, h4⟩)
            · exact Or.inr (Or.inl h1)
            · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with g1 | rfl
              · exact Or.inr (Or.inr ⟨a, g1, h3, h4⟩)
              · exact Or.inl h4
    have h0 := h n
    show e ∈ (Nat.rec (edgs g n) _ n : List ℕ) ↔ _
    rw [h0, ih]
    clear h0 h ih
    constructor
    · rintro (⟨a, b, h1, h2, h3⟩ | ⟨a, h1, h2, h3⟩)
      · exact ⟨a, b, h1, by omega, h3⟩
      · exact ⟨a, n, h1, by omega, h2, h3⟩
    · rintro ⟨a, b, h1, h2, h3, h4⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with g1 | rfl
      · exact Or.inl ⟨a, b, h1, g1, h3, h4⟩
      · exact Or.inr ⟨a, h1, h3, h4⟩

theorem bit_iff (s k : ℕ) : (Nat.shiftLeft 1 s).testBit k = true ↔ s = k := by
  show (1 <<< s).testBit k = true ↔ _
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_iff]

theorem marks_bit (q k : ℕ) : ∀ n, (marks q n).testBit k = true ↔ ∃ a < n, mk q a = k
  | 0 => by
    refine ⟨fun h => absurd h ?_, fun ⟨a, h, _⟩ => absurd h (Nat.not_lt_zero a)⟩
    show ¬ (0 : ℕ).testBit k = true
    simp
  | n + 1 => by
    show (marks q n ||| Nat.shiftLeft 1 (mk q n)).testBit k = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, marks_bit q k n, bit_iff]
    constructor
    · rintro (⟨a, h, e⟩ | h)
      · exact ⟨a, by omega, e⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨a, h, e⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with g | rfl
      · exact Or.inl ⟨a, g, e⟩
      · exact Or.inr e

theorem moved_bit (es : List ℕ) (n S q k : ℕ) : (moved es n S q).testBit k = true ↔
    (∃ e ∈ es, mk q (e % 16) + mk q (e / 16) = k) ∨ ∃ a < n, S.testBit a = true ∧ mk q a + mk q n = k := by
  induction es with
  | nil =>
    have h : ∀ m, (Nat.rec 0 (fun a r => Nat.lor r (Nat.shiftLeft (bt S a) (Nat.add (mk q a) (mk q n)))) m : ℕ).testBit k = true ↔
        ∃ a < m, S.testBit a = true ∧ mk q a + mk q n = k := by
      intro m
      induction m with
      | zero =>
        refine ⟨fun h => absurd h ?_, fun ⟨a, h, _⟩ => absurd h (Nat.not_lt_zero a)⟩
        show ¬ (0 : ℕ).testBit k = true
        simp
      | succ m im =>
        show ((Nat.rec 0 _ m : ℕ) ||| Nat.shiftLeft (bt S m) (mk q m + mk q n)).testBit k = true ↔ _
        rw [Nat.testBit_or, Bool.or_eq_true, im]
        have h1 : (Nat.shiftLeft (bt S m) (mk q m + mk q n)).testBit k = true ↔ S.testBit m = true ∧ mk q m + mk q n = k := by
          rcases bt_cases S m with h | h
          · rw [h]
            have h2 : ¬ S.testBit m = true := fun h2 => by rw [← bt_iff, h] at h2; exact absurd h2 (by norm_num)
            refine ⟨fun h3 => absurd h3 ?_, fun h3 => absurd h3.1 h2⟩
            show ¬ (0 <<< _ : ℕ).testBit k = true
            simp
          · rw [h, bit_iff, ← bt_iff, h]; simp
        rw [h1]
        constructor
        · rintro (⟨a, h, e⟩ | h)
          · exact ⟨a, by omega, e⟩
          · exact ⟨m, by omega, h⟩
        · rintro ⟨a, h, e⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 h with g | rfl
          · exact Or.inl ⟨a, g, e⟩
          · exact Or.inr e
    refine (h n).trans ⟨Or.inr, fun h => h.resolve_left fun ⟨e, he, _⟩ => absurd he List.not_mem_nil⟩
  | cons e es ih =>
    show (moved es n S q ||| Nat.shiftLeft 1 (mk q (e % 16) + mk q (e / 16))).testBit k = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, bit_iff]
    constructor
    · rintro ((⟨e', h, h2⟩ | h) | h)
      · exact Or.inl ⟨e', List.mem_cons_of_mem _ h, h2⟩
      · exact Or.inr h
      · exact Or.inl ⟨e, List.mem_cons_self, h⟩
    · rintro (⟨e', h, h2⟩ | h)
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inr h2
        · exact Or.inl (Or.inl ⟨e', h, h2⟩)
      · exact Or.inl (Or.inr h)

/-! ## The tree of the sets of neighbours -/

open Classical in
/-- The set `s` of neighbours of a new point, for the graph `g` on `n` points. -/
structure Nb (g n : ℕ) (fin : Bool) (s : ℕ → Prop) : Prop where
  c1 : ∀ u < n, ∀ w < n, s u → s w → ¬ Ad g u w
  c2 : ∀ u < n, ∀ w < n, u ≠ w → s u → s w → ∀ a < n, ∀ b < n, a ≠ b → Ad g u a → Ad g u b → Ad g w a → Ad g w b → False
  c3 : ∀ u < n, ∀ a < n, ∀ b < n, ∀ c < n, a ≠ b → a ≠ c → b ≠ c → s a → s b → s c → Ad g a u → Ad g b u → Ad g c u → False
  c4 : ∀ u < n, s u → dgr g n u ≤ 3
  c5 : ∀ u < n, cnt s n ≤ dgr g n u + if s u then 1 else 0
  c6 : fin = true → 1 ≤ cnt s n

open Classical in
theorem go_sound {tg : ℕ → ℕ → Bool} {fin : Bool} {g n : ℕ} {s : ℕ → Prop} (H : Nb g n fin s) : ∀ (P : Pt) {v S d m : ℕ}, go tg fin g n P v S d m = true → v ≤ n →
    (∀ a, S.testBit a = true ↔ a < v ∧ s a) → d = cnt s v → cnt s n ≤ m →
    ∃ S' q t, (∀ a, S'.testBit a = true ↔ a < n ∧ s a) ∧ marks q (n + 1) = marks sd (n + 1) ∧ tg t (moved (edgs g n) n S' q) = true := by
  intro P
  induction P with
  | adj u w =>
    intro v S d m h hv hS _ _
    have h' : an (one (bt S u)) (an (one (bt S w)) (one (eg g u w))) = true := h
    simp only [an_iff, one_bt, one_eg] at h'
    obtain ⟨a1, a2⟩ := (hS u).1 h'.1
    obtain ⟨b1, b2⟩ := (hS w).1 h'.2.1
    exact absurd h'.2.2 (H.c1 u (by omega) w (by omega) a2 b2)
  | cod u w a b =>
    intro v S d m h hv hS _ _
    have h' : an (one (bt S u)) (an (one (bt S w)) (an (Nat.blt u w) (an (Nat.blt a b) (an (Nat.blt b n)
      (an (one (eg g u a)) (an (one (eg g u b)) (an (one (eg g w a)) (one (eg g w b))))))))) = true := h
    simp only [an_iff, one_bt, one_eg, Nat.blt_eq] at h'
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h'
    obtain ⟨a1, a2⟩ := (hS u).1 h1
    obtain ⟨b1, b2⟩ := (hS w).1 h2
    exact (H.c2 u (by omega) w (by omega) h3.ne a2 b2 a (by omega) b h5 h4.ne h6 h7 h8 h9).elim
  | deg u =>
    intro v S d m h hv hS _ _
    have h' : an (one (bt S u)) (Nat.ble 4 (dgr g n u)) = true := h
    rw [an_iff, one_bt] at h'
    obtain ⟨a1, a2⟩ := (hS u).1 h'.1
    have := Nat.le_of_ble_eq_true h'.2
    have := H.c4 u (by omega) a2
    omega
  | tri u a b c =>
    intro v S d m h hv hS _ _
    have h' : an (Nat.blt u n) (an (Nat.blt a b) (an (Nat.blt b c) (an (one (bt S a)) (an (one (bt S b)) (an (one (bt S c))
      (an (one (eg g a u)) (an (one (eg g b u)) (one (eg g c u))))))))) = true := h
    simp only [an_iff, one_bt, one_eg, Nat.blt_eq] at h'
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h'
    obtain ⟨a1, a2⟩ := (hS a).1 h4
    obtain ⟨b1, b2⟩ := (hS b).1 h5
    obtain ⟨c1, c2⟩ := (hS c).1 h6
    exact (H.c3 u h1 a (by omega) b (by omega) c (by omega) h2.ne (h2.trans h3).ne h3.ne a2 b2 c2 h7 h8 h9).elim
  | cnt =>
    intro v S d m h hv _ hd hm
    have h' : m < d := by rw [← Nat.blt_eq]; exact h
    have := cnt_mono s hv
    omega
  | emp =>
    intro v S d m h hv _ hd hm
    have h' : an fin (an (Nat.beq d 0) (Bool.rec (Nat.ble n v) true (Nat.beq m 0))) = true := h
    rw [an_iff, an_iff] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    have h2 := Nat.eq_of_beq_eq_true h2
    have h4 := H.c6 h1
    cases e : Nat.beq m 0
    · rw [e] at h3
      have : n ≤ v := Nat.le_of_ble_eq_true h3
      have : v = n := by omega
      subst this; omega
    · have := Nat.eq_of_beq_eq_true e; omega
  | leaf t q =>
    intro v S d m h hv hS hd hm
    have h' : an (Bool.rec (Nat.ble n v) true (Nat.ble m d)) (an (Nat.beq (marks q (n + 1)) (marks sd (n + 1))) (tg t (moved (edgs g n) n S q))) = true := h
    rw [an_iff, an_iff] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    refine ⟨S, q, t, fun a => ?_, Nat.eq_of_beq_eq_true h2, h3⟩
    rw [hS a]
    refine ⟨fun ⟨a1, a2⟩ => ⟨by omega, a2⟩, fun ⟨a1, a2⟩ => ⟨?_, a2⟩⟩
    by_contra hc
    cases e : Nat.ble m d
    · rw [e] at h1
      have : n ≤ v := Nat.le_of_ble_eq_true h1
      omega
    · have e' := Nat.le_of_ble_eq_true e
      have e1 := cnt_mono s (show v ≤ a by omega)
      have e2 := cnt_mono s (show a + 1 ≤ n by omega)
      rw [cnt_succ, if_pos a2] at e2
      omega
  | node a b iha ihb =>
    intro v S d m h hv hS hd hm
    have h' : an (Nat.blt v n) (an
      (go tg fin g n a (v + 1) (S ||| (Nat.shiftLeft 1 v)) (d + 1) (Bool.rec (dgr g n v + 1) m (Nat.ble m (dgr g n v + 1))))
      (go tg fin g n b (v + 1) S d (Bool.rec (dgr g n v) m (Nat.ble m (dgr g n v))))) = true := h
    rw [an_iff, an_iff, Nat.blt_eq] at h'
    obtain ⟨h1, h2, h3⟩ := h'
    have c := H.c5 v h1
    have mn : ∀ k, cnt s n ≤ k → cnt s n ≤ (Bool.rec k m (Nat.ble m k) : ℕ) := fun k hk => by
      cases Nat.ble m k
      · exact hk
      · exact hm
    by_cases hs : s v
    · rw [if_pos hs] at c
      refine iha h2 h1 (fun a => ?_) (by rw [cnt_succ, if_pos hs, hd]) (mn _ c)
      rw [Nat.testBit_or, Bool.or_eq_true, hS, bit_iff]
      constructor
      · rintro (⟨a1, a2⟩ | rfl)
        · exact ⟨by omega, a2⟩
        · exact ⟨by omega, hs⟩
      · rintro ⟨a1, a2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 a1 with g1 | g1
        · exact Or.inl ⟨g1, a2⟩
        · exact Or.inr g1.symm
    · rw [if_neg hs] at c
      refine ihb h3 h1 (fun a => ?_) (by rw [cnt_succ, if_neg hs, hd]; rfl) (mn _ c)
      rw [hS]
      refine ⟨fun ⟨a1, a2⟩ => ⟨by omega, a2⟩, fun ⟨a1, a2⟩ => ⟨?_, a2⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 a1 with g1 | rfl
      · exact g1
      · exact absurd a2 hs

/-! ## One step of the enumeration -/

section step

variable {A : Fin 11 → Fin 11 → Prop}

/-- The graph `g` is the graph induced on the points `f 0, …, f (n - 1)`. -/
def Rep (A : Fin 11 → Fin 11 → Prop) (g n : ℕ) (f : ℕ → Fin 11) : Prop := ∀ a < n, ∀ b < n, (Ad g a b ↔ A (f a) (f b))

/-- Every induced subgraph on `n` points is one of the `N` graphs of the table `T`. -/
def Lev (A : Fin 11 → Fin 11 → Prop) (T : Tr) (N n : ℕ) : Prop :=
  ∀ V : Finset (Fin 11), V.card = n → ∃ f : ℕ → Fin 11, (∀ a < n, f a ∈ V) ∧ (∀ a < n, ∀ b < n, f a = f b → a = b) ∧ ∃ t < N, Rep A (T.get t) n f

open Classical in
/-- The new point, and the graph on `n + 1` points in its new order. -/
theorem new_sound (G : Gr A) {tg : ℕ → ℕ → Bool} {fin : Bool} {T : Tr} {N n : ℕ} (hn : n < 11) (hf : fin = true → n = 10) (hL : Lev A T N n)
    (ht : ∀ k < N, ∃ P, go tg fin (T.get k) n P 0 0 0 4 = true) (V : Finset (Fin 11)) (hV : V.card = n + 1) :
    ∃ f : ℕ → Fin 11, (∀ a < n + 1, f a ∈ V) ∧ (∀ a < n + 1, ∀ b < n + 1, f a = f b → a = b) ∧ ∃ t g, tg t g = true ∧ Rep A g (n + 1) f := by
  have hne : V.Nonempty := card_pos.1 (by omega)
  obtain ⟨v, hv, hmin⟩ := exists_min_image V (fun u => (V.filter fun w => A u w).card) hne
  obtain ⟨f, f1, f2, k, hk, hR⟩ := hL (V.erase v) (by rw [card_erase_of_mem hv, hV]; rfl)
  obtain ⟨P, hP⟩ := ht k hk
  have fv : ∀ a < n, f a ≠ v := fun a ha => (mem_erase.1 (f1 a ha)).1
  have fV : ∀ a < n, f a ∈ V := fun a ha => (mem_erase.1 (f1 a ha)).2
  -- the points of `V` without `v` are the values of `f`
  have im : V.erase v = (range n).image f := by
    symm
    refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hw; exact f1 a (mem_range.1 ha)
    · rw [card_image_of_injOn fun a ha b hb => f2 a (by simpa using ha) b (by simpa using hb), card_range, card_erase_of_mem hv, hV]; rfl
  have cnt_im : ∀ s : Fin 11 → Prop, cnt (fun a => s (f a)) n = ((V.erase v).filter s).card := fun s => by
    rw [im, filter_image, card_image_of_injOn fun a ha b hb => f2 a (by simp at ha; exact ha.1) b (by simp at hb; exact hb.1)]
    rfl
  have cnt_V : ∀ s : Fin 11 → Prop, (V.filter s).card = cnt (fun a => s (f a)) n + if s v then 1 else 0 := fun s => by
    rw [cnt_im]
    conv_lhs => rw [← insert_erase hv, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
    · rfl
  have dg : ∀ u < n, dgr (T.get k) n u = cnt (fun a => A (f u) (f a)) n := fun u hu => by
    rw [dgr_eq]; unfold cnt; congr 1
    exact filter_congr fun w hw => hR u hu w (mem_range.1 hw)
  obtain ⟨s, hs⟩ : ∃ s : ℕ → Prop, s = fun a => A (f a) v := ⟨_, rfl⟩
  have dv : (V.filter fun w => A v w).card = cnt s n := by
    rw [cnt_V, if_neg (G.irr v), Nat.add_zero, hs]; unfold cnt; congr 1
    exact filter_congr fun a _ => ⟨G.symm _ _, G.symm _ _⟩
  have H : Nb (T.get k) n fin s := by
    rw [hs]
    refine ⟨fun u hu w hw a b c => ?_, fun u hu w hw huw a b c hc d hd hcd e1 e2 e3 e4 => ?_, fun u hu a ha b hb c hc hab hac hbc h1 h2 h3 e1 e2 e3 => ?_, fun u hu h => ?_,
      fun u hu => ?_, fun h => ?_⟩
    · exact G.tri _ _ _ ((hR u hu w hw).1 c) b a
    · refine G.cod (f u) (f w) (fun h => huw (f2 u hu w hw h)) v (f c) (f d) (fv c hc).symm (fv d hd).symm (fun h => hcd (f2 c hc d hd h)) (G.symm _ _ a) ?_ ?_ (G.symm _ _ b) ?_ ?_
      · exact G.symm _ _ ((hR u hu c hc).1 e1)
      · exact G.symm _ _ ((hR u hu d hd).1 e2)
      · exact G.symm _ _ ((hR w hw c hc).1 e3)
      · exact G.symm _ _ ((hR w hw d hd).1 e4)
    · exact G.cod (f u) v (fv u hu) (f a) (f b) (f c) (fun h => hab (f2 a ha b hb h)) (fun h => hac (f2 a ha c hc h)) (fun h => hbc (f2 b hb c hc h))
        ((hR a ha u hu).1 e1) ((hR b hb u hu).1 e2) ((hR c hc u hu).1 e3) h1 h2 h3
    · have h1 := G.deg4 (f u) (V.filter fun w => A (f u) w) fun w hw => (mem_filter.1 hw).2
      rw [cnt_V, if_pos h] at h1
      rw [dg u hu]; omega
    · have h1 := hmin (f u) (fV u hu)
      rw [dv, hs, cnt_V, ← dg u hu] at h1
      exact h1.trans (le_of_eq (by congr))
    · obtain ⟨w, hw⟩ := G.deg1 v
      have hn10 := hf h
      have hall : V = univ := eq_univ_of_card _ (by rw [hV, hn10]; rfl)
      have : 0 < (V.filter fun w => A v w).card := card_pos.2 ⟨w, mem_filter.2 ⟨by rw [hall]; exact mem_univ w, G.symm _ _ hw⟩⟩
      rw [dv, hs] at this; exact this
  have c4 : cnt s n ≤ 4 := by
    rw [← dv]; exact G.deg4 v _ fun w hw => (mem_filter.1 hw).2
  obtain ⟨S, q, t, hS, hq, hg⟩ := go_sound H P hP (Nat.zero_le n) (fun a => ⟨fun h => absurd h (by simp), fun h => absurd h.1 (Nat.not_lt_zero a)⟩) (by simp [cnt]) c4
  -- the relabelling
  have r1 : ∀ j, ∃ a, j < n + 1 → a < n + 1 ∧ mk q a = mk sd j := fun j => by
    by_cases hj : j < n + 1
    · have : (marks sd (n + 1)).testBit (mk sd j) = true := (marks_bit _ _ _).2 ⟨j, hj, rfl⟩
      rw [← hq] at this
      obtain ⟨a, h1, h2⟩ := (marks_bit _ _ _).1 this
      exact ⟨a, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose ρ hρ using r1
  have ρi : ∀ i < n + 1, ∀ j < n + 1, ρ i = ρ j → i = j := fun i hi j hj h => by
    have := (hρ i hi).2; rw [h, (hρ j hj).2] at this
    exact (ruler1 j (by omega) i (by omega) this).symm
  have ρs : ∀ a < n + 1, ∃ j < n + 1, ρ j = a := by
    have : (range (n + 1)).image ρ = range (n + 1) := by
      refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · obtain ⟨a, ha, rfl⟩ := mem_image.1 hw; exact mem_range.2 (hρ a (mem_range.1 ha)).1
      · rw [card_image_of_injOn fun a ha b hb => ρi a (by simpa using ha) b (by simpa using hb)]
    intro a ha
    have := mem_range.2 ha
    rw [← ‹(range (n + 1)).image ρ = range (n + 1)›] at this
    obtain ⟨j, hj, e⟩ := mem_image.1 this
    exact ⟨j, mem_range.1 hj, e⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → Fin 11, F = fun a => if a < n then f a else v := ⟨_, rfl⟩
  have F1 : ∀ a < n, F a = f a := fun a ha => by rw [hF]; exact if_pos ha
  have F2 : F n = v := by rw [hF]; exact if_neg (lt_irrefl n)
  have FV : ∀ a < n + 1, F a ∈ V := fun a ha => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h | rfl
    · rw [F1 a h]; exact fV a h
    · rw [F2]; exact hv
  have Fi : ∀ a < n + 1, ∀ b < n + 1, F a = F b → a = b := fun a ha b hb h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with h1 | h1 <;> rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h2 | h2
    · rw [F1 a h1, F1 b h2] at h; exact f2 a h1 b h2 h
    · rw [F1 a h1, h2, F2] at h; exact absurd h (fv a h1)
    · rw [F1 b h2, h1, F2] at h; exact absurd h.symm (fv b h2)
    · omega
  -- the edges of the graph in the order of `F`
  have E1 : ∀ a b, a < b → b < n + 1 → (A (F a) (F b) ↔ (b < n ∧ Ad (T.get k) a b) ∨ (b = n ∧ s a)) := fun a b hab hb => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hb with h | rfl
    · rw [F1 a (by omega), F1 b h, ← hR a (by omega) b h]
      exact ⟨fun g => Or.inl ⟨h, g⟩, fun g => g.elim (fun g => g.2) fun g => absurd g.1 h.ne⟩
    · rw [F1 a hab, F2, hs]
      exact ⟨fun g => Or.inr ⟨rfl, g⟩, fun g => g.elim (fun g => absurd g.1 (lt_irrefl _)) fun g => g.2⟩
  have M1 : ∀ K, (moved (edgs (T.get k) n) n S q).testBit K = true ↔ ∃ a b, a < b ∧ b < n + 1 ∧ A (F a) (F b) ∧ mk q a + mk q b = K := fun K => by
    rw [moved_bit]
    constructor
    · rintro (⟨e, he, h⟩ | ⟨a, ha, h1, h2⟩)
      · obtain ⟨a, b, hab, hb, hA, rfl⟩ := (edgs_mem _ _ _).1 he
        have e1 : (a + 16 * b) % 16 = a := by omega
        have e2 : (a + 16 * b) / 16 = b := by omega
        rw [e1, e2] at h
        exact ⟨a, b, hab, by omega, (E1 a b hab (by omega)).2 (Or.inl ⟨hb, hA⟩), h⟩
      · exact ⟨a, n, ha, by omega, (E1 a n ha (by omega)).2 (Or.inr ⟨rfl, ((hS a).1 h1).2⟩), h2⟩
    · rintro ⟨a, b, hab, hb, hA, h⟩
      rcases (E1 a b hab hb).1 hA with ⟨h1, h2⟩ | ⟨rfl, h2⟩
      · refine Or.inl ⟨a + 16 * b, (edgs_mem _ _ _).2 ⟨a, b, hab, h1, h2, rfl⟩, ?_⟩
        have e1 : (a + 16 * b) % 16 = a := by omega
        have e2 : (a + 16 * b) / 16 = b := by omega
        rw [e1, e2]; exact h
      · exact Or.inr ⟨a, hab, (hS a).2 ⟨hab, h2⟩, h⟩
  refine ⟨fun j => F (ρ j), fun a ha => FV _ (hρ a ha).1, fun a ha b hb h => ρi a ha b hb (Fi _ (hρ a ha).1 _ (hρ b hb).1 h), t, _, hg, fun i hi j hj => ?_⟩
  show (moved _ _ _ _).testBit _ = true ↔ _
  rw [M1]
  constructor
  · rintro ⟨a, b, hab, hb, hA, h⟩
    obtain ⟨i', hi', rfl⟩ := ρs a (by omega)
    obtain ⟨j', hj', rfl⟩ := ρs b hb
    rw [(hρ i' hi').2, (hρ j' hj').2] at h
    rcases ruler (by omega) (by omega) (fun e => by rw [e] at hab; exact lt_irrefl _ hab) (by omega) (by omega) h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hA
    · exact G.symm _ _ hA
  · intro hA
    change A (F (ρ i)) (F (ρ j)) at hA
    rcases lt_trichotomy (ρ i) (ρ j) with h | h | h
    · exact ⟨ρ i, ρ j, h, (hρ j hj).1, hA, by rw [(hρ i hi).2, (hρ j hj).2]⟩
    · rw [h] at hA; exact absurd hA (G.irr _)
    · exact ⟨ρ j, ρ i, h, (hρ i hi).1, G.symm _ _ hA, by rw [(hρ i hi).2, (hρ j hj).2, Nat.add_comm]⟩

theorem lvl_sound {tg : ℕ → ℕ → Bool} {fin : Bool} {T : Tr} {n : ℕ} : ∀ {Ps : List Pt} {k : ℕ}, lvl tg fin T n Ps k = true → ∀ m, k ≤ m → m < k + Ps.length →
    ∃ P, go tg fin (T.get m) n P 0 0 0 4 = true
  | [], _, _, m, h1, h2 => absurd h2 (by simpa using h1)
  | P :: Ps, k, h, m, h1, h2 => by
    have h' : an (go tg fin (T.get k) n P 0 0 0 4) (lvl tg fin T n Ps (k + 1)) = true := h
    rw [an_iff] at h'
    rcases Nat.eq_or_lt_of_le h1 with rfl | g
    · exact ⟨P, h'.1⟩
    · exact lvl_sound h'.2 m g (by rw [List.length_cons] at h2; omega)

theorem lvl_add {tg : ℕ → ℕ → Bool} {fin : Bool} {T : Tr} {n a l : ℕ} {Ps : List Pt} (h0 : ∀ m < a, ∃ P, go tg fin (T.get m) n P 0 0 0 4 = true)
    (hl : Ps.length = l) (h : lvl tg fin T n Ps a = true) : ∀ m < a + l, ∃ P, go tg fin (T.get m) n P 0 0 0 4 = true := fun m hm => by
  by_cases g : m < a
  · exact h0 m g
  · exact lvl_sound h m (not_lt.1 g) (by rw [hl]; exact hm)

theorem lev_one (G : Gr A) {T : Tr} (hT : T.get 0 = 0) : Lev A T 1 1 := by
  intro V hV
  obtain ⟨v, rfl⟩ := card_eq_one.1 hV
  refine ⟨fun _ => v, fun _ _ => mem_singleton_self v, fun a ha b hb _ => by omega, 0, by norm_num, fun a _ b _ => ?_⟩
  rw [hT]
  exact ⟨fun h => absurd h (by unfold Ad; simp), fun h => absurd h (G.irr v)⟩

theorem lev_succ (G : Gr A) {T T' : Tr} {N N' n : ℕ} (hn : n < 11) (hL : Lev A T N n)
    (ht : ∀ k < N, ∃ P, go (tgT T' N') false (T.get k) n P 0 0 0 4 = true) : Lev A T' N' (n + 1) := by
  intro V hV
  obtain ⟨f, h1, h2, t, g, h3, h4⟩ := new_sound G hn (fun h => absurd h Bool.false_ne_true) hL ht V hV
  have h3' : an (Nat.blt t N') (Nat.beq (T'.get t) g) = true := h3
  rw [an_iff, Nat.blt_eq] at h3'
  exact ⟨f, h1, h2, t, h3'.1, by rw [Nat.eq_of_beq_eq_true h3'.2]; exact h4⟩

/-! ## The roots -/

theorem shift_bt (x s k : ℕ) (hx : x = 0 ∨ x = 1) : (Nat.shiftLeft x s).testBit k = true ↔ x = 1 ∧ s = k := by
  rcases hx with rfl | rfl
  · refine ⟨fun h => absurd h ?_, fun h => absurd h.1 (by norm_num)⟩
    show ¬ (0 <<< _ : ℕ).testBit k = true
    simp
  · rw [bit_iff]; simp

theorem lor_cases {x y : ℕ} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) : (Nat.lor x y = 0 ∨ Nat.lor x y = 1) ∧ (Nat.lor x y = 1 ↔ x = 1 ∨ y = 1) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> decide

/-- the number of the pair `a < b` -/
def pn (a b : ℕ) : ℕ := a + b * Nat.pred b / 2

/-- `rootS`, only the points below `m` -/
noncomputable def rootS' (r m : ℕ) : ℕ := Nat.rec 0 (fun b s => Nat.rec s (fun a s =>
    Nat.lor s (Nat.lor (Nat.shiftLeft (bt r (pn a b)) (mk sd a + mk sd b))
      (Nat.shiftLeft (Nat.lor (bt r (pn a b)) (bt r (55 + pn a b))) (160 + (mk sd a + mk sd b))))) b) m

theorem rootS_bit (r K : ℕ) : (rootS r).testBit K = true ↔ ∃ b < 11, ∃ a < b, (r.testBit (pn a b) = true ∧ mk sd a + mk sd b = K) ∨
    ((r.testBit (pn a b) = true ∨ r.testBit (55 + pn a b) = true) ∧ 160 + (mk sd a + mk sd b) = K) := by
  have key : ∀ m, (rootS' r m).testBit K = true ↔ ∃ b < m, ∃ a < b, (r.testBit (pn a b) = true ∧ mk sd a + mk sd b = K) ∨
    ((r.testBit (pn a b) = true ∨ r.testBit (55 + pn a b) = true) ∧ 160 + (mk sd a + mk sd b) = K) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun h => absurd h ?_, fun ⟨a, h, _⟩ => absurd h (Nat.not_lt_zero a)⟩
      show ¬ (0 : ℕ).testBit K = true
      simp
    | succ b ih =>
      have h : ∀ m, (Nat.rec (rootS' r b) (fun a s =>
          Nat.lor s (Nat.lor (Nat.shiftLeft (bt r (pn a b)) (mk sd a + mk sd b))
            (Nat.shiftLeft (Nat.lor (bt r (pn a b)) (bt r (55 + pn a b))) (160 + (mk sd a + mk sd b))))) m : ℕ).testBit K = true ↔
          (rootS' r b).testBit K = true ∨ ∃ a < m, (r.testBit (pn a b) = true ∧ mk sd a + mk sd b = K) ∨
            ((r.testBit (pn a b) = true ∨ r.testBit (55 + pn a b) = true) ∧ 160 + (mk sd a + mk sd b) = K) := by
        intro m
        induction m with
        | zero => exact ⟨Or.inl, fun h => h.resolve_right fun ⟨a, h, _⟩ => absurd h (Nat.not_lt_zero a)⟩
        | succ m im =>
          show ((Nat.rec (rootS' r b) _ m : ℕ) ||| (Nat.shiftLeft (bt r (pn m b)) (mk sd m + mk sd b) |||
            Nat.shiftLeft (Nat.lor (bt r (pn m b)) (bt r (55 + pn m b))) (160 + (mk sd m + mk sd b)))).testBit K = true ↔ _
          have l := lor_cases (bt_cases r (pn m b)) (bt_cases r (55 + pn m b))
          rw [Nat.testBit_or, Bool.or_eq_true, im, Nat.testBit_or, Bool.or_eq_true, shift_bt _ _ _ (bt_cases _ _), shift_bt _ _ _ l.1, l.2, bt_iff, bt_iff]
          constructor
          · rintro ((h | ⟨a, h, e⟩) | h)
            · exact Or.inl h
            · exact Or.inr ⟨a, by omega, e⟩
            · exact Or.inr ⟨m, by omega, h⟩
          · rintro (h | ⟨a, h, e⟩)
            · exact Or.inl (Or.inl h)
            · rcases Nat.lt_succ_iff_lt_or_eq.1 h with g | rfl
              · exact Or.inl (Or.inr ⟨a, g, e⟩)
              · exact Or.inr e
      refine (h b).trans ?_
      rw [ih]
      constructor
      · rintro (⟨c, h, e⟩ | e)
        · exact ⟨c, by omega, e⟩
        · exact ⟨b, by omega, e⟩
      · rintro ⟨c, h, e⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h with g | rfl
        · exact Or.inl ⟨c, g, e⟩
        · exact Or.inr e
  exact key 11

theorem land_bit {x y k : ℕ} (h : Nat.beq (Nat.land x y) x = true) (hk : x.testBit k = true) : y.testBit k = true := by
  have e : x &&& y = x := Nat.eq_of_beq_eq_true h
  rw [← e, Nat.testBit_and, Bool.and_eq_true] at hk
  exact hk.2

theorem rootsOk_sound {T : Tr} : ∀ {rs : List ℕ} {k : ℕ}, rootsOk T rs k = true → ∀ m, m < rs.length → ∃ r ∈ rs, T.get (k + m) = rootS r
  | [], _, _, m, h => absurd h (by simp)
  | r :: rs, k, h, m, hm => by
    have h' : an (Nat.beq (T.get k) (rootS r)) (rootsOk T rs (k + 1)) = true := h
    rw [an_iff] at h'
    rcases m with _ | m
    · exact ⟨r, List.mem_cons_self, Nat.eq_of_beq_eq_true h'.1⟩
    · obtain ⟨r', h1, h2⟩ := rootsOk_sound h'.2 m (by rw [List.length_cons] at hm; omega)
      exact ⟨r', List.mem_cons_of_mem _ h1, by rw [← h2]; congr 1; omega⟩

/-- Every graph fits to a root in some order of the points. -/
theorem lev_roots (G : Gr A) {T R : Tr} {N L : ℕ} {rs : List ℕ} (hN : rs.length = L) (hL : Lev A T N 10) (hR : rootsOk R rs 0 = true)
    (ht : ∀ k < N, ∃ P, go (tgR R L) true (T.get k) 10 P 0 0 0 4 = true) :
    ∃ r ∈ rs, ∃ σ : Equiv.Perm (Fin 11), ∀ i j : Fin 11, i < j →
      (r.testBit (pn i j) = true → A (σ i) (σ j)) ∧ (A (σ i) (σ j) → r.testBit (pn i j) = true ∨ r.testBit (55 + pn i j) = true) := by
  subst hN
  obtain ⟨f, -, h2, t, g, h3, h4⟩ := new_sound G (by norm_num) (fun _ => rfl) hL ht univ (by rw [card_univ]; rfl)
  have h3' : an (Nat.blt t rs.length) (an (Nat.beq (Nat.land (R.get t % 0x10000000000000000000000000000000000000000) g) (R.get t % 0x10000000000000000000000000000000000000000))
    (Nat.beq (Nat.land (Nat.shiftRight (R.get t) 160) g) g)) = true := h3
  rw [an_iff, an_iff, Nat.blt_eq] at h3'
  obtain ⟨h5, h6, h7⟩ := h3'
  obtain ⟨r, hr, e⟩ := rootsOk_sound hR t h5
  rw [Nat.zero_add] at e
  have inj : Function.Injective fun i : Fin 11 => f i := fun i j h => Fin.ext (h2 i i.2 j j.2 h)
  refine ⟨r, hr, Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj), fun i j hij => ?_⟩
  have hj := j.2
  have hij' : (i : ℕ) < j := hij
  rw [Equiv.ofBijective_apply, Equiv.ofBijective_apply, ← h4 i i.2 j j.2]
  constructor
  · intro h
    have b1 : (rootS r).testBit (mk sd i + mk sd j) = true := (rootS_bit _ _).2 ⟨j, hj, i, hij', Or.inl ⟨h, rfl⟩⟩
    refine land_bit h6 ?_
    rw [e, show (0x10000000000000000000000000000000000000000 : ℕ) = 2 ^ 160 by norm_num, Nat.testBit_mod_two_pow, b1, Bool.and_true, decide_eq_true_iff]
    exact ruler_lt i i.2 j j.2
  · intro h
    have e7 : g &&& (R.get t >>> 160) = g := by rw [Nat.and_comm]; exact Nat.eq_of_beq_eq_true h7
    have b1 : (R.get t >>> 160).testBit (mk sd i + mk sd j) = true := land_bit (by rw [Nat.beq_eq]; exact e7) h
    rw [Nat.testBit_shiftRight, e, rootS_bit] at b1
    obtain ⟨b, hb, a, hab, ⟨-, h8⟩ | ⟨h8, h9⟩⟩ := b1
    · have := ruler_lt a (by omega) b hb; omega
    · rcases ruler (by omega) hb hab.ne i.2 j.2 (by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h8
      · omega

end step

end HE.N11.Dag
