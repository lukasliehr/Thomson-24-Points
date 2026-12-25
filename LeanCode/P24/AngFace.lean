import P24.AngDig
import P24.AngOut

/-! # The face check: one inequality at every node of the range -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Ang
open P24.Walk (pl)
open T24.Ang (Slab slabs)
open Finset

theorem R324_eq : T24.Ang.R324 = pn 324 fun _ => 1 := by unfold T24.Ang.R324 pn; exact rep_pl 64 324 (by decide)
theorem R18_eq : T24.Ang.R18 = pn 18 fun _ => 1 := by unfold T24.Ang.R18 pn; exact rep_pl 64 18 (by decide)
theorem Q18_eq : T24.Ang.Q18 = pl 1152 (Fin.val : Fin 18 → ℕ) fun _ => 1 := by unfold T24.Ang.Q18; exact rep_pl 1152 18 (by decide)
theorem S18_eq : T24.Ang.S18 = pl 1088 (Fin.val : Fin 18 → ℕ) fun _ => 1 := by unfold T24.Ang.S18; exact rep_pl 1088 18 (by decide)
theorem W18_eq : T24.Ang.W18 = pl 1152 (Fin.val : Fin 18 → ℕ) fun _ => 2^64 - 1 := by
  unfold T24.Ang.W18; rw [om, Q18_eq, P24.Walk.pl_mul]; exact congrArg _ (funext fun _ => one_mul _)
theorem T324_eq : T24.Ang.T324 = pn 324 fun _ => 2^63 := by
  unfold T24.Ang.T324; rw [ol, R324_eq, Nat.shiftLeft_eq, pn_mul]; exact pn_congr _ fun _ => one_mul _

/-- node `8 + i` -/
def st' (i : Fin 18) : Fin 26 := Fin.natAdd 8 i
theorem comb_eq {Y1 Y2 : Fin 26 → ℕ} (h1 : ∀ i, Y1 i < 2^62) (h2 : ∀ i, Y2 i < 2^62) :
    T24.Ang.comb (pn 26 Y1) (pn 26 Y2) = pn 324 fun k => Y1 (st' (rw' k)) + Y2 (st' (cl' k)) := by
  have d1 : pn 26 Y1 >>> 512 = pn 18 fun i => Y1 (st' i) := pn_drop 8 18 (f := Y1) fun i => (h1 i).trans (by decide)
  have d2 : pn 26 Y2 >>> 512 = pn 18 fun i => Y2 (st' i) := pn_drop 8 18 (f := Y2) fun i => (h2 i).trans (by decide)
  unfold T24.Ang.comb
  simp only [oa, om, on, or']
  rw [d1, d2, S18_eq, W18_eq, spread fun i => h1 _, R18_eq, pn_grid, Q18_eq, mul_comm (pn 18 _), pn_grid, pn_add]
  exact pn_congr _ fun k => by rw [mul_one, one_mul]

/-- fields of a slab are below `2^41` -/
def slOK (s : Slab) : Prop := ∀ c ∈ [s.a, s.t0, s.t1, s.t2, s.e0, s.e1, s.e2], c < 2^20736 ∧ c &&& (T24.Ang.R324 * (2^41 - 1)) = c
instance (s : Slab) : Decidable (slOK s) := by unfold slOK; infer_instance
theorem slabs_lt : ∀ s ∈ slabs, slOK s := by decide +kernel
theorem slabs_len : slabs.length = 26 := rfl
/-- the slab with first node `n` -/
def sb (n : Fin 26) : Slab := slabs.get (n.cast slabs_len.symm)
theorem slab_lt {s : Slab} (h : slOK s) {c : ℕ} (hc : c ∈ [s.a, s.t0, s.t1, s.t2, s.e0, s.e1, s.e2]) : c = pn 324 (fun k => sv c k) ∧ ∀ k : Fin 324, sv c k < 2^41 := by
  obtain ⟨a, b⟩ := h c hc
  have a' : c < 2^(64 * 324) := a
  refine ⟨dig 324 c a', fun k => mask_lt (n := 324) (b := 41) (by decide) a' ?_ k⟩
  rw [R324_eq, pn_mul] at b
  rwa [pn_congr 324 (g := fun _ => 2^41 - 1) fun _ => one_mul _] at b

/-- the inequality at the node with first coordinate `n` and lane `k` -/
def Nod (s : Slab) (k : Fin 324) (y t lb a0 a1 a2 m0 m1 m2 : ℕ) : Prop :=
  2^63 ≤ y + t + sv s.a k * lb + sv s.t0 k * a0 + sv s.t1 k * a1 + sv s.t2 k * a2 + sv s.e0 k * m0 + sv s.e1 k * m1 + sv s.e2 k * m2

theorem slab_spec {s : Slab} (hs : slOK s) {l : Fin 324 → ℕ} {Y : Fin 26 → ℕ} (hl : ∀ k, l k < 2^63) (hY : ∀ i, Y i < 2^62) {t lb a0 a1 a2 m0 m1 m2 : ℕ}
    (ht : t ≤ 2^63 + 2^58) (hlb : lb < 2^18) (h0 : a0 < 2^18) (h1 : a1 < 2^18) (h2 : a2 < 2^18) (k0 : m0 < 2^18) (k1 : m1 < 2^18) (k2 : m2 < 2^18) (n : Fin 26)
    (h : T24.Ang.slabOK (pn 324 l) (pn 26 Y) t lb a0 a1 a2 m0 m1 m2 n s = true) (k : Fin 324) : Nod s k (l k + Y n) t lb a0 a1 a2 m0 m1 m2 := by
  have e0 := slab_lt hs (c := s.a) (by simp)
  have e1 := slab_lt hs (c := s.t0) (by simp)
  have e2 := slab_lt hs (c := s.t1) (by simp)
  have e3 := slab_lt hs (c := s.t2) (by simp)
  have e4 := slab_lt hs (c := s.e0) (by simp)
  have e5 := slab_lt hs (c := s.e1) (by simp)
  have e6 := slab_lt hs (c := s.e2) (by simp)
  have y : (pn 26 Y >>> (64 * (n : ℕ))) &&& (2^64 - 1) = Y n := by
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact sv_pn (fun i => (hY i).trans (by decide)) n
  unfold T24.Ang.slabOK at h
  have h := Nat.eq_of_beq_eq_true h
  simp only [oa, om, on, or'] at h
  rw [show T24.Ang.M64 = 2^64 - 1 from rfl, y, R324_eq, mul_pn, e0.1, e1.1, e2.1, e3.1, e4.1, e5.1, e6.1] at h
  simp only [pn_mul, pn_add] at h
  have bd (i : Fin 324) : l i + (Y n + t) * 1 + sv s.a i * lb + sv s.t0 i * a0 + sv s.t1 i * a1 + sv s.t2 i * a2 + sv s.e0 i * m0 + sv s.e1 i * m1 + sv s.e2 i * m2 < 3 * 2^63 := by
    have p {u v : ℕ} (hu : u < 2^41) (hv : v < 2^18) : u * v ≤ 2^59 := (Nat.mul_le_mul hu.le hv.le).trans (by decide)
    have q0 := p (e0.2 i) hlb; have q1 := p (e1.2 i) h0; have q2 := p (e2.2 i) h1; have q3 := p (e3.2 i) h2
    have q4 := p (e4.2 i) k0; have q5 := p (e5.2 i) k1; have q6 := p (e6.2 i) k2
    have := hl i; have := hY n
    omega
  have r := top_pn 324 _ bd (fun i => ?_) k
  · unfold Nod; rw [mul_one] at r; rw [add_assoc (l k)]; exact r
  · have b : (T24.Ang.T324).testBit (64 * (i : ℕ) + 63) = true := by
      rw [T324_eq]; unfold pn
      rw [P24.Walk.testBit_pl_at (fin_inj 324) (fun _ => by decide) i (by decide)]; exact Nat.testBit_two_pow_self
    rw [← h, Nat.testBit_and, Bool.and_eq_true] at b
    exact b.1

theorem both_iff' (a b : Bool) : T24.Ang.both a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [T24.Ang.both]
theorem run_cons (L y0 t lb a0 a1 a2 m0 m1 m2 lo hi : ℕ) (s : Slab) (l : List Slab) (n : ℕ) :
    T24.Ang.run L y0 t lb a0 a1 a2 m0 m1 m2 lo hi (s :: l) n = T24.Ang.ifz (n - hi) (T24.Ang.ifz (lo - n)
      (T24.Ang.both (T24.Ang.slabOK L y0 t lb a0 a1 a2 m0 m1 m2 n s) (T24.Ang.run L y0 t lb a0 a1 a2 m0 m1 m2 lo hi l (n+1)))
      (T24.Ang.run L y0 t lb a0 a1 a2 m0 m1 m2 lo hi l (n+1))) true := rfl
theorem ifz_ite {α : Type} (x : ℕ) (a b : α) : T24.Ang.ifz x a b = if x = 0 then a else b := by cases x <;> rfl

theorem run_spec {L y0 t lb a0 a1 a2 m0 m1 m2 lo hi : ℕ} : ∀ (l : List Slab) (n : ℕ), T24.Ang.run L y0 t lb a0 a1 a2 m0 m1 m2 lo hi l n = true →
    ∀ i (h : i < l.length), lo ≤ n + i → n + i ≤ hi → T24.Ang.slabOK L y0 t lb a0 a1 a2 m0 m1 m2 (n + i) l[i] = true
  | [], _, _ => fun i h => absurd h (Nat.not_lt_zero i)
  | s :: l, n, r => fun i h h1 h2 => by
    rw [run_cons, ifz_ite, if_pos (by omega), ifz_ite] at r
    cases i with
    | zero =>
      rw [if_pos (by omega), both_iff'] at r; exact r.1
    | succ i =>
      have r' : T24.Ang.run L y0 t lb a0 a1 a2 m0 m1 m2 lo hi l (n+1) = true := by
        split_ifs at r
        · exact ((both_iff' _ _).mp r).2
        · exact r
      have := run_spec l (n+1) r' i (Nat.lt_of_succ_lt_succ h) (by omega) (by omega)
      rw [show n + 1 + i = n + (i + 1) by ring] at this
      exact this

theorem run_slabs {Y1 Y2 Y0 : Fin 26 → ℕ} (h1 : ∀ i, Y1 i < 2^62) (h2 : ∀ i, Y2 i < 2^62) (h0 : ∀ i, Y0 i < 2^62) {t lb a0 a1 a2 m0 m1 m2 lo hi : ℕ}
    (ht : t ≤ 2^63 + 2^58) (hlb : lb < 2^18) (h0' : a0 < 2^18) (h1' : a1 < 2^18) (h2' : a2 < 2^18) (k0 : m0 < 2^18) (k1 : m1 < 2^18) (k2 : m2 < 2^18)
    (h : T24.Ang.run (T24.Ang.comb (pn 26 Y1) (pn 26 Y2)) (pn 26 Y0) t lb a0 a1 a2 m0 m1 m2 lo hi slabs 0 = true) (n : Fin 26) (l1 : lo ≤ n) (l2 : (n : ℕ) ≤ hi) (k : Fin 324) :
    Nod (sb n) k (Y1 (st' (rw' k)) + Y2 (st' (cl' k)) + Y0 n) t lb a0 a1 a2 m0 m1 m2 := by
  have r := run_spec slabs 0 h n (by rw [slabs_len]; exact n.2) (by omega) (by omega)
  rw [zero_add, comb_eq h1 h2] at r
  exact slab_spec (slabs_lt _ (List.get_mem _ _)) (l := fun k => Y1 (st' (rw' k)) + Y2 (st' (cl' k)))
    (fun k => by have := h1 (st' (rw' k)); have := h2 (st' (cl' k)); show Y1 _ + Y2 _ < 2^63; omega) h0 ht hlb h0' h1' h2' k0 k1 k2 n r k

/-- **The three runs of a face.** -/
theorem face4_spec {Ya Yb Yc : Fin 26 → ℕ} (ha : ∀ i, Ya i < 2^62) (hb : ∀ i, Yb i < 2^62) (hc : ∀ i, Yc i < 2^62) {t lb aa ab ac ma mb mc la ha' lb0 hb' lc hc' : ℕ}
    (ht : t ≤ 2^63 + 2^58) (hlb : lb < 2^18) (h0 : aa < 2^18) (h1 : ab < 2^18) (h2 : ac < 2^18) (k0 : ma < 2^18) (k1 : mb < 2^18) (k2 : mc < 2^18)
    (h : T24.Ang.face4 (pn 26 Ya) (pn 26 Yb) (pn 26 Yc) t lb aa ab ac ma mb mc la ha' lb0 hb' lc hc' = true) :
    (∀ n : Fin 26, la ≤ n → (n : ℕ) ≤ ha' → ∀ k, Nod (sb n) k (Yb (st' (rw' k)) + Yc (st' (cl' k)) + Ya n) t lb aa ab ac ma mb mc) ∧
    (∀ n : Fin 26, (n : ℕ) < 8 → lb0 ≤ n → (n : ℕ) ≤ hb' → ∀ k, Nod (sb n) k (Yc (st' (rw' k)) + Ya (st' (cl' k)) + Yb n) t lb ab ac aa mb mc ma) ∧
    (∀ n : Fin 26, (n : ℕ) < 8 → lc ≤ n → (n : ℕ) ≤ hc' → ∀ k, Nod (sb n) k (Ya (st' (rw' k)) + Yb (st' (cl' k)) + Yc n) t lb ac aa ab mc ma mb) := by
  have m2 (x y : ℕ) : T24.Ang.min2 x y = min x y := by show x - (x - y) = _; omega
  unfold T24.Ang.face4 at h
  rw [both_iff', both_iff', ifz_ite, ifz_ite, m2, m2, os, os] at h
  obtain ⟨r1, r2, r3⟩ := h
  refine ⟨fun n l1 l2 k => run_slabs hb hc ha ht hlb h0 h1 h2 k0 k1 k2 r1 n l1 l2 k, fun n w l1 l2 k => ?_, fun n w l1 l2 k => ?_⟩
  · rw [if_neg (by omega)] at r2
    exact run_slabs hc ha hb ht hlb h1 h2 h0 k1 k2 k0 r2 n l1 (by omega) k
  · rw [if_neg (by omega)] at r3
    exact run_slabs ha hb hc ht hlb h2 h0 h1 k2 k0 k1 r3 n l1 (by omega) k
end P24.Ang
