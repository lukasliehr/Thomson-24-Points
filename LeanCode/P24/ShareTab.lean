import T24.Price.Link
set_option Elab.async false
set_option maxRecDepth 100000
/-! # The lists of the price tables are complete and the hinge weights are symmetric; the link checks as inequalities -/
namespace P24.Price
open T24.Price (Tb Fa Fc Ne tbs dg hw)
noncomputable section
def is4 (T : Tb) (a : Nat) : Nat := if dg T a = 4 then 1 else 0
def symB (T : Tb) : Bool := (List.range T.n).all fun a => (List.range T.n).all fun b => Nat.beq (hw T a b) (hw T b a)
def nonB (T : Tb) : Bool := (List.range T.n).all fun a => (List.range T.n).all fun b => Nat.blt b a || T.non.any fun e => Nat.beq e.a a && Nat.beq e.b b
def fcsB (T : Tb) : Bool := (List.range T.n).all fun a => (List.range T.n).all fun b => Nat.blt b a || (List.range T.n).all fun c =>
  Nat.blt c b || (Nat.blt 1 (is4 T a + is4 T b + is4 T c) || T.fcs.any fun f => Nat.beq f.a a && (Nat.beq f.b b && Nat.beq f.c c))
theorem tabs_ok : (tbs.all fun T => symB T && (nonB T && fcsB T)) = true := by decide +kernel
theorem tab_ok {T : Tb} (h : T ∈ tbs) : symB T = true ∧ nonB T = true ∧ fcsB T = true := by
  have := List.all_eq_true.mp tabs_ok T h
  simpa only [Bool.and_eq_true] using this
theorem range_all {n : Nat} {p : Nat → Bool} (h : (List.range n).all p = true) {a : Nat} (ha : a < n) : p a = true := List.all_eq_true.mp h a (List.mem_range.mpr ha)
theorem hw_symm {T : Tb} (h : T ∈ tbs) {a b : Nat} (ha : a < T.n) (hb : b < T.n) : hw T a b = hw T b a :=
  Nat.eq_of_beq_eq_true (range_all (range_all (tab_ok h).1 ha) hb)
theorem blt_no {a b : Nat} (h : a ≤ b) : Nat.blt b a = false := by
  rw [← Bool.not_eq_true, Nat.blt_eq]; omega
theorem non_ex {T : Tb} (h : T ∈ tbs) {a b : Nat} (ha : a < T.n) (hb : b < T.n) (ab : a ≤ b) : ∃ e ∈ T.non, e.a = a ∧ e.b = b := by
  have := range_all (range_all (tab_ok h).2.1 ha) hb
  rw [blt_no ab, Bool.false_or, List.any_eq_true] at this
  obtain ⟨e, he, k⟩ := this
  rw [Bool.and_eq_true] at k
  exact ⟨e, he, Nat.eq_of_beq_eq_true k.1, Nat.eq_of_beq_eq_true k.2⟩
theorem fcs_ex {T : Tb} (h : T ∈ tbs) {a b c : Nat} (ha : a < T.n) (hb : b < T.n) (hc : c < T.n) (ab : a ≤ b) (bc : b ≤ c) (four : is4 T a + is4 T b + is4 T c ≤ 1) :
    ∃ f ∈ T.fcs, f.a = a ∧ f.b = b ∧ f.c = c := by
  have := range_all (range_all (tab_ok h).2.2 ha) hb
  rw [blt_no ab, Bool.false_or] at this
  have := range_all this hc
  rw [blt_no bc, Bool.false_or, blt_no four, Bool.false_or, List.any_eq_true] at this
  obtain ⟨e, he, k⟩ := this
  rw [Bool.and_eq_true, Bool.and_eq_true] at k
  exact ⟨e, he, Nat.eq_of_beq_eq_true k.1, Nat.eq_of_beq_eq_true k.2.1, Nat.eq_of_beq_eq_true k.2.2⟩
/-! ### The checks of `lk` -/
theorem le_of {a b : Nat} (h : T24.Price.le a b ≠ 0) : a ≤ b := by
  unfold T24.Price.le at h
  cases k : Nat.sub a b with
  | zero => have : a - b = 0 := k; omega
  | succ n => rw [k] at h; exact absurd rfl h
theorem all_of {α : Type} {l : List α} {f : α → Nat} (h : T24.Price.all l f ≠ 0) : ∀ x ∈ l, f x ≠ 0 := by
  induction l with
  | nil => intro x hx; exact absurd hx List.not_mem_nil
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := T24.Price.an_ne (show T24.Price.an (f a) (T24.Price.all l f) ≠ 0 from h)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact ih h2 x hx
theorem ifz0 {α : Type} (a b : α) : T24.Price.ifz 0 a b = a := rfl
/-- the label 0 is skipped only if it does not occur -/
def Used (sk a : Nat) : Prop := sk = 0 ∨ a ≠ 0
theorem skp_z {sk a b c : Nat} (ha : Used sk a) (hb : Used sk b) (hc : Used sk c) : T24.Price.skp sk a b c = 0 := by
  cases sk with
  | zero => rfl
  | succ n =>
    have h {x} (h : Used (n+1) x) : ∃ y, x = y + 1 := by
      rcases h with h | h
      · exact absurd h (Nat.succ_ne_zero n)
      · exact ⟨x - 1, by omega⟩
    obtain ⟨x, rfl⟩ := h ha; obtain ⟨y, rfl⟩ := h hb; obtain ⟨z, rfl⟩ := h hc
    rfl
/-- `lkN` with a variable for the shift, so that the kernel never unfolds an addition of the large number -/
def lkG (K sk : Nat) (ln : Nat → Nat → Nat → Nat) (ps : List Nat) (p0 a b q0 q1 q2 q3 : Nat) : Nat :=
  T24.Price.ifz (T24.Price.skp sk a b 1)
   ((fun x y => (fun f => T24.Price.an (T24.Price.an (f 0 x y q0) (T24.Price.an (f 1 x y q1) (T24.Price.an (f 2 x y q2) (f 3 x y q3))))
      (T24.Price.an (f 0 y x q0) (T24.Price.an (f 1 y x q1) (T24.Price.an (f 2 y x q2) (f 3 y x q3)))))
     (fun m x y q => T24.Price.le (Nat.add (ln m x y) (Nat.mul 3 p0)) (Nat.mul 3 (Nat.add q K)))) (T24.Price.nth ps a) (T24.Price.nth ps b)) 1
theorem lkG_eq (sk : Nat) (ln : Nat → Nat → Nat → Nat) (ps : List Nat) (p0 a b q0 q1 q2 q3 : Nat) (u0 u1 u2 u3 : List Nat) :
    T24.Price.lkN sk ln ps p0 ⟨a, b, q0, q1, q2, q3, u0, u1, u2, u3⟩ = lkG 68719476736 sk ln ps p0 a b q0 q1 q2 q3 := rfl
theorem lkG_spec {K sk : Nat} {ln : Nat → Nat → Nat → Nat} {ps : List Nat} {p0 a b q0 q1 q2 q3 : Nat} (k : lkG K sk ln ps p0 a b q0 q1 q2 q3 ≠ 0) (ha : Used sk a) (hb : Used sk b) :
    let A := T24.Price.nth ps a; let B := T24.Price.nth ps b
    (ln 0 A B + 3 * p0 ≤ 3 * (q0 + K) ∧ ln 1 A B + 3 * p0 ≤ 3 * (q1 + K) ∧ ln 2 A B + 3 * p0 ≤ 3 * (q2 + K) ∧ ln 3 A B + 3 * p0 ≤ 3 * (q3 + K)) ∧
    (ln 0 B A + 3 * p0 ≤ 3 * (q0 + K) ∧ ln 1 B A + 3 * p0 ≤ 3 * (q1 + K) ∧ ln 2 B A + 3 * p0 ≤ 3 * (q2 + K) ∧ ln 3 B A + 3 * p0 ≤ 3 * (q3 + K)) := by
  unfold lkG at k
  have z : T24.Price.skp sk a b 1 = 0 := skp_z ha hb (.inr Nat.one_ne_zero)
  simp only [z, ifz0] at k
  obtain ⟨k1, k2⟩ := T24.Price.an_ne k
  obtain ⟨a0, k1⟩ := T24.Price.an_ne k1
  obtain ⟨a1, k1⟩ := T24.Price.an_ne k1
  obtain ⟨a2, a3⟩ := T24.Price.an_ne k1
  obtain ⟨b0, k2⟩ := T24.Price.an_ne k2
  obtain ⟨b1, k2⟩ := T24.Price.an_ne k2
  obtain ⟨b2, b3⟩ := T24.Price.an_ne k2
  exact ⟨⟨le_of a0, le_of a1, le_of a2, le_of a3⟩, le_of b0, le_of b1, le_of b2, le_of b3⟩
section
variable {T : Tb} {sk : Nat} {ln : Nat → Nat → Nat → Nat} {ps : List Nat} {th p0 f0 : Nat} (h : T24.Price.lk T sk ln ps th p0 f0 ≠ 0)
include h
theorem lk_th : 2520 * 223347074052 + 264 * 6720000000000 + 529200 * 68719476736 < 420 * th + (529200 * p0 + 264 * f0) := by
  unfold T24.Price.lk at h
  exact le_of (T24.Price.an_ne (T24.Price.an_ne h).2).2
theorem lk_non {e : Ne} (he : e ∈ T.non) (ha : Used sk e.a) (hb : Used sk e.b) :
    let A := T24.Price.nth ps e.a; let B := T24.Price.nth ps e.b
    (ln 0 A B + 3 * p0 ≤ 3 * (e.p0 + 68719476736) ∧ ln 1 A B + 3 * p0 ≤ 3 * (e.p1 + 68719476736) ∧ ln 2 A B + 3 * p0 ≤ 3 * (e.p2 + 68719476736) ∧ ln 3 A B + 3 * p0 ≤ 3 * (e.p3 + 68719476736)) ∧
    (ln 0 B A + 3 * p0 ≤ 3 * (e.p0 + 68719476736) ∧ ln 1 B A + 3 * p0 ≤ 3 * (e.p1 + 68719476736) ∧ ln 2 B A + 3 * p0 ≤ 3 * (e.p2 + 68719476736) ∧ ln 3 B A + 3 * p0 ≤ 3 * (e.p3 + 68719476736)) := by
  unfold T24.Price.lk at h
  have k := all_of (T24.Price.an_ne h).1 e he
  obtain ⟨a, b, q0, q1, q2, q3, u0, u1, u2, u3⟩ := e
  rw [lkG_eq] at k
  exact lkG_spec k ha hb
theorem lk_fcs {f : Fc} (hf : f ∈ T.fcs) (ha : Used sk f.a) (hb : Used sk f.b) (hc : Used sk f.c) :
    let A := T24.Price.nth ps f.a; let B := T24.Price.nth ps f.b; let C := T24.Price.nth ps f.c
    let s := f0 + (T24.Price.vd T f.a + (T24.Price.vd T f.b + T24.Price.vd T f.c))
    (420 * ln (4 + A) B C + s ≤ 420 * f.w ∧ 420 * ln (4 + A) C B + s ≤ 420 * f.w ∧ 420 * ln (4 + B) A C + s ≤ 420 * f.w) ∧
    (420 * ln (4 + B) C A + s ≤ 420 * f.w ∧ 420 * ln (4 + C) A B + s ≤ 420 * f.w ∧ 420 * ln (4 + C) B A + s ≤ 420 * f.w) := by
  unfold T24.Price.lk at h
  have k := all_of (T24.Price.an_ne (T24.Price.an_ne h).2).1 f hf
  obtain ⟨a, b, c, w, u0, u1, u2, u3⟩ := f
  unfold T24.Price.lkF at k
  have z : T24.Price.skp sk a b c = 0 := skp_z ha hb hc
  simp only [z, ifz0] at k
  obtain ⟨k1, k2⟩ := T24.Price.an_ne k
  obtain ⟨a0, k1⟩ := T24.Price.an_ne k1
  obtain ⟨a1, a2⟩ := T24.Price.an_ne k1
  obtain ⟨b0, k2⟩ := T24.Price.an_ne k2
  obtain ⟨b1, b2⟩ := T24.Price.an_ne k2
  exact ⟨⟨le_of a0, le_of a1, le_of a2⟩, le_of b0, le_of b1, le_of b2⟩
end
end
end P24.Price
