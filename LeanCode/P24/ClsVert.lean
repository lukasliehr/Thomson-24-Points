import P24.ClsWin
import P24.ClsCyc
/-! # The inequality of a class certificate at one vertex -/
namespace P24.Class
open Finset P24.Walk P24.Hull24
noncomputable section
def PP (c : T24.Cls) (a : Vertex → ℕ) (k : ℕ) (x y : Vertex) : ℤ := T24.ent c k (a x) (a y)
def FF (c : T24.Cls) (a : Vertex → ℕ) (k x y : Vertex) : ℤ := T24.ent c (4 + a k) (a x) (a y)
/-- twice the potential of the edge `v b`, seen from `v` -/
def QQ (T : AdjTable) (c : T24.Cls) (a : Vertex → ℕ) (v b : Vertex) : ℤ :=
  ∑ p ∈ hood T v ∩ hood T b, ∑ q ∈ hood T v ∩ hood T b, if p = q then 0 else pot c (a v) (a b) (a p) (a q)
/-- a labelled triangulation without a pattern of the certificate -/
structure Fit (T : AdjTable) (c : T24.Cls) (a : Vertex → ℕ) : Prop where
  ep : c.ep < 2^40
  em : c.em < 2^40
  sy : ∀ t < 4 + c.n, ∀ x < c.n, ∀ y < c.n, T24.ent c t x y = T24.ent c t y x
  lt : ∀ i, a i < c.n
  dg : ∀ i, T24.nib4 c.dgs (a i) = dgr T i
  two : ∀ i, T24.nib4 c.fls (a i) = 2 → ∃ j, T i j = true ∧ dgr T j = 7
  clean : ∀ v b p q, T v b = true → p ≠ q → hood T v ∩ hood T b = {p, q} → Clean c (a v) (a p) (a b) (a q)
  del : ∀ v, ∀ f : Fin 4 → Vertex, Cyc T v 4 f → dgr T v = 4 → T24.has c.M (6 * T24.prd (dgr T (f 0)) (dgr T (f 2)) + T24.prd (dgr T (f 1)) (dgr T (f 3))) = 0 ∧
    T24.has c.M (6 * T24.prd (dgr T (f 1)) (dgr T (f 3)) + T24.prd (dgr T (f 0)) (dgr T (f 2))) = 0
  nz : ∀ i, T24.nd c.n4 c.n7 (dgr T i) ≠ 0
  vert : ∀ x < c.n, T24.vert c x ≠ 0
/-- the right hand side of the inequality at `v`, doubled -/
def rhs (T : AdjTable) (c : T24.Cls) (a : Vertex → ℕ) (v : Vertex) : ℤ :=
  share T (PP c a) (FF c a) v + ∑ b ∈ hood T v, QQ T c a v b + 2 * ((c.em : ℤ) - c.ep) * ∑ b ∈ hood T v, (s77 c (a v) (a b) : ℤ)
section
variable {T : AdjTable} (m : Mesh T) {c : T24.Cls} {a : Vertex → ℕ} (H : Fit T c a) {v : Vertex}
include H
theorem Fit.wz_comm (p b q : Vertex) (m2 m0 s7 : ℕ) (h2 : m2 < 4) (h0 : m0 < 4) : wz c (a v) (a p) (a b) (a q) m2 m0 s7 = wz c (a v) (a q) (a b) (a p) m2 m0 s7 := by
  have lv := H.lt v; have lp := H.lt p; have lq := H.lt q; have lb := H.lt b
  unfold wz
  rw [H.sy (4 + a v) (by omega) (a p) lp (a b) lb, H.sy (4 + a v) (by omega) (a b) lb (a q) lq, H.sy m2 (by omega) (a p) lp (a q) lq, H.sy m0 (by omega) (a p) lp (a q) lq, pot_comm]; ring
section
variable {d : ℕ} [NeZero d] {f : Fin d → Vertex} (C : Cyc T v d f)
include C m
/-- value of the window number `i` -/
def zz (c : T24.Cls) (a : Vertex → ℕ) (v : Vertex) (f : Fin d → Vertex) (i : Fin d) : ℤ :=
  wz c (a v) (a (f (i - 1))) (a (f i)) (a (f (i + 1))) (hiC c (a v)) (loC c (a v)) (s77 c (a v) (a (f i)))
def gg (c : T24.Cls) (a : Vertex → ℕ) (f : Fin d → Vertex) (i j : Fin d) : ℤ := (T24.ent c 1 (a (f i)) (a (f j)) : ℤ) - T24.ent c 0 (a (f i)) (a (f j))
theorem Fit.rhs_eq : rhs T c a v = 2 * ∑ i, zz c a v f i + 2 * ∑ i, ∑ j, if Off d i j then gg c a f i j else 0 := by
  have hh : hiM T v = hiC c (a v) := by unfold hiM hiC; rw [H.dg]
  have hl : loM T v = loC c (a v) := by unfold loM loC; rw [H.dg]
  have h3 : hiC c (a v) < 4 := by unfold hiC; split <;> decide
  have l3 : loC c (a v) < 4 := by unfold loC; split <;> decide
  have q (i : Fin d) : QQ T c a v (f i) = 2 * pot c (a v) (a (f i)) (a (f (i - 1))) (a (f (i + 1))) :=
    C.two m i (g := fun p q => pot c (a v) (a (f i)) (a p) (a q)) fun p q => pot_comm _ _ _ _ _
  unfold rhs
  rw [C.share m (P := PP c a) (F := FF c a) (fun k hk x y => by unfold PP; rw [H.sy k (by omega) _ (H.lt x) _ (H.lt y)]), C.sum, C.sum, hh, hl]
  simp only [q]
  rw [← mul_sum, mul_assoc, mul_sum (a := (c.em : ℤ) - c.ep)]
  have e : ∑ i, zz c a v f i = ∑ i, (FF c a v (f (i - 1)) (f i) + FF c a v (f (i + 1)) (f i) - PP c a 0 v (f i) + (PP c a (hiC c (a v)) (f (i - 1)) (f (i + 1)) - PP c a (loC c (a v)) (f (i - 1)) (f (i + 1)))) +
      ∑ i, pot c (a v) (a (f i)) (a (f (i - 1))) (a (f (i + 1))) + ∑ i, ((c.em : ℤ) - c.ep) * (s77 c (a v) (a (f i)) : ℤ) := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold zz wz FF PP
    have lv := H.lt v
    rw [H.sy (4 + a v) (by omega) (a (f (i + 1))) (H.lt _) (a (f i)) (H.lt _)]; ring
  rw [e]
  have e' : (∑ i, ∑ j, if Off d i j then PP c a 1 (f i) (f j) - PP c a 0 (f i) (f j) else 0) = ∑ i, ∑ j, if Off d i j then gg c a f i j else 0 := rfl
  rw [e']; ring
theorem Fit.win (i : Fin d) : (T24.win c (a v) (a (f (i - 1))) (a (f i)) (a (f (i + 1))) : ℤ) = 2^44 + zz c a v f i ∧ T24.win c (a v) (a (f (i - 1))) (a (f i)) (a (f (i + 1))) < 2^50 := 
  win_clean H.ep H.em (by rw [H.dg]; exact (m.min v (mem_support.mpr ⟨_, C.nb i⟩))) (H.clean _ _ _ _ (C.nb i) (C.ne m i) (C.com i))
theorem Fit.win_rev (i : Fin d) : (T24.win c (a v) (a (f (i + 1))) (a (f i)) (a (f (i - 1))) : ℤ) = 2^44 + zz c a v f i := by
  have h3 : hiC c (a v) < 4 := by unfold hiC; split <;> decide
  have l3 : loC c (a v) < 4 := by unfold loC; split <;> decide
  rw [(win_clean H.ep H.em (by rw [H.dg]; exact (m.min v (mem_support.mpr ⟨_, C.nb i⟩))) (H.clean _ _ _ _ (C.nb i) (C.ne m i).symm (by rw [C.com i, pair_comm]))).1,
    H.wz_comm _ _ _ _ _ _ h3 l3]; rfl
omit m in
theorem Fit.gg_comm (i j : Fin d) : gg c a f i j = gg c a f j i := by
  unfold gg; rw [H.sy 1 (by omega) _ (H.lt _) _ (H.lt _), H.sy 0 (by omega) _ (H.lt _) _ (H.lt _)]
omit m in
theorem Fit.phi (i j : Fin d) : (phi c (a (f i)) (a (f j)) : ℤ) = 2^44 + 2 * gg c a f i j := (phi_val _ _ _).1
end
include m
theorem Fit.vert4 (dv : dgr T v = 4) : 2 * ((T24.l48 c.dl (dgr T v - 4) : ℤ) - T24.l48 c.sl (a v)) ≤ rhs T c a v := by
  have hv := H.vert _ (H.lt v)
  have z : T24.nd c.n4 c.n7 (T24.nib4 c.dgs (a v)) ≠ 0 := by rw [H.dg]; exact H.nz v
  have ne : (hood T v).Nonempty := card_pos.mp (by change 0 < dgr T v; omega)
  obtain ⟨s, hs, mn⟩ := exists_min_image (hood T v) a ne
  obtain ⟨f, f0, C⟩ := cyc_of m (hood_mem.mp hs) 4 (by simp) dv
  have l (i) : a (f 0) ≤ a (f i) := by rw [f0]; exact mn _ (hood_mem.mpr (C.nb i))
  have w := H.win m C
  obtain ⟨n1, n2⟩ := H.del v f C dv
  simp only [← H.dg] at n1 n2
  have r := word4_spec (winEnc H.ep H.em (a v)) (vert_4 hv z (by rw [H.dg, dv]) (a (f 0)) (H.lt _)) (H.lt _) (H.lt (f 1)) (H.lt (f 2)) (H.lt (f 3)) (l 1) (l 2) (l 3) n1 n2
  have t := (thr_val c (a v) 4 4 (by decide)).2
  rw [H.rhs_eq m C, off_sum4, Fin.sum_univ_four, dv]
  have r : (T24.thr c (a v) 4 4 : ℤ) ≤ _ := Nat.cast_le.mpr r
  push_cast at r t
  have w0 : (T24.win c (a v) (a (f 3)) (a (f 0)) (a (f 1)) : ℤ) = 2^44 + zz c a v f 0 := (w 0).1
  have w1 : (T24.win c (a v) (a (f 0)) (a (f 1)) (a (f 2)) : ℤ) = 2^44 + zz c a v f 1 := (w 1).1
  have w2 : (T24.win c (a v) (a (f 1)) (a (f 2)) (a (f 3)) : ℤ) = 2^44 + zz c a v f 2 := (w 2).1
  have w3 : (T24.win c (a v) (a (f 2)) (a (f 3)) (a (f 0)) : ℤ) = 2^44 + zz c a v f 3 := (w 3).1
  rw [w0, w1, w2, w3] at r
  linarith
/-- a first neighbour for the words -/
theorem Fit.first {d : ℕ} [NeZero d] (hd : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7) (dv : dgr T v = d) {g : ℕ → ℕ → ℕ} (h : T24.starts c (a v) g ≠ 0) :
    ∃ f : Fin d → Vertex, Cyc T v d f ∧ ∃ lo, (∀ i, lo ≤ a (f i)) ∧ g (a (f 0)) lo ≠ 0 := by
  have ne : (hood T v).Nonempty := card_pos.mp (by change 0 < dgr T v; omega)
  haveI : Nonempty {x // x ∈ hood T v} := ne.to_subtype
  obtain ⟨⟨s, hs⟩, lo, h1, h2⟩ := starts_spec h (fun x : {x // x ∈ hood T v} => a x.1) (fun _ => H.lt _) fun h => by
    obtain ⟨j, h1, h2⟩ := H.two v h
    exact ⟨⟨j, hood_mem.mpr h1⟩, by rw [H.dg]; exact h2⟩
  obtain ⟨f, f0, C⟩ := cyc_of m (hood_mem.mp hs) d hd dv
  exact ⟨f, C, lo, fun i => h1 ⟨f i, hood_mem.mpr (C.nb i)⟩, by rw [f0]; exact h2⟩
theorem Fit.vert5 (dv : dgr T v = 5) : 2 * ((T24.l48 c.dl (dgr T v - 4) : ℤ) - T24.l48 c.sl (a v)) ≤ rhs T c a v := by
  have z : T24.nd c.n4 c.n7 (T24.nib4 c.dgs (a v)) ≠ 0 := by rw [H.dg]; exact H.nz v
  obtain ⟨f, C, lo, l, g⟩ := H.first m (by simp) dv (vert_5 (H.vert _ (H.lt v)) z (by rw [H.dg, dv]))
  have w := H.win m C
  have r := word5_spec (winEnc H.ep H.em (a v)) (thr_val c (a v) 5 5 (by decide)).1 g (H.lt _) (l 1) (l 2) (l 3) (H.lt _) (H.lt _) (H.lt _) (H.lt (f 4)) (w 1).2 (w 2).2
  have t := (thr_val c (a v) 5 5 (by decide)).2
  rw [H.rhs_eq m C, off_sum5, Fin.sum_univ_five, dv]
  have r : (T24.thr c (a v) 5 5 : ℤ) ≤ _ := Nat.cast_le.mpr r
  push_cast at r t
  have w0 : (T24.win c (a v) (a (f 1)) (a (f 0)) (a (f 4)) : ℤ) = 2^44 + zz c a v f 0 := H.win_rev m C 0
  have w1 : (T24.win c (a v) (a (f 0)) (a (f 1)) (a (f 2)) : ℤ) = 2^44 + zz c a v f 1 := (w 1).1
  have w2 : (T24.win c (a v) (a (f 1)) (a (f 2)) (a (f 3)) : ℤ) = 2^44 + zz c a v f 2 := (w 2).1
  have w3 : (T24.win c (a v) (a (f 2)) (a (f 3)) (a (f 4)) : ℤ) = 2^44 + zz c a v f 3 := (w 3).1
  have w4 : (T24.win c (a v) (a (f 3)) (a (f 4)) (a (f 0)) : ℤ) = 2^44 + zz c a v f 4 := (w 4).1
  rw [w0, w1, w2, w3, w4] at r
  linarith
theorem Fit.vert6 (dv : dgr T v = 6) : 2 * ((T24.l48 c.dl (dgr T v - 4) : ℤ) - T24.l48 c.sl (a v)) ≤ rhs T c a v := by
  have z : T24.nd c.n4 c.n7 (T24.nib4 c.dgs (a v)) ≠ 0 := by rw [H.dg]; exact H.nz v
  obtain ⟨f, C, lo, l, g⟩ := H.first m (by simp) dv (vert_6 (H.vert _ (H.lt v)) z (by rw [H.dg, dv]))
  have w := H.win m C
  have r := word6_spec (winEnc H.ep H.em (a v)) (thr_val c (a v) 6 9 (by decide)).1 g (H.lt _) (l 1) (l 2) (l 3) (l 4) (H.lt _) (H.lt _) (H.lt _) (H.lt _) (H.lt (f 5)) (w 1).2 (w 2).2 (w 3).2
  have t := (thr_val c (a v) 6 9 (by decide)).2
  rw [H.rhs_eq m C, off_sum6 (H.gg_comm C), Fin.sum_univ_six, dv]
  have r : (T24.thr c (a v) 6 9 : ℤ) ≤ _ := Nat.cast_le.mpr r
  push_cast at r t
  have w0 : (T24.win c (a v) (a (f 1)) (a (f 0)) (a (f 5)) : ℤ) = 2^44 + zz c a v f 0 := H.win_rev m C 0
  have w1 : (T24.win c (a v) (a (f 0)) (a (f 1)) (a (f 2)) : ℤ) = 2^44 + zz c a v f 1 := (w 1).1
  have w2 : (T24.win c (a v) (a (f 1)) (a (f 2)) (a (f 3)) : ℤ) = 2^44 + zz c a v f 2 := (w 2).1
  have w3 : (T24.win c (a v) (a (f 2)) (a (f 3)) (a (f 4)) : ℤ) = 2^44 + zz c a v f 3 := (w 3).1
  have w4 : (T24.win c (a v) (a (f 3)) (a (f 4)) (a (f 5)) : ℤ) = 2^44 + zz c a v f 4 := (w 4).1
  have w5 : (T24.win c (a v) (a (f 4)) (a (f 5)) (a (f 0)) : ℤ) = 2^44 + zz c a v f 5 := (w 5).1
  rw [w0, w1, w2, w3, w4, w5, H.phi C, H.phi C, H.phi C] at r
  linarith
theorem Fit.vert7 (dv : dgr T v = 7) : 2 * ((T24.l48 c.dl (dgr T v - 4) : ℤ) - T24.l48 c.sl (a v)) ≤ rhs T c a v := by
  have z : T24.nd c.n4 c.n7 (T24.nib4 c.dgs (a v)) ≠ 0 := by rw [H.dg]; exact H.nz v
  obtain ⟨f, C, lo, l, g⟩ := H.first m (by simp) dv (vert_7 (H.vert _ (H.lt v)) z (by rw [H.dg, dv]))
  have w := H.win m C
  have r := word7_spec (winEnc H.ep H.em (a v)) (thr_val c (a v) 7 14 (by decide)).1 g (H.lt _) (l 1) (l 2) (l 3) (l 4) (l 5) (H.lt _) (H.lt _) (H.lt _) (H.lt _) (H.lt _) (H.lt (f 6))
    (w 1).2 (w 2).2 (w 3).2 (w 4).2
  have t := (thr_val c (a v) 7 14 (by decide)).2
  rw [H.rhs_eq m C, off_sum7 (H.gg_comm C), Fin.sum_univ_seven, dv]
  have r : (T24.thr c (a v) 7 14 : ℤ) ≤ _ := Nat.cast_le.mpr r
  push_cast at r t
  have w0 : (T24.win c (a v) (a (f 1)) (a (f 0)) (a (f 6)) : ℤ) = 2^44 + zz c a v f 0 := H.win_rev m C 0
  have w1 : (T24.win c (a v) (a (f 0)) (a (f 1)) (a (f 2)) : ℤ) = 2^44 + zz c a v f 1 := (w 1).1
  have w2 : (T24.win c (a v) (a (f 1)) (a (f 2)) (a (f 3)) : ℤ) = 2^44 + zz c a v f 2 := (w 2).1
  have w3 : (T24.win c (a v) (a (f 2)) (a (f 3)) (a (f 4)) : ℤ) = 2^44 + zz c a v f 3 := (w 3).1
  have w4 : (T24.win c (a v) (a (f 3)) (a (f 4)) (a (f 5)) : ℤ) = 2^44 + zz c a v f 4 := (w 4).1
  have w5 : (T24.win c (a v) (a (f 4)) (a (f 5)) (a (f 6)) : ℤ) = 2^44 + zz c a v f 5 := (w 5).1
  have w6 : (T24.win c (a v) (a (f 5)) (a (f 6)) (a (f 0)) : ℤ) = 2^44 + zz c a v f 6 := (w 6).1
  rw [w0, w1, w2, w3, w4, w5, w6, H.phi C, H.phi C, H.phi C, H.phi C, H.phi C, H.phi C, H.phi C] at r
  linarith
end
/-- condition (i) of D15 at the vertex `v` -/
theorem Fit.all {T : AdjTable} (A : Adm T) {c : T24.Cls} {a : Vertex → ℕ} (H : Fit T c a) (v : Vertex) :
    2 * ((T24.l48 c.dl (dgr T v - 4) : ℤ) - T24.l48 c.sl (a v)) ≤ rhs T c a v := by
  have h1 := A.low v; have h2 := A.high v
  change 4 ≤ dgr T v at h1; change dgr T v ≤ 7 at h2
  have : dgr T v = 4 ∨ dgr T v = 5 ∨ dgr T v = 6 ∨ dgr T v = 7 := by omega
  rcases this with h | h | h | h
  exacts [H.vert4 A.mesh h, H.vert5 A.mesh h, H.vert6 A.mesh h, H.vert7 A.mesh h]
end
end P24.Class
