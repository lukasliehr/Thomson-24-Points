import P24.PlanQuadFace
import P24.PlanFaces

/-! Successive faces around a vertex and arcs of at least three faces (S22). -/

namespace P24.Plan
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

/-- What earlier parts give for one configuration. -/
structure Known {Y : Config} (A : Faceted Y) : Prop where
  hy : admissible Y
  cap : Cap Y 0.84
  sep : ∀ i j, i ≠ j → prod Y i j < 0.811
  fac : faces A.mask ⊆ A.tiles
  low : ∀ i j, A.tab i j = true → 0.4112 < prod Y i j
  strong : ∀ i j, i ≠ j → 0.54 ≤ prod Y i j → A.tab i j = true
  weak : ∀ i j k, Tri A i j k → 0.54 ≤ prod Y i j ∨ 0.54 ≤ prod Y i k
  sup : ∀ i j k, Tri A i j k → Supported (prod Y j k) (prod Y i k) (prod Y i j)
  four : ∀ i, 4 ≤ deg A.tab i
  twin : ∀ i j, A.tab i j = true → deg A.tab i = 4 → deg A.tab j ≠ 4

variable {Y : Config} {A : Faceted Y} (K : Known A)

theorem prod_comm (Y : Config) (i j : Label) : prod Y i j = prod Y j i := real_inner_comm _ _

namespace Known
include K

theorem sym {i j : Label} (e : A.tab i j = true) : A.tab j i = true := (A.mask_sym ..).trans e
theorem ne {i j : Label} (e : A.tab i j = true) : i ≠ j := ((A.edge ..).mp e).1

/-- `b` is the next neighbour of `i` after `a`, counterclockwise. -/
def _root_.P24.Plan.nx {Y : Config} (A : Faceted Y) (i a b : Label) : Prop := A.positiveFace i a b

theorem nx_ex {i a : Label} (e : A.tab i a = true) : ∃! b, nx A i a b :=
  A.positive_exists K.hy (by norm_num : (0:ℝ) ≤ 0.84) K.cap K.fac e
theorem nx_rot {i a b : Label} (h : nx A i a b) : nx A a b i := A.positive_rotate h
theorem px_ex {i b : Label} (e : A.tab i b = true) : ∃! a, nx A i a b := by
  obtain ⟨a, h, u⟩ := K.nx_ex (K.sym e)
  exact ⟨a, K.nx_rot h, fun a' h' => u a' (K.nx_rot (K.nx_rot h'))⟩
theorem nx_tri {i a b : Label} (h : nx A i a b) : Tri A i a b := (tri_iff A K.fac ..).mpr h.1
theorem nx_e {i a b : Label} (h : nx A i a b) : A.tab i a = true ∧ A.tab a b = true ∧ A.tab i b = true :=
  ⟨h.1.2.2.2.1, h.1.2.2.2.2.1, K.sym h.1.2.2.2.2.2⟩
theorem nx_uniq {i a b c : Label} (h : nx A i a b) (h' : nx A i a c) : b = c := (K.nx_ex (K.nx_e h).1).unique h h'
theorem px_uniq {i a b c : Label} (h : nx A i a b) (h' : nx A i c b) : a = c := (K.px_ex (K.nx_e h).2.2).unique h h'

theorem nx_lt {i a b : Label} (h : nx A i a b) : tu K.hy i a b < Real.pi :=
  (tu_lt K.hy A K.cap (K.nx_e h).1 (K.nx_e h).2.2 h.1.2.1).mpr h.2

theorem nx_angle {i a b : Label} (h : nx A i a b) :
    tu K.hy i a b = angle (prod Y a b) (prod Y i a) (prod Y i b) := by
  obtain ⟨ea, -, eb⟩ := K.nx_e h
  have p := tu_pos K.hy A K.cap ea eb h.1.2.1
  have nz {c : Label} (e : A.tab i c = true) : (frame K.hy i).project (Y c) ≠ 0 :=
    A.nonzero_projection K.hy (by norm_num : (0:ℝ) ≤ 0.84) K.cap _ e
  exact ((frame K.hy i).angle_at (K.hy.2 _) (K.hy.2 _) (nz ea) (nz eb) p.1.le (K.nx_lt h).le
    (TangentCircle.gap_cos ..)).symm

theorem nx_min {i a b l : Label} (h : nx A i a b) (e : A.tab i l = true) (al : a ≠ l) :
    tu K.hy i a b ≤ tu K.hy i a l := by
  have t := K.nx_tri h
  exact A.minimal_short K.hy (by norm_num : (0:ℝ) ≤ 0.84) K.cap (frame K.hy i) t.2.2.2 t.1 t.2.2.1.symm t.2.1 (K.nx_lt h) e al

/-- Splitting off the first face. -/
theorem split_first {i a b c : Label} (h : nx A i a c) (e : A.tab i b = true) (ab : a ≠ b) (cb : c ≠ b) :
    tu K.hy i a b = tu K.hy i a c + tu K.hy i c b := by
  obtain ⟨ea, -, ec⟩ := K.nx_e h
  refine tu_add K.hy A K.cap ea ec e h.1.2.1 ab cb (lt_of_le_of_ne (K.nx_min h e ab) fun q => cb ?_)
  exact tu_inj K.hy A K.cap ec e q

/-- Splitting off the last face. -/
theorem split_last {i a b c : Label} (h : nx A i c b) (e : A.tab i a = true) (ab : a ≠ b) (ca : c ≠ a) :
    tu K.hy i a b = tu K.hy i a c + tu K.hy i c b := by
  obtain ⟨ec, -, eb⟩ := K.nx_e h
  have s := K.nx_min h e ca
  have s' : tu K.hy i c b < tu K.hy i c a := lt_of_le_of_ne s fun q => ab.symm (tu_inj K.hy A K.cap eb e q)
  have t := tu_add K.hy A K.cap ec eb e h.1.2.1 ca ab.symm s'
  have r1 := tu_rev K.hy A K.cap ec e ca
  have r2 := tu_rev K.hy A K.cap eb e ab.symm
  linarith

theorem nx_last {i a b l : Label} (h : nx A i a b) (e : A.tab i l = true) (bl : b ≠ l) :
    tu K.hy i a b ≤ tu K.hy i l b := by
  by_cases q : a = l
  · rw [q]
  · rw [K.split_last h e bl.symm q]
    have := (tu_pos K.hy A K.cap e (K.nx_e h).1 (Ne.symm q)).1
    linarith

/-! Bounds for one face. -/

theorem dom {i a b : Label} (h : nx A i a b) : 0.4112 < prod Y i a ∧ prod Y i a < 0.811 ∧ 0.4112 < prod Y i b ∧
    prod Y i b < 0.811 ∧ 0.4112 < prod Y a b ∧ prod Y a b < 0.811 := by
  obtain ⟨ea, eab, eb⟩ := K.nx_e h
  exact ⟨K.low _ _ ea, K.sep _ _ (K.ne ea), K.low _ _ eb, K.sep _ _ (K.ne eb), K.low _ _ eab, K.sep _ _ (K.ne eab)⟩

omit K in
theorem _root_.P24.Plan.tri_swap {Y : Config} {A : Faceted Y} {i a b : Label} (t : Tri A i a b) : Tri A i b a :=
  ⟨t.2.2.1.symm, t.2.1.symm, t.1.symm, by rw [show ({i, b, a} : Finset Label) = {i, a, b} by ext; simp; tauto]; exact t.2.2.2⟩

theorem outer {i a b : Label} (h : nx A i a b) :
    Quad.Eo (prod Y i a) + 1 / 256 + Quad.ta (prod Y i b) < tu K.hy i a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := K.dom h
  have t := K.nx_tri h
  have s := K.sup _ _ _ (tri_swap t)
  rw [prod_comm Y b a] at s
  rw [K.nx_angle h]
  exact Quad.outer h1 h2 h3 h4 h5 h6 (K.weak _ _ _ t) s (corner_cos A K.hy K.cap K.sep t)

theorem outer' {i a b : Label} (h : nx A i a b) :
    Quad.Eo (prod Y i b) + 1 / 256 + Quad.ta (prod Y i a) < tu K.hy i a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := K.dom h
  have t := K.nx_tri h
  have c := corner_cos A K.hy K.cap K.sep (tri_swap t)
  rw [prod_comm Y b a] at c
  rw [K.nx_angle h, Quad.angle_swap]
  exact Quad.outer h3 h4 h1 h2 h5 h6 (K.weak _ _ _ t).symm (K.sup _ _ _ t) c

theorem inner {i a b : Label} (h : nx A i a b) :
    -Quad.ta (prod Y i a) - Quad.ta (prod Y i b) < tu K.hy i a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := K.dom h
  have t := K.nx_tri h
  have s := K.sup _ _ _ (tri_swap t)
  rw [prod_comm Y b a] at s
  rw [K.nx_angle h]
  exact Quad.inner h1 h2 h3 h4 h5 h6 (K.weak _ _ _ t) s (K.sup _ _ _ t) (corner_cos A K.hy K.cap K.sep t)

theorem inner_arc {i a b : Label} (ea : A.tab i a = true) (eb : A.tab i b = true) (ab : a ≠ b) :
    -Quad.ta (prod Y i a) - Quad.ta (prod Y i b) < tu K.hy i a b := by
  obtain ⟨c, hc, -⟩ := K.nx_ex ea
  by_cases cb : c = b
  · exact cb ▸ K.inner hc
  obtain ⟨d, hd, -⟩ := K.px_ex eb
  have s := K.split_first hc eb ab cb
  have l := K.nx_last hd (K.nx_e hc).2.2 (Ne.symm cb)
  have x := K.inner hc
  have y := K.inner hd
  have tc := Quad.ta_neg (K.low _ _ (K.nx_e hc).2.2)
  have td := Quad.ta_neg (K.low _ _ (K.nx_e hd).1)
  linarith

/-- An arc of at least three faces. -/
theorem arc {i a b s t : Label} (hs : nx A i a s) (ht : nx A i t b) (ab : a ≠ b) (sb : s ≠ b) (st : s ≠ t) :
    Quad.Eo (prod Y i a) + Quad.Eo (prod Y i b) + 1 / 128 < tu K.hy i a b := by
  have eb := (K.nx_e ht).2.2
  have es := (K.nx_e hs).2.2
  rw [K.split_first hs eb ab sb, K.split_last ht es sb st.symm]
  have := K.outer hs
  have := K.outer' ht
  have := K.inner_arc es (K.nx_e ht).1 st
  linarith

/-- the product at an arc of at least three faces and less than `π` -/
theorem arc_prod {i a b s t : Label} (hs : nx A i a s) (ht : nx A i t b) (ab : a ≠ b) (sb : s ≠ b) (st : s ≠ t)
    (h : tu K.hy i a b < Real.pi) : prod Y a b < prod Y i a + prod Y i b - 1 := by
  have ea := (K.nx_e hs).1
  have eb := (K.nx_e ht).2.2
  refine Quad.far (K.low _ _ ea) (K.sep _ _ (K.ne ea)) (K.low _ _ eb) (K.sep _ _ (K.ne eb)) ?_ h.le (tu_cos K.hy i a b)
  linarith [K.arc hs ht ab sb st]

end Known
end
end P24.Plan
