import P24.PlanSquare

/-! The least cycle of four vertices without diagonal and without centre does not exist (S22). -/

namespace P24.Plan
open Finset CaseGeometry Hull24
open scoped RealInnerProductSpace
noncomputable section
variable {Y : Config} {A : Faceted Y}

theorem flat (K : Known A) {i a b : Label} (ea : A.tab i a = true) (eb : A.tab i b = true)
    (h : tu K.hy i a b = Real.pi) : ∃ p q : ℝ, 0 < p ∧ 0 < q ∧ Y i = p • Y a + q • Y b := by
  obtain ⟨p1, q1⟩ := K.root_pos ea
  obtain ⟨p2, q2⟩ := K.root_pos eb
  have c := tu_cos K.hy i a b
  rw [h, Real.cos_pi, fac_mul i a b (q1 ▸ sq_nonneg _)] at c
  have w1 := K.low _ _ ea
  have w2 := K.low _ _ eb
  generalize Real.sqrt (1 - prod Y i a ^ 2) = s1 at *
  generalize Real.sqrt (1 - prod Y i b ^ 2) = s2 at *
  have w1' : 0 < prod Y i a := by linarith
  have w2' : 0 < prod Y i b := by linarith
  have M : 0 < s2 * prod Y i a + s1 * prod Y i b := by positivity
  have z : s2 • Y a + s1 • Y b - (s2 * prod Y i a + s1 * prod Y i b) • Y i = 0 := by
    rw [← norm_eq_zero, ← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq]
    have u (i : Label) : ⟪Y i, Y i⟫ = 1 := self_one (K.hy.2 i)
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, u,
      real_inner_comm (Y i) (Y a), real_inner_comm (Y i) (Y b), real_inner_comm (Y a) (Y b)]
    unfold prod at *
    rw [c]
    linear_combination (-(s2 ^ 2)) * q1 - (s1 ^ 2) * q2
  refine ⟨(s2 * prod Y i a + s1 * prod Y i b)⁻¹ * s2, (s2 * prod Y i a + s1 * prod Y i b)⁻¹ * s1, by positivity, by positivity, ?_⟩
  rw [mul_smul, mul_smul, ← smul_add, sub_eq_zero.mp z, smul_smul, inv_mul_cancel₀ M.ne', one_smul]

namespace Sq
variable {a b c d : Label}

theorem edge_pos (K : Known A) {i j : Label} (e : A.tab i j = true) : 0 < ⟪Y i, Y j⟫ := by
  have := K.low _ _ e; unfold prod at this; linarith

theorem cor_rev (Y : Config) (a b c : Label) : cor Y c b a = -cor Y a b c := side_reverse _ _ _

theorem straight (K : Known A) (q : Sq A a b c d) (h : cor Y a b c = 0) : tu K.hy b c a = Real.pi := by
  have h1 := (q.lt_iff K).not.mpr (by rw [h]; exact lt_irrefl _)
  have h2 := (((q.rev K).rot K).rot K |>.lt_iff K).not.mpr (by rw [cor_rev, h, neg_zero]; exact lt_irrefl _)
  have := tu_rev K.hy A K.cap q.bc (K.sym q.ab) q.ac.symm
  linarith

theorem not_flat (K : Known A) (q : Sq A a b c d) (ha : cor Y d a b = 0) (hb : cor Y a b c = 0) (hc : cor Y b c d = 0) : False := by
  obtain ⟨p1, q1, p1p, q1p, e1⟩ := flat K q.ab (K.sym q.da) ((((q.rot K).rot K).rot K).straight K ha)
  obtain ⟨p2, q2, p2p, q2p, e2⟩ := flat K q.bc (K.sym q.ab) (q.straight K hb)
  obtain ⟨p3, q3, p3p, q3p, e3⟩ := flat K q.cd (K.sym q.bc) ((q.rot K).straight K hc)
  have h : (1 - (p2 * q3 + q2 * p1)) • Y b = (p2 * p3 + q2 * q1) • Y d := by
    rw [sub_smul, one_smul]
    nth_rw 1 [e2]
    rw [e1, e3]
    module
  have := (unit_ne K (edge_pos K q.ab) (edge_pos K (K.sym q.da)) q.bd h).2
  have : 0 < p2 * p3 + q2 * q1 := by positivity
  linarith

/-- One of the two orientations has at most one reflex corner. -/
theorem orient (K : Known A) (q : Sq A a b c d) : Good Y a b c d ∨ Good Y a d c b := by
  by_contra! h
  have g1 := mt (q.two_good K) h.1
  have g2 := mt ((q.rev K).two_good K) h.2
  rw [cor_rev Y d a b, cor_rev Y c d a, cor_rev Y b c d, cor_rev Y a b c] at g2
  simp only [Left.neg_pos_iff] at g2
  push Not at g1 g2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := g1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := g2
  have r := relation4 Y a b c d
  have nf := q.not_flat K
  have ea := edge_pos K q.ab
  have ed := edge_pos K (K.sym q.da)
  have ea' := edge_pos K (K.sym q.ab)
  have ec' := edge_pos K q.bc
  have u (i : Label) : 0 < ⟪Y i, Y i⟫ := by rw [self_one (K.hy.2 i)]; norm_num
  generalize cor Y d a b = x0 at *
  generalize cor Y a b c = x1 at *
  generalize cor Y b c d = x2 at *
  generalize cor Y c d a = x3 at *
  -- three corners cannot be nonzero, so two vanish; then all vanish
  have z02 : x0 = 0 → x2 = 0 → False := fun h0 h2 => by
    rw [h0, h2, zero_smul, zero_smul, add_zero] at r
    have := unit_ne K ea ed q.bd (s := x3) (t := -x1) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left r.symm)
    exact nf h0 (by linarith [this.2]) h2
  have z13 : x1 = 0 → x3 = 0 → False := fun h1 h3 => by
    rw [h1, h3, zero_smul, zero_smul, add_zero] at r
    have := unit_ne K ea' ec' q.ac (s := x2) (t := -x0) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left r)
    exact nf (by linarith [this.2]) h1 this.1
  have z01 : x0 = 0 → x1 = 0 → False := fun h0 h1 => by
    rw [h0, h1, zero_smul, zero_smul, add_zero, add_zero] at r
    exact z02 h0 (unit_ne K (u a) ea (K.ne q.ab) r).1
  have z03 : x0 = 0 → x3 = 0 → False := fun h0 h3 => by
    rw [h0, h3, zero_smul, zero_smul, add_zero, zero_add] at r
    exact z02 h0 (unit_ne K (u a) ed (K.ne (K.sym q.da)) r).1
  have z12 : x1 = 0 → x2 = 0 → False := fun h1 h2 => by
    rw [h1, h2, zero_smul, zero_smul, add_zero, zero_add] at r
    exact z02 (unit_ne K (p := b) ec' (u b) (K.ne q.bc).symm r).1 h2
  have z23 : x2 = 0 → x3 = 0 → False := fun h2 h3 => by
    rw [h2, h3, zero_smul, zero_smul, zero_add, zero_add] at r
    exact z02 (unit_ne K (p := c) (u c) (edge_pos K q.cd) (K.ne q.cd) r).1 h2
  rcases lt_trichotomy x0 0 with p0 | p0 | p0 <;> rcases lt_trichotomy x1 0 with p1 | p1 | p1 <;>
    rcases lt_trichotomy x2 0 with p2 | p2 | p2 <;> rcases lt_trichotomy x3 0 with p3 | p3 | p3 <;> first
    | exact z01 p0 p1 | exact z02 p0 p2 | exact z03 p0 p3 | exact z12 p1 p2 | exact z13 p1 p3 | exact z23 p2 p3
    | linarith [a1 p0] | linarith [a2 p1] | linarith [a3 p2] | linarith [a4 p3] | linarith [a5 p0] | linarith [a6 p1]
    | linarith [b1 p0] | linarith [b2 p3] | linarith [b3 p2] | linarith [b4 p1] | linarith [b5 p0] | linarith [b6 p3]

/-- the sum of the left angles -/
def sumL (K : Known A) (a b c d : Label) : ℝ := tu K.hy a b d + tu K.hy b c a + tu K.hy c d b + tu K.hy d a c
theorem sumL_rot (K : Known A) (a b c d : Label) : sumL K b c d a = sumL K a b c d := by unfold sumL; ring

/-- no vertex has exactly these four neighbours -/
def Bad (A : Faceted Y) (t : Label × Label × Label × Label) : Prop :=
  Sq A t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ Good Y t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ ∀ v, hood A.tab v ≠ {t.1, t.2.1, t.2.2.1, t.2.2.2}

def Least (K : Known A) (a b c d : Label) : Prop :=
  Bad A (a, b, c, d) ∧ ∀ t, Bad A t → sumL K a b c d ≤ sumL K t.1 t.2.1 t.2.2.1 t.2.2.2

theorem set_rot (a b c d : Label) : ({b, c, d, a} : Finset Label) = {a, b, c, d} := by ext; simp; tauto

theorem least_rot {K : Known A} (h : Least K a b c d) : Least K b c d a :=
  ⟨⟨h.1.1.rot K, good_rot h.1.2.1, fun v => set_rot a b c d ▸ h.1.2.2 v⟩, fun t ht => sumL_rot K a b c d ▸ h.2 t ht⟩

/-- In the least counterexample no corner has exactly two faces on the left side. -/
theorem no_two {K : Known A} (m : Mesh A.tab) (h : Least K a b c d) {z : Label} (h1 : nx A b c z) (h2 : nx A b z a) : False := by
  obtain ⟨⟨q, g, cen⟩, low⟩ := h
  have ec := K.nx_e h1
  have ea := K.nx_e h2
  have zd : z ≠ d := fun e => by have := ec.2.2; rw [e, q.nbd] at this; cases this
  by_cases zd' : A.tab z d = true
  · exact cen z (K.closed_link m ea.2.1 (K.sym ec.2.2) (K.sym ec.2.1) zd' q.ab q.bc q.cd q.da q.ac q.bd)
  have q' : Sq A a z c d := ⟨K.sym ea.2.1, K.sym ec.2.1, q.cd, q.da, q.ac, zd, q.nac, Bool.eq_false_iff.mpr zd'⟩
  have bd := q.bd
  -- the new angles
  have s1 := K.split_first h1 (K.sym q.ab) q.ac.symm (K.ne ea.2.1)
  have r1 : nx A a b z := K.nx_rot (K.nx_rot h2)
  have s2 := K.split_first r1 (K.sym q.da) q.bd zd
  have r2 : nx A c z b := K.nx_rot h1
  have s3 := K.split_last r2 q.cd q.bd.symm zd
  have r3 : nx A z a b := K.nx_rot h2
  have r4 : nx A z b c := K.nx_rot r2
  have s4 := K.split_first r3 (K.sym ec.2.1) q.ac (K.ne q.bc)
  have s5 := tu_rev K.hy A K.cap ea.2.1 (K.sym ec.2.1) q.ac
  have x1 := K.excess h1
  have x2 := K.excess h2
  have p1 := (tu_pos K.hy A K.cap (K.nx_e r1).1 (K.nx_e r1).2.2 r1.1.2.1).1
  have p2 := (tu_pos K.hy A K.cap (K.nx_e r2).1 (K.nx_e r2).2.2 r2.1.2.1).1
  have lt : sumL K a z c d < sumL K a b c d := by unfold sumL; linarith
  have ga : 0 < cor Y d a b → 0 < cor Y d a z := fun h => by
    have i1 := (((q.rot K).rot K).rot K).lt_iff K
    have i2 := (((q'.rot K).rot K).rot K).lt_iff K
    rw [← i2]; rw [← i1] at h; linarith
  have gc : 0 < cor Y b c d → 0 < cor Y z c d := fun h => by
    have i1 := (q.rot K).lt_iff K
    have i2 := (q'.rot K).lt_iff K
    rw [← i2]; rw [← i1] at h; linarith
  have g' : Good Y a z c d := by
    apply q'.two_good K
    rcases g with g | g | g | g
    · exact .inr (.inr (.inl ⟨gc g.2.1, g.2.2⟩))
    · exact .inr (.inr (.inl ⟨gc g.2.1, g.2.2⟩))
    · exact .inr (.inr (.inr (.inl ⟨g.2.2, ga g.1⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨ga g.1, gc g.2.2⟩))))
  have : ∃ v, hood A.tab v = {a, z, c, d} := by
    by_contra! no
    exact absurd (low (a, z, c, d) ⟨q', g', no⟩) (not_le.mpr lt)
  obtain ⟨v, hv⟩ := this
  have mem {p q : Label} : q ∈ hood A.tab p ↔ A.tab p q = true :=
    ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩
  have va : A.tab v a = true := mem.mp (by rw [hv]; simp)
  have vz : A.tab v z = true := mem.mp (by rw [hv]; simp)
  have vc : A.tab v c = true := mem.mp (by rw [hv]; simp)
  have vd : A.tab v d = true := mem.mp (by rw [hv]; simp)
  have bv : b ≠ v := fun e => by rw [← e, q.nbd] at vd; cases vd
  have hz := K.closed_link m ea.2.1 (K.sym ec.2.2) (K.sym ec.2.1) (K.sym vz) q.ab q.bc (K.sym vc) va q.ac bv
  have dv : deg A.tab v = 4 := by
    unfold deg; rw [hv]; exact four_card (K.ne q'.ab) q.ac (K.ne (K.sym q.da)) (K.ne q'.bc) zd (K.ne q.cd)
  have dz : deg A.tab z = 4 := by
    unfold deg; rw [hz]; exact four_card (K.ne q.ab) q.ac (K.ne (K.sym va)) (K.ne q.bc) bv (K.ne (K.sym vc))
  exact K.twin v z vz dv dz

/-- Corners of the least counterexample. -/
theorem corner {K : Known A} (m : Mesh A.tab) (h : Least K a b c d) (g : 0 < cor Y a b c) :
    prod Y a c < prod Y a b + prod Y b c - 1 := by
  have q := h.1.1
  obtain ⟨s, hs, -⟩ := K.nx_ex q.bc
  obtain ⟨t, ht, -⟩ := K.px_ex (K.sym q.ab)
  have sa : s ≠ a := fun e => by have := K.sym (K.nx_e hs).2.1; rw [e, q.nac] at this; cases this
  have st : s ≠ t := fun e => no_two m h hs (e ▸ ht)
  have := K.arc_prod hs ht q.ac.symm sa st ((q.lt_iff K).mpr g)
  rw [prod_comm Y c a, prod_comm Y b a] at this
  linarith

/-- The case with the corners `b`, `c`, `d` less than `π`. -/
theorem wide {K : Known A} (m : Mesh A.tab) (h : Least K a b c d) (hb : 0 < cor Y a b c) (hc : 0 < cor Y b c d)
    (hd : 0 < cor Y c d a) : False := by
  have q := h.1.1
  have cb := corner m h hb
  have cc := corner m (least_rot h) hc
  have cd := corner m (least_rot (least_rot h)) hd
  have u (i : Label) : ⟪Y i, Y i⟫ = 1 := self_one (K.hy.2 i)
  have w1 := K.sep _ _ (K.ne q.ab)
  have w2 := K.sep _ _ (K.ne q.bc)
  have w3 := K.sep _ _ (K.ne q.cd)
  have w4 := K.sep _ _ (K.ne q.da)
  have l1 := K.low _ _ q.ab
  have l2 := K.low _ _ q.bc
  have l3 := K.low _ _ q.cd
  have l4 := K.low _ _ q.da
  rw [prod_comm Y c a] at cd
  by_cases ha : 0 < cor Y d a b
  · have ca := corner m (least_rot (least_rot (least_rot h))) ha
    rw [prod_comm Y d b] at ca
    have n : 0 ≤ ⟪Y a + Y c - Y b - Y d, Y a + Y c - Y b - Y d⟫ := real_inner_self_nonneg
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, u, real_inner_comm (Y a) (Y b),
      real_inner_comm (Y a) (Y c), real_inner_comm (Y a) (Y d), real_inner_comm (Y b) (Y c), real_inner_comm (Y b) (Y d),
      real_inner_comm (Y c) (Y d)] at n
    rw [prod_comm Y d a] at *
    unfold prod at *
    linarith
  · have r := relation4 Y a b c d
    rw [not_lt] at ha
    have g1 := congrArg (fun x => ⟪Y a, x⟫) r
    have g2 := congrArg (fun x => ⟪Y c, x⟫) r
    simp only [inner_add_right, real_inner_smul_right, u] at g1 g2
    rw [real_inner_comm (Y a) (Y c), real_inner_comm (Y b) (Y c)] at g2
    rw [prod_comm Y d a] at *
    change _ * 1 + _ * prod Y a c = _ * prod Y a b + _ * prod Y a d at g1
    change _ * prod Y a c + _ * 1 = _ * prod Y b c + _ * prod Y c d at g2
    generalize cor Y d a b = x0 at *
    generalize cor Y a b c = x1 at *
    generalize cor Y b c d = x2 at *
    generalize cor Y c d a = x3 at *
    generalize prod Y a c = y at *
    generalize prod Y a b = v1 at *
    generalize prod Y b c = v2 at *
    generalize prod Y c d = v3 at *
    generalize prod Y a d = v4 at *
    have e1 : 0 < x3 * v2 := mul_pos hd (by linarith)
    have e2 : 0 < x1 * v3 := mul_pos hb (by linarith)
    have y0 : 0 < y := by
      by_contra! n
      have := mul_nonpos_of_nonneg_of_nonpos hc.le n
      linarith
    have y1 : y < 1 := by linarith
    -- `x2 ≤ x3 + x1 - x0`, multiplied by `y`
    have t1 : x3 * v1 ≤ x3 := by nlinarith
    have t2 : x1 * v4 ≤ x1 := by nlinarith
    have t3 : -x0 * y ≤ -x0 := by nlinarith
    have t4 : x2 ≤ x3 + x1 - x0 := by linarith
    have t5 : x2 * y ≤ (x3 + x1 - x0) * y := mul_le_mul_of_nonneg_right t4 y0.le
    have t6 : x3 * y < x3 * v2 := mul_lt_mul_of_pos_left (by linarith) hd
    have t7 : x1 * y < x1 * v3 := mul_lt_mul_of_pos_left (by linarith) hb
    nlinarith

theorem no_least {K : Known A} (m : Mesh A.tab) (h : Least K a b c d) : False := by
  have h1 := least_rot h
  have h2 := least_rot h1
  have h3 := least_rot h2
  rcases h.1.2.1 with g | g | g | g
  · exact wide m h g.1 g.2.1 g.2.2
  · exact wide m h1 g.2.1 g.2.2 g.1
  · exact wide m h2 g.2.2 g.1 g.2.1
  · exact wide m h3 g.1 g.2.1 g.2.2

/-- A cycle of four vertices without diagonal has a centre. -/
theorem centre (K : Known A) (m : Mesh A.tab) (q : Sq A a b c d) : ∃ v, hood A.tab v = {a, b, c, d} := by
  classical
  by_contra! no
  have ex : ∃ t, Bad A t := by
    rcases q.orient K with g | g
    · exact ⟨(a, b, c, d), q, g, no⟩
    · refine ⟨(a, d, c, b), q.rev K, g, fun v hv => no v (hv.trans ?_)⟩
      ext; simp; tauto
  obtain ⟨t, ht⟩ := ex
  obtain ⟨⟨a, b, c, d⟩, ht, low⟩ := exists_min_image (univ.filter (Bad A))
    (fun t => sumL K t.1 t.2.1 t.2.2.1 t.2.2.2) ⟨t, mem_filter.mpr ⟨mem_univ _, ht⟩⟩
  exact no_least m (⟨(mem_filter.mp ht).2, fun t h => low t (mem_filter.mpr ⟨mem_univ _, h⟩)⟩ : Least K a b c d)

end Sq
end
end P24.Plan
