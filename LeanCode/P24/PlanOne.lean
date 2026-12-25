import P24.PlanOneFace
import P24.PlanAdm

/-! S24 for a pair with exactly one common neighbour. -/

namespace P24.Plan
open Finset CaseGeometry Hull24
open scoped RealInnerProductSpace
noncomputable section
variable {Y : Config} {A : Faceted Y}

namespace Known
variable (K : Known A)
include K

theorem cor_ok {i a b : Label} (h : nx A i a b) : -(1 / 2) ≤ Quad.co (prod Y i a) (prod Y i b) (prod Y a b) ∧
    -(1 / 2) ≤ Quad.co (prod Y i b) (prod Y i a) (prod Y a b) := by
  have t := K.nx_tri h
  have c := corner_cos A K.hy K.cap K.sep (tri_swap t)
  rw [prod_comm Y b a] at c
  exact ⟨corner_cos A K.hy K.cap K.sep t, c⟩

theorem sup2 {i a b : Label} (h : nx A i a b) : Supported (prod Y a b) (prod Y i a) (prod Y i b) ∧
    Supported (prod Y a b) (prod Y i b) (prod Y i a) := by
  have t := K.nx_tri h
  have s := K.sup _ _ _ (tri_swap t)
  rw [prod_comm Y b a] at s
  exact ⟨s, K.sup _ _ _ t⟩

/-- the sides of a face with a weak spoke -/
theorem weak3 {i a b : Label} (h : nx A i a b) (w : prod Y i a < 0.54) : 0.54 ≤ prod Y i b ∧ 0.54 ≤ prod Y a b := by
  refine ⟨(K.weak _ _ _ (K.nx_tri h)).resolve_left (not_le.mpr w), ?_⟩
  have := K.weak _ _ _ (K.nx_tri (K.nx_rot h))
  rw [prod_comm Y a i] at this
  exact this.resolve_right (not_le.mpr w)
theorem weak3' {i a b : Label} (h : nx A i a b) (w : prod Y i b < 0.54) : 0.54 ≤ prod Y i a ∧ 0.54 ≤ prod Y a b := by
  refine ⟨(K.weak _ _ _ (K.nx_tri h)).resolve_right (not_le.mpr w), ?_⟩
  have := K.weak _ _ _ (K.nx_tri (K.nx_rot (K.nx_rot h)))
  rw [prod_comm Y b i, prod_comm Y b a] at this
  exact this.resolve_left (not_le.mpr w)

/-- face with an outer spoke `a` and a strong inner spoke `b` -/
theorem one_out {i a b : Label} (h : nx A i a b) (sb : 0.54 ≤ prod Y i b) :
    One.Eo (prod Y i a) + One.ts (prod Y i b) < tu K.hy i a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := K.dom h
  rw [K.nx_angle h]
  by_cases sa : 0.54 ≤ prod Y i a
  · exact One.A' sa h2 sb h4 h5 h6 (K.sup2 h).1 (K.cor_ok h).1
  · exact One.C' h1 (not_le.mp sa) sb h4 (K.weak3 h (not_le.mp sa)).2 h6 (K.sup2 h).1 (K.cor_ok h).1
theorem one_out' {i a b : Label} (h : nx A i a b) (sa : 0.54 ≤ prod Y i a) :
    One.Eo (prod Y i b) + One.ts (prod Y i a) < tu K.hy i a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := K.dom h
  rw [K.nx_angle h, Quad.angle_swap]
  by_cases sb : 0.54 ≤ prod Y i b
  · exact One.A' sb h4 sa h2 h5 h6 (K.sup2 h).2 (K.cor_ok h).2
  · exact One.C' h3 (not_le.mp sb) sa h2 (K.weak3' h (not_le.mp sb)).2 h6 (K.sup2 h).2 (K.cor_ok h).2

theorem str {i a : Label} (e : A.tab i a = true) (s : 0.54 ≤ prod Y i a) :
    One.ts (prod Y i a) ≤ 0 ∧ -0.51 ≤ One.ts (prod Y i a) := One.ts_range s (K.sep _ _ (K.ne e))

theorem ta_low {t : ℝ} (h0 : 0.54 ≤ t) (h1 : t < 0.811) : -0.38 ≤ Quad.ta t := by
  unfold Quad.ta; rw [if_pos h0]
  simp only [Quad.tS, ev_cons, ev_nil]; push_cast; norm_num; linarith
theorem Eq_low {t : ℝ} (h1 : t < 0.54) : 0.94 ≤ Quad.Eo t := by rw [Quad.Eo_eq]; norm_num; linarith

/-- a face at a strong spoke -/
theorem one_side {i a b : Label} (h : nx A i a b) (sa : 0.54 ≤ prod Y i a) : -One.ts (prod Y i a) < tu K.hy i a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := K.dom h
  have ra := K.str (K.nx_e h).1 sa
  by_cases sb : 0.54 ≤ prod Y i b
  · have := One.B' sa h2 sb h4 h5 h6 (K.sup2 h).1 (K.cor_ok h).1
    rw [K.nx_angle h]
    linarith [(K.str (K.nx_e h).2.2 sb).1]
  · have := K.outer' h
    linarith [ta_low K sa h2, Eq_low K (not_le.mp sb)]
theorem one_side' {i a b : Label} (h : nx A i a b) (sb : 0.54 ≤ prod Y i b) : -One.ts (prod Y i b) < tu K.hy i a b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := K.dom h
  have rb := K.str (K.nx_e h).2.2 sb
  by_cases sa : 0.54 ≤ prod Y i a
  · have := One.B' sa h2 sb h4 h5 h6 (K.sup2 h).1 (K.cor_ok h).1
    rw [K.nx_angle h]
    linarith [(K.str (K.nx_e h).1 sa).1]
  · have := K.outer h
    linarith [ta_low K sb h4, Eq_low K (not_le.mp sa)]

/-- any arc between two strong spokes -/
theorem one_mid {i a b : Label} (ea : A.tab i a = true) (eb : A.tab i b = true) (ab : a ≠ b) (sa : 0.54 ≤ prod Y i a)
    (sb : 0.54 ≤ prod Y i b) : -One.ts (prod Y i a) - One.ts (prod Y i b) < tu K.hy i a b := by
  obtain ⟨c, hc, -⟩ := K.nx_ex ea
  by_cases cb : c = b
  · subst cb
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := K.dom hc
    rw [K.nx_angle hc]
    exact One.B' sa h2 sb h4 h5 h6 (K.sup2 hc).1 (K.cor_ok hc).1
  obtain ⟨d, hd, -⟩ := K.px_ex eb
  have s := K.split_first hc eb ab cb
  have l := K.nx_last hd (K.nx_e hc).2.2 (Ne.symm cb)
  linarith [K.one_side hc sa, K.one_side' hd sb]

/-- two faces at a weak spoke `x` -/
theorem two_link {i a x y : Label} (h : nx A i a x) (h' : nx A i x y) (ay : a ≠ y) (w : prod Y i x < 0.54) :
    One.Eo (prod Y i a) - One.ts (prod Y i y) < tu K.hy i a x + tu K.hy i x y ∧
    One.Eo (prod Y i y) - One.ts (prod Y i a) < tu K.hy i a x + tu K.hy i x y := by
  obtain ⟨sa, sax⟩ := K.weak3' h w
  obtain ⟨sy, sxy⟩ := K.weak3 h' w
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := K.dom h
  obtain ⟨-, -, g3, g4, g5, g6⟩ := K.dom h'
  have t := tri_swap (K.nx_tri h)
  have t' := K.nx_tri h'
  have hg := hinges A K.hy K.cap ay t t'
  have ch := hinge_chord (by linarith) (by linarith) (by rw [prod_comm Y x a]; linarith) (by linarith) (by linarith)
    (?_ : 0 < gram3 (prod Y i x) (prod Y i a) (prod Y x a)) (?_ : 0 < gram3 (prod Y i x) (prod Y i y) (prod Y x y)) hg
  · have p := mul_nonneg One.mu_pos.le ch
    rw [prod_comm Y x a] at p
    have a1 := One.H' h3 w sa h2 sax h6 (K.sup2 h).2 (K.cor_ok h).2
    have a2 := One.G' h3 w sa h2 sax h6 (K.sup2 h).2 (K.cor_ok h).2
    have b1 := One.H' h3 w sy g4 sxy g6 (K.sup2 h').1 (K.cor_ok h').1
    have b2 := One.G' h3 w sy g4 sxy g6 (K.sup2 h').1 (K.cor_ok h').1
    rw [Quad.angle_swap, ← K.nx_angle h] at a1 a2
    rw [← K.nx_angle h'] at b1 b2
    unfold One.hin at a1 a2 b1 b2
    constructor <;> linarith
  · have := (K.sup2 h).2.1; rw [prod_comm Y x a]; unfold gram3 at *; linarith
  · have := (K.sup2 h').1.1; unfold gram3 at *; linarith

theorem no_back {i a b : Label} (h : nx A i a b) (h' : nx A i b a) : False := by
  have := tu_rev K.hy A K.cap (K.nx_e h).1 (K.nx_e h).2.2 h.1.2.1
  linarith [K.nx_lt h, K.nx_lt h']

/-- An arc of at least three faces, with the bounds for the product `.486`. -/
theorem one_arc {i a b s t : Label} (hs : nx A i a s) (ht : nx A i t b) (ab : a ≠ b) (sb : s ≠ b) (st : s ≠ t) :
    One.Eo (prod Y i a) + One.Eo (prod Y i b) < tu K.hy i a b := by
  have eb := (K.nx_e ht).2.2
  have et := (K.nx_e ht).1
  have es := (K.nx_e hs).2.2
  -- the end of the arc after a strong spoke `p`
  have last {p : Label} (ep : A.tab i p = true) (sp : 0.54 ≤ prod Y i p) (pb : p ≠ b) (pt : p ≠ t) :
      One.Eo (prod Y i b) - One.ts (prod Y i p) < tu K.hy i p b := by
    by_cases wt : 0.54 ≤ prod Y i t
    · rw [K.split_last ht ep pb pt.symm]
      linarith [K.one_mid ep et pt sp wt, K.one_out' ht wt]
    · obtain ⟨t', ht', -⟩ := K.px_ex et
      have st' := (K.weak3' ht' (not_le.mp wt)).1
      have tb : t' ≠ b := fun e => K.no_back ht (e ▸ ht')
      have l := (K.two_link ht' ht tb (not_le.mp wt)).2
      have et' := (K.nx_e ht').1
      by_cases q : t' = p
      · subst q
        rw [K.split_last ht ep pb pt.symm]; exact l
      · rw [K.split_last ht ep pb pt.symm, K.split_last ht' ep pt q]
        linarith [K.one_mid ep et' (Ne.symm q) sp st', (K.str et' st').1]
  by_cases ws : 0.54 ≤ prod Y i s
  · rw [K.split_first hs eb ab sb]
    linarith [K.one_out hs ws, last es ws sb st]
  · obtain ⟨s', hs', -⟩ := K.nx_ex es
    have ss := (K.weak3 hs' (not_le.mp ws)).1
    have es' := (K.nx_e hs').2.2
    have as' : a ≠ s' := fun e => K.no_back hs (e ▸ hs')
    have sb' : s' ≠ b := fun e => st (K.px_uniq (e ▸ hs') ht)
    have l := (K.two_link hs hs' as' (not_le.mp ws)).1
    have r := (K.str es' ss).1
    rw [K.split_first hs eb ab sb, K.split_first hs' eb sb sb']
    by_cases q : s' = t
    · subst q
      linarith [K.one_out' ht ss]
    · linarith [last es' ss sb' q]
end Known

/-- S24(b) for a pair with exactly one common neighbour. -/
theorem one_pair (K : Known A) {i j : Label} (ij : i ≠ j) (n : A.tab i j = false) (c : (com A.tab i j).card = 1) :
    -0.662 ≤ prod Y i j ∧ prod Y i j < 0.486 := by
  obtain ⟨p, hp⟩ := card_eq_one.mp c
  have mem {x : Label} : x ∈ com A.tab i j ↔ A.tab i x = true ∧ A.tab j x = true := by
    unfold com hood; simp only [mem_inter, mem_filter, mem_univ, true_and]
  have uniq {x : Label} (h : A.tab i x = true) (h' : A.tab j x = true) : x = p := by
    have := mem.mpr ⟨h, h'⟩; rw [hp] at this; exact mem_singleton.mp this
  obtain ⟨e1, e2⟩ := mem.mp (hp ▸ mem_singleton_self p)
  have ei := K.sym e1
  have ej := K.sym e2
  have n' : A.tab j i = false := by rw [← n]; exact A.mask_sym ..
  -- both arcs have at least three faces
  have arc {a b : Label} (ab : a ≠ b) (ea : A.tab p a = true) (eb : A.tab p b = true) (n : A.tab a b = false)
      (u : ∀ x, A.tab a x = true → A.tab b x = true → x = p) :
      One.Eo (prod Y p a) + One.Eo (prod Y p b) < tu K.hy p a b := by
    obtain ⟨s, hs, -⟩ := K.nx_ex ea
    obtain ⟨t, ht, -⟩ := K.px_ex eb
    have sb : s ≠ b := fun e => by have := (K.nx_e hs).2.1; rw [e, n] at this; cases this
    refine K.one_arc hs ht ab sb fun e => ?_
    subst e
    exact (K.ne (K.nx_e hs).2.2) (u s (K.nx_e hs).2.1 (K.sym (K.nx_e ht).2.1)).symm
  have a1 := arc ij ei ej n fun x h h' => uniq h h'
  have a2 := arc ij.symm ej ei n' fun x h h' => uniq h' h
  have rev := tu_rev K.hy A K.cap ei ej ij
  have w1 := K.low _ _ ei
  have w2 := K.low _ _ ej
  have w1' := K.sep _ _ (K.ne ei)
  have w2' := K.sep _ _ (K.ne ej)
  constructor
  · have e := tu_cos K.hy p i j
    have f0 : 0 ≤ fac Y p i j := Real.sqrt_nonneg _
    have f1 : fac Y p i j ≤ 1 - prod Y p i * prod Y p j := by
      unfold fac
      rw [Real.sqrt_le_left (by nlinarith)]
      nlinarith [sq_nonneg (prod Y p i - prod Y p j)]
    have := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (tu K.hy p i j)) f0
    nlinarith
  · rcases le_total (tu K.hy p i j) Real.pi with h | h
    · exact One.small w1 w1' w2 w2' a1 h (tu_cos K.hy p i j)
    · rw [prod_comm Y i j]
      exact One.small w2 w2' w1 w1' a2 (by linarith) (tu_cos K.hy p j i)

theorem s24_one (h09 : S09) (h10 : S10) (h11 : S11) (h12 : S12) (h15 : S15) (h16 : S16) (h17 : S17) (h21 : S21) :
    ∀ Y, Low Y → ∀ A : Faceted Y, ∀ i j, i ≠ j → A.tab i j = false → (com A.tab i j).card = 1 →
      -0.662 ≤ prod Y i j ∧ prod Y i j < 0.486 :=
  fun _ low A _ _ ij n c => one_pair (known h09 h10 h11 h12 h15 h16 h17 h21 low A) ij n c

end
end P24.Plan
