import P24.PlanAdm
import P24.GoodFin

/-! The angle at a labelled point between two neighbours that are not successive has cosine at most `.15`, and the angle
between the relative neighbours 4 and 5 has cosine at least `-.905`. -/

namespace P24.Area
open Finset CaseGeometry Hull24 P24.Term P24.Good P24.Plan
open scoped RealInnerProductSpace
noncomputable section

/-- the bound for the cosine of a face with two sides at least `.57` -/
theorem cos_side {u v w : ℝ} (u0 : 0.57 ≤ u) (u1 : u < 0.811) (v0 : 0.57 ≤ v) (v1 : v < 0.811) (w1 : w < 0.811) :
    (w - u * v) / Real.sqrt ((1 - u ^ 2) * (1 - v ^ 2)) ≤ 0.758 := by
  have a : 0 < 1 - u ^ 2 := by nlinarith
  have b : 0 < 1 - v ^ 2 := by nlinarith
  rcases le_total (w - u * v) 0 with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg h (Real.sqrt_nonneg _)).trans (by norm_num)
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos a b)), show (0.758:ℝ) = Real.sqrt (0.758 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_mul (by norm_num)]
  apply Real.le_sqrt_of_sq_le
  have m1 : u * v ≤ 0.657721 := by nlinarith
  have key : (0.811 - u * v) ^ 2 ≤ 0.758 ^ 2 * ((1 - u ^ 2) * (1 - v ^ 2)) := by
    have q := mul_nonneg (sub_nonneg.mpr v0) (sub_nonneg.mpr v1.le)
    have h1 : 0 ≤ 0.758 ^ 2 * ((1 - 0.57 ^ 2) * (1 - v ^ 2)) - (0.811 - 0.57 * v) ^ 2 := by nlinarith
    have h2 : 0 ≤ 0.758 ^ 2 * ((1 - 0.811 ^ 2) * (1 - v ^ 2)) - (0.811 - 0.811 * v) ^ 2 := by nlinarith
    have p := mul_nonneg (sub_nonneg.mpr u0) (sub_nonneg.mpr u1.le)
    have t := mul_nonneg (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.758 ^ 2) b.le) (sq_nonneg v)) p
    have a1 := mul_nonneg (sub_nonneg.mpr u1.le) h1
    have a2 := mul_nonneg (sub_nonneg.mpr u0) h2
    linear_combination (a1 + a2) / 0.241 + t
  refine le_trans ?_ key
  have : 0 ≤ 0.811 - u * v := by linarith
  nlinarith

theorem fac_mean {Y : Config} {i a b : Label} (ha : 0 ≤ 1 - prod Y i a ^ 2) (hb : 0 ≤ 1 - prod Y i b ^ 2) :
    fac Y i a b ≤ (2 - prod Y i a ^ 2 - prod Y i b ^ 2) / 2 := by
  unfold fac
  refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
  nlinarith [sq_nonneg (prod Y i a ^ 2 - prod Y i b ^ 2)]

/-- least angle of a face with two sides at least `.57`, and of any face -/
def t0 : ℝ := Real.arccos 0.758
def t1 : ℝ := Real.arccos 0.9
theorem t0_cos : Real.cos t0 = 0.758 := Real.cos_arccos (by norm_num) (by norm_num)
theorem t1_cos : Real.cos t1 = 0.9 := Real.cos_arccos (by norm_num) (by norm_num)
theorem t01 : t0 ≤ 2 * t1 := by
  by_contra! h
  have c := Real.cos_lt_cos_of_nonneg_of_le_pi (mul_nonneg zero_le_two (Real.arccos_nonneg _)) (Real.arccos_le_pi _) h
  change Real.cos t0 < Real.cos (2 * t1) at c
  rw [Real.cos_two_mul, t1_cos, t0_cos] at c
  norm_num at c

section
variable {Y : Config} {A : Faceted Y} (K : Known A)
include K

theorem sector_any {i a b : Label} (h : nx A i a b) : t1 ≤ tu K.hy i a b := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := K.dom h
  rw [K.nx_angle h]
  exact Real.arccos_le_arccos (cos_top h1 h2 h3 h4 h6)

theorem sector_side {i a b : Label} (h : nx A i a b) (ha : 0.57 ≤ prod Y i a) (hb : 0.57 ≤ prod Y i b) : t0 ≤ tu K.hy i a b := by
  obtain ⟨-, h2, -, h4, -, h6⟩ := K.dom h
  rw [K.nx_angle h]
  exact Real.arccos_le_arccos (cos_side ha h2 hb h4 h6)

/-- The arc between two neighbours that are not adjacent. The products with all neighbours except `z` are at least `.57`. -/
theorem arc_two {i a b z : Label} (ea : A.tab i a = true) (eb : A.tab i b = true) (ab : a ≠ b) (no : A.tab a b = false)
    (ha : 0.57 ≤ prod Y i a) (hb : 0.57 ≤ prod Y i b) (oth : ∀ s, A.tab i s = true → s ≠ z → 0.57 ≤ prod Y i s)
    (hz : ¬(A.tab a z = true ∧ A.tab z b = true)) : 2 * t0 ≤ tu K.hy i a b := by
  obtain ⟨s, hs, -⟩ := K.nx_ex ea
  obtain ⟨t, ht, -⟩ := K.px_ex eb
  have es := K.nx_e hs
  have et := K.nx_e ht
  have sb : s ≠ b := by rintro rfl; rw [es.2.1] at no; cases no
  have ta : t ≠ a := by rintro rfl; rw [et.2.1] at no; cases no
  have split := K.split_first hs eb ab sb
  have la := sector_any K hs
  have lb := sector_any K ht
  have last := K.nx_last ht es.2.2 sb.symm
  by_cases sz : s = z
  · have tz : t ≠ z := by rintro rfl; exact hz ⟨sz ▸ es.2.1, et.2.1⟩
    have st : s ≠ t := fun e => tz (e ▸ sz)
    have split2 := K.split_last ht es.2.2 sb st.symm
    obtain ⟨c, hc, -⟩ := K.nx_ex es.2.2
    have l3 := sector_any K hc
    have l4 := K.nx_min hc et.1 st
    have l5 := sector_side K ht (oth t et.1 tz) hb
    linarith [t01]
  · have l5 := sector_side K hs ha (oth s es.2.2 sz)
    by_cases tz : t = z
    · have st : s ≠ t := fun e => sz (e ▸ tz)
      have split2 := K.split_last ht es.2.2 sb st.symm
      obtain ⟨c, hc, -⟩ := K.nx_ex es.2.2
      have l3 := sector_any K hc
      have l4 := K.nx_min hc et.1 st
      linarith [t01]
    · have l6 := sector_side K ht (oth t et.1 tz) hb
      linarith

theorem apart {i a b z : Label} (ea : A.tab i a = true) (eb : A.tab i b = true) (ab : a ≠ b) (no : A.tab a b = false)
    (ha : 0.57 ≤ prod Y i a) (hb : 0.57 ≤ prod Y i b) (oth : ∀ s, A.tab i s = true → s ≠ z → 0.57 ≤ prod Y i s)
    (hz : ¬(A.tab a z = true ∧ A.tab z b = true)) :
    prod Y a b - prod Y i a * prod Y i b ≤ 0.15 / 2 * (2 - prod Y i a ^ 2 - prod Y i b ^ 2) := by
  have l1 := arc_two K ea eb ab no ha hb oth hz
  have l2 := arc_two K eb ea ab.symm ((A.mask_sym ..).trans no) hb ha oth fun h => hz ⟨K.sym h.2, K.sym h.1⟩
  have r := tu_rev K.hy A K.cap ea eb ab
  have c : Real.cos (tu K.hy i a b) ≤ 0.15 := by
    have k : Real.cos (2 * t0) ≤ 0.15 := by rw [Real.cos_two_mul, t0_cos]; norm_num
    refine le_trans ?_ k
    have n : 0 ≤ 2 * t0 := mul_nonneg zero_le_two (Real.arccos_nonneg _)
    rcases le_total (tu K.hy i a b) Real.pi with h | h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi n h l1
    · rw [← Real.cos_two_pi_sub (tu K.hy i a b)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi n (by linarith) (by linarith)
  have e := tu_cos K.hy i a b
  have a1 := K.sep _ _ (K.ne ea)
  have b1 := K.sep _ _ (K.ne eb)
  have m := fac_mean (Y := Y) (i := i) (a := a) (b := b) (by nlinarith) (by nlinarith)
  have f0 : 0 ≤ fac Y i a b := Real.sqrt_nonneg _
  nlinarith

omit K in
theorem cos268 {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 2.68) : -0.905 ≤ Real.cos x := by
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  refine le_trans ?_ (Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h)
  have e : Real.cos 2.68 = -Real.cos (Real.pi - 2.68) := by rw [Real.cos_pi_sub, neg_neg]
  rw [e]
  have t := (Plan.taylor 2).1 (Real.pi - 2.68) (by linarith)
  norm_num [Plan.Cs, Plan.pw, Nat.factorial] at t
  have a : 0.4615 ≤ Real.pi - 2.68 := by linarith
  have b : Real.pi - 2.68 ≤ 0.4616 := by linarith
  have q : 0.4615 ^ 2 ≤ (Real.pi - 2.68) ^ 2 := pow_le_pow_left₀ (by norm_num) a 2
  have r : (Real.pi - 2.68) ^ 4 ≤ 0.4616 ^ 4 := pow_le_pow_left₀ (by linarith) b 4
  norm_num at q r t ⊢
  linarith

/-- the face at `a, b` or the two faces at the edge `i z` between them -/
theorem open_at {i a b : Label} (ea : A.tab i a = true) (eb : A.tab i b = true) (ab : a ≠ b) (c : -0.905 ≤ Real.cos (tu K.hy i a b)) :
    prod Y i a * prod Y i b - prod Y a b ≤ 0.905 / 2 * (2 - prod Y i a ^ 2 - prod Y i b ^ 2) := by
  have e := tu_cos K.hy i a b
  have a0 := K.low _ _ ea
  have b0 := K.low _ _ eb
  have a1 := K.sep _ _ (K.ne ea)
  have b1 := K.sep _ _ (K.ne eb)
  have m := fac_mean (Y := Y) (i := i) (a := a) (b := b) (by nlinarith) (by nlinarith)
  have f0 : 0 ≤ fac Y i a b := Real.sqrt_nonneg _
  nlinarith

/-- The two faces at the edge `i z` have angles with a sum below `2.68`. -/
theorem open_two {i a b z : Label} (ez : A.tab i z = true) (ea : A.tab i a = true) (eb : A.tab i b = true) (ab : a ≠ b)
    (only : ∀ s, A.tab i s = true → A.tab z s = true → s = a ∨ s = b)
    (h : angle (prod Y a z) (prod Y i a) (prod Y i z) + angle (prod Y b z) (prod Y i b) (prod Y i z) < 2.68) :
    prod Y i a * prod Y i b - prod Y a b ≤ 0.905 / 2 * (2 - prod Y i a ^ 2 - prod Y i b ^ 2) := by
  have p1 := Real.pi_gt_d4
  have go {a b : Label} (eb : A.tab i b = true) (ab : a ≠ b) (h1 : nx A i z b) (h2 : nx A i a z)
      (h : angle (prod Y a z) (prod Y i a) (prod Y i z) + angle (prod Y b z) (prod Y i b) (prod Y i z) < 2.68) :
      -0.905 ≤ Real.cos (tu K.hy i a b) := by
    have s := K.split_first h2 eb ab h1.1.2.1
    rw [K.nx_angle h2, K.nx_angle h1, Quad.angle_swap (prod Y z b), Plan.prod_comm Y z b] at s
    exact cos268 (tu_pos K.hy A K.cap (K.nx_e h2).1 eb ab).1.le (by rw [s]; exact h.le)
  obtain ⟨c, hc, -⟩ := K.nx_ex ez
  obtain ⟨d, hd, -⟩ := K.px_ex ez
  have e1 := K.nx_e hc
  have e2 := K.nx_e hd
  have cd : c ≠ d := by
    rintro rfl
    have r := tu_rev K.hy A K.cap ez e1.2.2 hc.1.2.1
    linarith [K.nx_lt hc, K.nx_lt hd]
  rcases only c e1.2.2 e1.2.1 with rfl | rfl <;> rcases only d e2.1 (K.sym e2.2.1) with rfl | rfl
  · exact (cd rfl).elim
  · have := open_at K eb ea ab.symm (go ea ab.symm hc hd (by linarith))
    rw [Plan.prod_comm Y c d]; linarith
  · exact open_at K ea eb ab (go eb ab hc hd h)
  · exact (cd rfl).elim

/-- The single face. -/
theorem open_one {i a b : Label} (t : Tri A i a b) :
    prod Y i a * prod Y i b - prod Y a b ≤ 0.905 / 2 * (2 - prod Y i a ^ 2 - prod Y i b ^ 2) := by
  have T := (tri_iff A K.fac _ _ _).mp t
  have c := corner_cos A K.hy K.cap K.sep t
  have ea : A.tab i a = true := T.2.2.2.1
  have eb : A.tab i b = true := K.sym T.2.2.2.2.2
  have a0 := K.low _ _ ea
  have b0 := K.low _ _ eb
  have a1 := K.sep _ _ (K.ne ea)
  have b1 := K.sep _ _ (K.ne eb)
  have u : 0 < 1 - prod Y i a ^ 2 := by nlinarith
  have v : 0 < 1 - prod Y i b ^ 2 := by nlinarith
  have m := fac_mean (Y := Y) (i := i) (a := a) (b := b) u.le v.le
  have f0 : 0 < fac Y i a b := Real.sqrt_pos.mpr (mul_pos u v)
  change -(1 / 2) ≤ _ / fac Y i a b at c
  rw [le_div_iff₀ f0] at c
  linarith
end

/-! ## Relative labels -/
def pairs : List (Label × Label) := [(4, 8), (4, 16), (5, 12), (5, 16), (8, 12)]
theorem pair_tab : ∀ p ∈ pairs, S p.1 = true ∧ S p.2 = true ∧ p.1 ≠ p.2 ∧ (∀ x, E x (mu (iv p.1) p.2) = false) ∧
    ∀ x y, ¬(E x (mu (iv p.1) 1) = true ∧ E y (mu (iv 1) p.2) = true) := by decide +kernel
theorem one_nbr : ∀ c x y, E x c = true → E y (mu (iv 1) c) = true → c = 4 ∨ c = 5 := by decide +kernel
theorem four_five : S 4 = true ∧ S 5 = true ∧ (4 : Label) ≠ 5 ∧ S (mu (iv 4) 5) = false ∧ mu (iv 4) 5 = 1 := by decide +kernel

section
variable {Y : Config} {A : Faceted Y} {σ : Equiv.Perm Label}

theorem nbr (g : Label) (s : Label) : ∃ c, s = σ (mu g c) := ⟨mu (iv g) (σ.symm s), by rw [iv_mu, Equiv.apply_symm_apply]⟩

/-- **Claim (b)**, first part: cosine at most `.15`. -/
theorem pair15 (K : Known A) (L : Labelled A σ) (g : Label) (p : Label × Label) (hp : p ∈ pairs) :
    prod Y (σ (mu g p.1)) (σ (mu g p.2)) - prod Y (σ g) (σ (mu g p.1)) * prod Y (σ g) (σ (mu g p.2)) ≤
      0.15 / 2 * (2 - prod Y (σ g) (σ (mu g p.1)) ^ 2 - prod Y (σ g) (σ (mu g p.2)) ^ 2) := by
  obtain ⟨s1, s2, ne, no, far⟩ := pair_tab p hp
  have e {c : Label} (h : S c = true) : A.tab (σ g) (σ (mu g c)) = true := by
    rw [edge L.assigned]; unfold E; rw [h, Bool.true_or]
  refine apart K (z := σ (mu g 1)) (e s1) (e s2) (fun h => ne (mu_left_inj g _ _ (σ.injective h)))
    ((edge_via L.assigned g _ _).trans (no _)) (strong57 L s1) (strong57 L s2) (fun s hs hz => ?_) fun h => ?_
  · obtain ⟨c, rfl⟩ := nbr (σ := σ) g s
    refine strong57 L ?_
    rw [edge L.assigned] at hs
    unfold E at hs
    rcases (Bool.or_eq_true _ _).mp hs with h | h
    · exact h
    · have c1 : c = 1 := beq_iff_eq.mp (Bool.and_eq_true _ _ ▸ h).1
      exact (hz (by rw [c1])).elim
  · rw [edge_via L.assigned, edge_via L.assigned] at h
    exact far _ _ h

/-- The angles at `g` of the quadrilateral, if its diagonal at `g` is an edge. -/
theorem quad_four (L : Labelled A σ) (g : Label) (o : on A σ g = true) :
    angle (prod Y (σ (mu g 4)) (σ (mu g 1))) (prod Y (σ g) (σ (mu g 4))) (prod Y (σ g) (σ (mu g 1))) +
      angle (prod Y (σ (mu g 5)) (σ (mu g 1))) (prod Y (σ g) (σ (mu g 5))) (prod Y (σ g) (σ (mu g 1))) < 2.68 := by
  obtain ⟨q, hq, h⟩ := quad_at g
  have c := L.convex q hq
  have o' : A.tab (σ g) (σ (mu g 1)) = true := o
  have o'' : A.tab (σ (mu g 1)) (σ g) = true := (tab_sym A _ _).trans o'
  rcases h with ⟨⟨a, b⟩ | ⟨a, b⟩, ⟨d, e⟩ | ⟨d, e⟩⟩ | ⟨⟨a, b⟩ | ⟨a, b⟩, ⟨d, e⟩ | ⟨d, e⟩⟩ <;> rw [a, b, d, e] at c
  · have := (c.1 o').1; linarith
  · have := (c.1 o').1; linarith
  · have := (c.1 o'').2; linarith
  · have := (c.1 o'').2; linarith
  · have := (c.2 o').1; linarith
  · have := (c.2 o'').2; linarith
  · have := (c.2 o').1; linarith
  · have := (c.2 o'').2; linarith

/-- **Claim (b)**, second part: the angle between the neighbours 4 and 5 has cosine at least `-.905`. -/
theorem pair905 (K : Known A) (L : Labelled A σ) (g : Label) :
    prod Y (σ g) (σ (mu g 4)) * prod Y (σ g) (σ (mu g 5)) - prod Y (σ (mu g 4)) (σ (mu g 5)) ≤
      0.905 / 2 * (2 - prod Y (σ g) (σ (mu g 4)) ^ 2 - prod Y (σ g) (σ (mu g 5)) ^ 2) := by
  obtain ⟨s4, s5, n45, -, i45⟩ := four_five
  have e {c : Label} (h : S c = true) : A.tab (σ g) (σ (mu g c)) = true := by
    rw [edge L.assigned]; unfold E; rw [h, Bool.true_or]
  have ne : σ (mu g 4) ≠ σ (mu g 5) := fun h => n45 (mu_left_inj g _ _ (σ.injective h))
  cases o : on A σ g
  · have o' := on_four L.assigned g
    rw [o] at o'
    unfold on at o'
    rw [four_one] at o'
    exact open_one K ((tri_iff A K.fac _ _ _).mpr ⟨K.ne (e s4), ne, (K.ne (e s5)).symm, e s4, o', K.sym (e s5)⟩)
  · refine open_two K (z := σ (mu g 1)) o (e s4) (e s5) ne (fun s h1 h2 => ?_) (quad_four L g o)
    obtain ⟨c, rfl⟩ := nbr (σ := σ) g s
    rw [edge L.assigned] at h1
    rw [edge_via L.assigned] at h2
    rcases one_nbr c _ _ h1 h2 with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

/-- **Claim (b)** for the labelled points `Z i = Y (σ i)`. -/
theorem claim_b (h09 : S09) (h10 : S10) (h11 : S11) (h12 : S12) (h15 : S15) (h16 : S16) (h17 : S17) (h21 : S21) (low : Low Y)
    (L : Labelled A σ) :
    let Z : Config := fun i => Y (σ i)
    (∀ g, ∀ p ∈ pairs, ⟪Z (mu g p.1), Z (mu g p.2)⟫ - ⟪Z g, Z (mu g p.1)⟫ * ⟪Z g, Z (mu g p.2)⟫ ≤
      0.15 / 2 * (2 - ⟪Z g, Z (mu g p.1)⟫ ^ 2 - ⟪Z g, Z (mu g p.2)⟫ ^ 2)) ∧
    ∀ g, ⟪Z g, Z (mu g 4)⟫ * ⟪Z g, Z (mu g 5)⟫ - ⟪Z (mu g 4), Z (mu g 5)⟫ ≤
      0.905 / 2 * (2 - ⟪Z g, Z (mu g 4)⟫ ^ 2 - ⟪Z g, Z (mu g 5)⟫ ^ 2) :=
  have K := known h09 h10 h11 h12 h15 h16 h17 h21 low A
  ⟨fun g p hp => pair15 K L g p hp, fun g => pair905 K L g⟩
end
end
end P24.Area
