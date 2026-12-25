import P24.AngSix
import P24.AngTwo
import P24.AngTri
import P24.AngParts

/-! # Soundness of one certificate: the 44 faces, the pairs and the Gram matrices together -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Ang
open P24 CaseGeometry Finset P24.Curv
open T24.One (ivs)
open T24.Ang (Root)
noncomputable section

/-- the pairs of neighbours, one for every edge number -/
theorem edge_pairs {A E : ℕ} (he : T24.Ang.edgesOK E = true) (hE : edgOK A E = true) (φ : Label → Label → ℝ) :
    ∑ e ∈ range 66, φ (vx (ea E e)) (vx (eb E e)) = pairs fun i j => if tabOf A i j = true then φ i j else 0 := by
  obtain ⟨l, t⟩ := edg_spec hE
  have inc := edges_inc he
  have e1 : pairs (fun i j => if tabOf A i j = true then φ i j else 0) = ∑ p ∈ (univ ×ˢ univ : Finset (Label × Label)).filter (fun p => p.1 < p.2 ∧ tabOf A p.1 p.2 = true), φ p.1 p.2 := by
    rw [sum_filter, sum_product]
    unfold pairs
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> by_cases g : tabOf A i j = true <;> simp [h, g]
  rw [e1]
  have va {e : ℕ} (h : e < 66) : (vx (ea E e)).val = ea E e := vx_val (by have := l e h; omega)
  have vb {e : ℕ} (h : e < 66) : (vx (eb E e)).val = eb E e := vx_val (by have := l e h; omega)
  refine sum_nbij (fun e => (vx (ea E e), vx (eb E e))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro e h
    have h := mem_range.mp h
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩, ?_, (t _ _).mpr ⟨e, h, .inl ⟨(va h).symm, (vb h).symm⟩⟩⟩
    show (vx (ea E e)).val < (vx (eb E e)).val
    rw [va h, vb h]; exact (l e h).1
  · intro e h e' h' q
    have h := mem_range.mp h; have h' := mem_range.mp h'
    have q1 : (vx (ea E e)).val = (vx (ea E e')).val := congrArg (fun p : Label × Label => p.1.val) q
    have q2 : (vx (eb E e)).val = (vx (eb E e')).val := congrArg (fun p : Label × Label => p.2.val) q
    rw [va h, va h'] at q1; rw [vb h, vb h'] at q2
    rcases Nat.lt_trichotomy e e' with r | r | r
    · have := inc e' h' e r; omega
    · exact r
    · have := inc e h e' r; omega
  · rintro ⟨i, j⟩ h
    obtain ⟨-, h1, h2⟩ := mem_filter.mp h
    obtain ⟨e, h, r⟩ := (t i j).mp h2
    have h1 : i.val < j.val := h1
    have := (l e h).1
    rcases r with ⟨r1, r2⟩ | ⟨r1, r2⟩
    · exact ⟨e, mem_range.mpr h, Prod.ext (Fin.ext ((va h).trans r1)) (Fin.ext ((vb h).trans r2))⟩
    · have r1 : ea E e = j.val := r1; have r2 : eb E e = i.val := r2; omega

theorem hu_nonneg {n : ℕ} (hn : n ∈ ivs) {w : ℝ} (pw : Wt w) : 0 ≤ hu (pt n w) := by
  have hn' := ivs_mem.mp hn
  obtain ⟨m, e⟩ := nda_mem n hn'.1 hn'.2
  have h := (h_ok m).pos (pt n w)
  have o := (ivr m).2.2.2.2.2.2.le
  rw [e] at h o
  have a := mul_nonneg pw.lo (sub_nonneg.mpr o)
  have b := mul_nonneg pw.co (sub_nonneg.mpr o)
  exact h ⟨by unfold pt; linarith, by unfold pt; linarith⟩

theorem Ef_hinge (H : ℝ → ℝ) (x y z : ℝ) : Ef H x y z = H x * hinge x y z := by
  unfold Ef hinge nn
  rw [show Dl x y z = gram3 x y z from rfl, mul_div_assoc]
theorem hinge_c (x y z : ℝ) : hinge x y z = hinge x z y := by
  unfold hinge; rw [show gram3 x y z = gram3 x z y by unfold gram3; ring]; ring

theorem energy_rel (Y : Config) (σ : Equiv.Perm Label) : energy (fun i => Y (σ i)) = energy Y := by
  have f (Y : Config) : 2 * energy Y = ∑ i, ∑ j, ‖Y i - Y j‖⁻¹ := by
    have h := half_sum (fun i j => ‖Y i - Y j‖⁻¹) (fun i j => by rw [norm_sub_rev]) (fun i => by simp)
    exact h
  have a := f Y
  have b := f fun i => Y (σ i)
  have c : ∑ i, ∑ j, ‖Y (σ i) - Y (σ j)‖⁻¹ = ∑ i, ∑ j, ‖Y i - Y j‖⁻¹ := by
    rw [← Equiv.sum_comp σ (fun i => ∑ j, ‖Y i - Y j‖⁻¹)]
    exact sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => ‖Y (σ i) - Y j‖⁻¹)
  linarith

/-- the marked corners pay for the constant `fix` -/
theorem mfix_real {R : Root} (h : mfixOK R = true) {M : ℝ} (hc : (marks R.F = [] ∧ R.fix = 0) ∨ M ≤ 2 * Real.pi - 2.68) (h0 : marks R.F = [] → M = 0) :
    7864 * M / 2^16 ≤ (R.fix : ℝ) / 2^58 := by
  have z (e : marks R.F = []) : 7864 * M / 2^16 ≤ (R.fix : ℝ) / 2^58 := by rw [h0 e]; simp only [mul_zero, zero_div]; positivity
  rcases hc with ⟨e, -⟩ | hM
  · exact z e
  · rcases (Bool.or_eq_true _ _).mp h with e | e
    · exact z (List.isEmpty_iff.mp e)
    · have k : (124620623739421076 : ℝ) ≤ R.fix := by exact_mod_cast ble_iff.mp e
      have p := Real.pi_lt_d20
      have : 7864 * M / 2^16 ≤ 124620623739421076 / 2^58 := by
        have : M ≤ 2 * 3.14159265358979323847 - 2.68 := by linarith
        have : 7864 * M / 2^16 ≤ 7864 * (2 * 3.14159265358979323847 - 2.68) / 2^16 := by gcongr
        exact this.trans (by norm_num)
      exact this.trans (by gcongr)

section
variable {Y : Config} {A : Faceted Y} {M E F : ℕ} {σ : Equiv.Perm Label}

/-- two faces at one edge have different opposite vertices -/
theorem opp_ne (fo : ∀ f < 44, FaceOK F E f) (inc : ∀ f < 44, ∀ f' < f, code F f' < code F f) {f f' s s' : ℕ} (hf : f < 44) (hf' : f' < 44) (hs : s < 3) (hs' : s' < 3)
    (n : f ≠ f') (e : fe F f s = fe F f' s') : fv F f s ≠ fv F f' s' := by
  intro q
  have o := fo f hf; have o' := fo f' hf'
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := o.ends
  obtain ⟨⟨a0', b0'⟩, ⟨a1', b1'⟩, a2', b2'⟩ := o'.ends
  have h1 := o.v01; have h2 := o.v12; have h1' := o'.v01; have h2' := o'.v12
  have c : code F f = code F f' := by
    unfold code
    interval_cases s <;> interval_cases s' <;> simp only [e] at a0 b0 a1 b1 a2 b2 <;> omega
  rcases Nat.lt_or_gt_of_ne n with r | r
  · have := inc f' hf' f r; omega
  · have := inc f hf f' r; omega

/-- the products of the sides of a face -/
theorem side_prod {Z : Config} {f : ℕ} (o : FaceOK F E f) : ed E Z (fe F f 0) = prod Z (vx (fv F f 1)) (vx (fv F f 2)) ∧
    ed E Z (fe F f 1) = prod Z (vx (fv F f 0)) (vx (fv F f 2)) ∧ ed E Z (fe F f 2) = prod Z (vx (fv F f 0)) (vx (fv F f 1)) := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := o.ends
  unfold ed; rw [a0, b0, a1, b1, a2, b2]; exact ⟨rfl, rfl, rfl⟩

/-- the hinge term of the side `s` of the face `f` -/
def hg (E F : ℕ) (Z : Config) (f s : ℕ) : ℝ := if s = 0 then Ef hu (ed E Z (fe F f 0)) (ed E Z (fe F f 1)) (ed E Z (fe F f 2)) else
  if s = 1 then Ef hu (ed E Z (fe F f 1)) (ed E Z (fe F f 2)) (ed E Z (fe F f 0)) else Ef hu (ed E Z (fe F f 2)) (ed E Z (fe F f 0)) (ed E Z (fe F f 1))

theorem hg_eq (h16 : S16) (hY : Low Y) (hσ : Num A M σ) (hE : edgOK M E = true) (top : E < 2^660) {f s : ℕ} (o : FaceOK F E f) (hs : s < 3) :
    hg E F (fun i => Y (σ i)) f s = hu (ed E (fun i => Y (σ i)) (fe F f s)) * hinge (prod Y (σ (vx (ea E (fe F f s)))) (σ (vx (eb E (fe F f s)))))
      (prod Y (σ (vx (ea E (fe F f s)))) (σ (vx (fv F f s)))) (prod Y (σ (vx (eb E (fe F f s)))) (σ (vx (fv F f s)))) ∧
    Tri A (σ (vx (ea E (fe F f s)))) (σ (vx (eb E (fe F f s)))) (σ (vx (fv F f s))) := by
  obtain ⟨lt, t01, t02, t12⟩ := face_adj hE top o
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := o.ends
  have h1 := o.v01; have h2 := o.v12
  obtain ⟨p0, p1, p2⟩ := side_prod (Z := fun i => Y (σ i)) o
  have sy (a b : Label) : A.tab a b = A.tab b a := A.mask_sym a b
  have lp (a : Label) : A.tab a a = false := A.mask_loop a
  have ne {a b : Label} (h : A.tab a b = true) : a ≠ b := fun e => by rw [e, lp] at h; exact absurd h (by decide)
  rw [← hσ] at t01 t02 t12
  have tri {a b c : Label} (ab : A.tab a b = true) (bc : A.tab b c = true) (ca : A.tab c a = true) : Tri A a b c :=
    ⟨ne ab, ne bc, ne ca, h16 Y hY A (triangle_in_faces A.mask_sym ⟨ne ab, ne bc, ne ca, ab, bc, ca⟩)⟩
  have t10 := (sy _ _).trans t01; have t20 := (sy _ _).trans t02; have t21 := (sy _ _).trans t12
  have c (i j : Label) := prod_comm Y i j
  have p0' : ed E (fun i => Y (σ i)) (fe F f 0) = prod Y (σ (vx (fv F f 1))) (σ (vx (fv F f 2))) := p0
  have p1' : ed E (fun i => Y (σ i)) (fe F f 1) = prod Y (σ (vx (fv F f 0))) (σ (vx (fv F f 2))) := p1
  have p2' : ed E (fun i => Y (σ i)) (fe F f 2) = prod Y (σ (vx (fv F f 0))) (σ (vx (fv F f 1))) := p2
  interval_cases s
  · rw [a0, b0]; refine ⟨?_, tri t12 t20 t01⟩
    show Ef hu _ _ _ = _
    rw [Ef_hinge, p0', p1', p2', hinge_c, c (σ (vx (fv F f 1))) (σ (vx (fv F f 0))), c (σ (vx (fv F f 2))) (σ (vx (fv F f 0)))]
  · rw [a1, b1]; refine ⟨?_, tri t02 t21 t10⟩
    show Ef hu _ _ _ = _
    rw [Ef_hinge, p0', p1', p2', c (σ (vx (fv F f 2))) (σ (vx (fv F f 1)))]
  · rw [a2, b2]; refine ⟨?_, tri t01 t12 t20⟩
    show Ef hu _ _ _ = _
    rw [Ef_hinge, p0', p1', p2', hinge_c]

/-- the three angles of a face -/
theorem face_angles {Z : Config} {f : ℕ} (o : FaceOK F E f) :
    angle (ed E Z (fe F f 0)) (ed E Z (fe F f 1)) (ed E Z (fe F f 2)) = ang Z (cd F f 0) ∧ angle (ed E Z (fe F f 1)) (ed E Z (fe F f 2)) (ed E Z (fe F f 0)) = ang Z (cd F f 1) ∧
    angle (ed E Z (fe F f 2)) (ed E Z (fe F f 0)) (ed E Z (fe F f 1)) = ang Z (cd F f 2) := by
  obtain ⟨p0, p1, p2⟩ := side_prod (Z := Z) o
  have l (i : ℕ) : fv F f i < 32 := bits_lt _ _ 5
  have l0 := l 0; have l1 := l 1; have l2 := l 2
  have k {a b c : ℕ} (hb : b < 32) (hc : c < 32) : ang Z (1024 * a + 32 * b + c) = angle (prod Z (vx b) (vx c)) (prod Z (vx a) (vx b)) (prod Z (vx a) (vx c)) := by
    unfold ang
    rw [show (1024 * a + 32 * b + c) / 32 % 32 = b by omega, show (1024 * a + 32 * b + c) % 32 = c by omega, show (1024 * a + 32 * b + c) / 1024 = a by omega]
  have c (i j : Label) := prod_comm Z i j
  refine ⟨?_, ?_, ?_⟩
  · show _ = ang Z (1024 * fv F f 0 + 32 * fv F f 1 + fv F f 2)
    rw [k l1 l2, p0, p1, p2, angle_c]
  · show _ = ang Z (1024 * fv F f 1 + 32 * fv F f 0 + fv F f 2)
    rw [k l0 l2, p0, p1, p2, c (vx (fv F f 1)) (vx (fv F f 0))]
  · show _ = ang Z (1024 * fv F f 2 + 32 * fv F f 0 + fv F f 1)
    rw [k l0 l1, p0, p1, p2, angle_c, c (vx (fv F f 2)) (vx (fv F f 0)), c (vx (fv F f 2)) (vx (fv F f 1))]
end

theorem three {f : ℕ → ℝ} : ∑ s ∈ range 3, f s = f 0 + f 1 + f 2 := by simp [sum_range_succ]

/-- **C24, C25: soundness of one certificate** -/
theorem leaf_sound (hP : PairSound) (hG : GramSound) (h10 : S10) (h12 : S12) (h16 : S16) (h17 : S17) : LeafSound := by
  intro R E LO HI P B rs hl hfit hfix he hf hE Y hY A σ hσ box hhi hlo hcor
  have hfix := (Bool.and_eq_true _ _).mp hfix
  obtain ⟨gam, fin⟩ := hP R E LO HI P B rs hl hfit he hf hE hfix.2 Y hY A σ hσ box hhi hlo
  have top := edges_top he
  obtain ⟨fo, inc⟩ := faces_spec hf
  have af : T24.Ang.allFaces (gm B 0) (gm B 1) (gm B 2) (gm B 3) (gm B 4) (gm B 5) P LO HI R.F = true := by
    have h := hl
    unfold T24.Ang.leafOK T24.Ang.leaf1 T24.Ang.leaf2 at h
    exact (both_iff.mp (both_iff.mp h).2).1
  have fs := allFaces_spec af
  have weak {f : ℕ} (hf : f < 44) {i j : ℕ} (hi : i < 3) (hj : j < 3) (hij : i ≠ j) := face_weak h16 h17 hY hE top hσ (fo f hf) hi hj hij
  have hge := fun {f s : ℕ} (hf : f < 44) (hs : s < 3) => hg_eq h16 hY hσ hE top (fo f hf) hs
  have cor := face_corners h10 h12 h16 hY hσ he hf hE
  have lte {f s : ℕ} (hf : f < 44) (hs : s < 3) : fe R.F f s < 66 := (fo f hf).lt top hs
  have inj := σ.injective
  have hyp12 := (h12 Y hY A).2.2
  have en : energy (fun i => Y (σ i)) < U := by rw [energy_rel]; exact hY.2.2
  have gr := hG B hfit (fun i => Y (σ i)) fun i => hY.1.2 (σ i)
  generalize hZ : (fun i => Y (σ i)) = Z at *
  have pk : ∀ e, ∃ n w, e < 66 → Pick (rg LO e) (rg HI e) (ed E Z e) n w := fun e => by
    by_cases h : e < 66
    · obtain ⟨n, w, p⟩ := pick (box.grid e h).2 (box.edge e h).1 (box.grid e h).1 (box.edge e h).2 (box.strict e h)
      exact ⟨n, w, fun _ => p⟩
    · exact ⟨0, 0, fun g => absurd g h⟩
  choose N W pk using pk
  let L : ℕ → ℝ := fun v => ((P >>> (17 * v)) % 2^17 : ℕ)
  have face : ∀ f ∈ range 44, 0 ≤ (2:ℝ)^58 - 2^19 * wf P f + 2^55 * ∑ s ∈ range 3, gf (xg (gm B) (ea E (fe R.F f s)) (eb E (fe R.F f s))) (ed E Z (fe R.F f s)) +
      ∑ s ∈ range 3, zv (sgn R.F f s) (zg P (fe R.F f s)) (N (fe R.F f s)) (W (fe R.F f s)) +
      2^39 * ∑ s ∈ range 3, L (fv R.F f s) * ang Z (cd R.F f s) + 2^39 * 7864 * ∑ s ∈ range 3, (fb R.F f (37 + s) 1 : ℝ) * ang Z (cd R.F f s) -
      2^39 * ∑ s ∈ range 3, (mul' P (fe R.F f s) : ℝ) * hg E R.F Z f s := by
    intro f hf
    have hf := mem_range.mp hf
    obtain ⟨Ya, Yb, Yc, l0, t, F⟩ := fs f hf
    have o := fo f hf
    have p {s : ℕ} (hs : s < 3) := pk _ (lte hf hs)
    obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := o.ends
    obtain ⟨lt, -⟩ := face_adj hE top o
    have h1 := o.v01; have h2 := o.v12
    have g {a b : ℕ} (hab : a < b) (hb : b < 24) : Gam (xg (gm B) a b) := by
      have := gam (vx a) (vx b) (by show (vx a).val < (vx b).val; rw [vx_val (by omega), vx_val hb]; exact hab)
      rwa [vx_val (by omega), vx_val hb] at this
    have k := face_all (uu := ed E Z) F (p (by omega : 0 < 3)) (p (by omega : 1 < 3)) (p (by omega : 2 < 3)) (g h2 lt) (g (h1.trans h2) lt) (g h1 (h2.trans lt))
      (weak hf (by omega) (by omega) (by omega)) (weak hf (by omega) (by omega) (by omega)) (weak hf (by omega) (by omega) (by omega))
    obtain ⟨t0, t1, t2⟩ := face_angles (Z := Z) o
    rw [t0, t1, t2] at k
    have ll (s : ℕ) (b : ℕ) : ((lam' P (fv R.F f s) b : ℕ) : ℝ) = L (fv R.F f s) + (b : ℝ) * 7864 := by
      show (((P >>> (17 * fv R.F f s)) % 2^17 + b * 7864 : ℕ) : ℝ) = _
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    rw [ll, ll, ll] at k
    rw [three, three, three, three, three, a0, b0, a1, b1, a2, b2]
    have s0 : sgn R.F f 0 = fb R.F f 36 1 := rfl
    have s1 : sgn R.F f 1 = 1 - fb R.F f 36 1 := rfl
    have s2 : sgn R.F f 2 = fb R.F f 36 1 := rfl
    have q0 : hg E R.F Z f 0 = Ef hu (ed E Z (fe R.F f 0)) (ed E Z (fe R.F f 1)) (ed E Z (fe R.F f 2)) := rfl
    have q1 : hg E R.F Z f 1 = Ef hu (ed E Z (fe R.F f 1)) (ed E Z (fe R.F f 2)) (ed E Z (fe R.F f 0)) := rfl
    have q2 : hg E R.F Z f 2 = Ef hu (ed E Z (fe R.F f 2)) (ed E Z (fe R.F f 0)) (ed E Z (fe R.F f 1)) := rfl
    rw [s0, s1, s2, q0, q1, q2]
    linarith
  have S := sum_nonneg face
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum] at S
  rw [cor L, ← marks_sum R.F (ang Z), two_sides he hf hE (fun e _ => gf (xg (gm B) (ea E e) (eb E e)) (ed E Z e)),
    two_sides he hf hE (fun e d => zv d (zg P e) (N e) (W e)), sum_congr rfl (fun e _ => zv_neg (zg P e) (N e) (W e)), sum_const_zero, sum_const, card_range] at S
  have hin : 0 ≤ ∑ f ∈ range 44, ∑ s ∈ range 3, (mul' P (fe R.F f s) : ℝ) * hg E R.F Z f s := by
    refine pair_sum he hf hE _ fun f hf f' hf' s hs s' hs' n e => ?_
    obtain ⟨e1, t1⟩ := hge hf hs
    obtain ⟨e2, t2⟩ := hge hf' hs'
    have on := opp_ne fo inc hf hf' hs hs' n e
    have l1 := (face_adj hE top (fo f hf)).1
    have l2 := (face_adj hE top (fo f' hf')).1
    have b1 : fv R.F f s < 24 := by have := (fo f hf).v01; have := (fo f hf).v12; interval_cases s <;> omega
    have b2 : fv R.F f' s' < 24 := by have := (fo f' hf').v01; have := (fo f' hf').v12; interval_cases s' <;> omega
    have on' : σ (vx (fv R.F f s)) ≠ σ (vx (fv R.F f' s')) := fun q => on (by
      have := congrArg Fin.val (inj q); rwa [vx_val b1, vx_val b2] at this)
    rw [← e] at e2 t2
    have h := hyp12 _ _ _ _ on' t1 t2
    rw [e1, e2, ← e, ← mul_add, ← mul_add]
    have p := pk _ (lte hf hs)
    have hp := hu_nonneg p.mem p.wt
    rw [← p.eq] at hp
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hp h)
  have ep := edge_pairs he hE (gp B Z)
  have ep' : ∑ e ∈ range 66, gp B Z (vx (ea E e)) (vx (eb E e)) = ∑ e ∈ range 66, (gf (xg (gm B) (ea E e) (eb E e)) (ed E Z e) + gf (xg (gm B) (ea E e) (eb E e)) (ed E Z e)) := by
    refine sum_congr rfl fun e h => ?_
    have := (edg_spec hE).1 e (mem_range.mp h)
    unfold gp; rw [vx_val (by omega), vx_val this.2]; unfold ed; ring
  rw [← ep', ep] at S
  have sp : pairs (gp B Z) = pairs (fun i j => if tabOf R.A i j = true then 0 else gp B Z i j) + pairs (fun i j => if tabOf R.A i j = true then gp B Z i j else 0) := by
    rw [← pairs_add]; congr 1; funext i j; split_ifs <;> ring
  have mf := mfix_real hfix.1 hcor (by intro e; rw [e]; rfl)
  have fin' : U + 352 + 2 * Real.pi / 2^16 * ∑ v ∈ range 24, L v + (R.fix : ℝ) / 2^58 + trc B ≤
    pairs (fun i j => if tabOf R.A i j = true then 0 else gp B Z i j) + (∑ f ∈ range 44, (wf P f : ℝ)) / 2^36 := fin
  rw [nsmul_eq_mul] at S
  push_cast at S
  linarith
end
end P24.Ang
