import P24.AngTwo
import P24.AngSum

/-! # The corners of the 44 faces are the corners of the triangulation -/

namespace P24.Ang
open P24 CaseGeometry Finset
noncomputable section

/-- code of the corner `s` of face `f` -/
def cd (F f s : ℕ) : ℕ := if s = 0 then 1024 * fv F f 0 + 32 * fv F f 1 + fv F f 2 else if s = 1 then 1024 * fv F f 1 + 32 * fv F f 0 + fv F f 2 else 1024 * fv F f 2 + 32 * fv F f 0 + fv F f 1

theorem marksF_sum (F f : ℕ) (φ : ℕ → ℝ) : ((marksF (Nat.shiftRight F (Nat.mul 40 f))).map φ).sum = ∑ s ∈ range 3, (fb F f (37 + s) 1 : ℝ) * φ (cd F f s) := by
  obtain ⟨g, hg⟩ : ∃ g, g = Nat.shiftRight F (Nat.mul 40 f) := ⟨_, rfl⟩
  have wd : T24.Ang.bits F (40 * f) 40 = g % 2 ^ 40 := by rw [bits_eq, hg]; show _ = (F >>> (40 * f)) % _; rw [Nat.shiftRight_eq_div_pow]
  have v0 : g % 32 = fv F f 0 := by unfold fv fw; rw [wd, bits_eq]; omega
  have v1 : Nat.shiftRight g 5 % 32 = fv F f 1 := by
    unfold fv fw; rw [wd, bits_eq]; show (g >>> 5) % 32 = _; rw [Nat.shiftRight_eq_div_pow]; omega
  have v2 : Nat.shiftRight g 10 % 32 = fv F f 2 := by
    unfold fv fw; rw [wd, bits_eq]; show (g >>> 10) % 32 = _; rw [Nat.shiftRight_eq_div_pow]; omega
  have m (s : ℕ) (hs : s < 3) : (fb F f (37 + s) 1 : ℝ) = if Nat.testBit g (37 + s) then 1 else 0 := by
    have e : fb F f (37 + s) 1 = if Nat.testBit g (37 + s) then 1 else 0 := by
      unfold fb; rw [wd, bits_eq, Nat.testBit_eq_decide_div_mod_eq]
      interval_cases s <;> split_ifs with h <;> simp at h ⊢ <;> omega
    rw [e]; split_ifs <;> simp
  rw [← hg, sum_range_succ, sum_range_succ, sum_range_one, m 0 (by norm_num), m 1 (by norm_num), m 2 (by norm_num)]
  unfold marksF
  show ((((if Nat.testBit g 37 then [1024 * (g % 32) + 32 * (Nat.shiftRight g 5 % 32) + Nat.shiftRight g 10 % 32] else []) ++
    ((if Nat.testBit g 38 then [1024 * (Nat.shiftRight g 5 % 32) + 32 * (g % 32) + Nat.shiftRight g 10 % 32] else []) ++
      (if Nat.testBit g 39 then [1024 * (Nat.shiftRight g 10 % 32) + 32 * (g % 32) + Nat.shiftRight g 5 % 32] else []))) : List ℕ).map φ).sum = _
  rw [v0, v1, v2]
  unfold cd
  cases Nat.testBit g 37 <;> cases Nat.testBit g 38 <;> cases Nat.testBit g 39 <;> simp [add_assoc]
/-- **The marked corners as a sum over the faces.** -/
theorem marks_sum (F : ℕ) (φ : ℕ → ℝ) : ((marks F).map φ).sum = ∑ f ∈ range 44, ∑ s ∈ range 3, (fb F f (37 + s) 1 : ℝ) * φ (cd F f s) := by
  unfold marks
  generalize 44 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← ih, ← marksF_sum, add_comm (List.sum _), ← List.sum_append, ← List.map_append]

/-- the corner `s` and the ends of the opposite edge -/
theorem cd_ends {F E f : ℕ} (h : FaceOK F E f) {s : ℕ} (hs : s < 3) : cd F f s = 1024 * fv F f s + 32 * ea E (fe F f s) + eb E (fe F f s) := by
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := h.ends
  unfold cd
  interval_cases s
  · rw [a0, b0]; rfl
  · rw [a1, b1]; rfl
  · rw [a2, b2]; rfl
/-- a corner is determined by its vertex and the opposite edge -/
theorem corner_inj {F E A : ℕ} (hf : T24.Ang.facesOK F E A = true) {f f' s s' : ℕ} (h : f < 44) (h' : f' < 44) (hs : s < 3) (hs' : s' < 3)
    (e : fv F f s = fv F f' s') (a : ea E (fe F f s) = ea E (fe F f' s')) (b : eb E (fe F f s) = eb E (fe F f' s')) : f = f' ∧ s = s' := by
  obtain ⟨fo, inc⟩ := faces_spec hf
  have o := fo f h; have o' := fo f' h'
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := o.ends
  obtain ⟨⟨a0', b0'⟩, ⟨a1', b1'⟩, a2', b2'⟩ := o'.ends
  have p := o.v01; have q := o.v12; have p' := o'.v01; have q' := o'.v12
  have key : code F f = code F f' ∧ s = s' := by
    unfold code
    interval_cases s <;> interval_cases s' <;> simp only [*] at a b <;> omega
  refine ⟨?_, key.2⟩
  rcases Nat.lt_trichotomy f f' with l | l | l
  · have := inc f' h' f l; omega
  · exact l
  · have := inc f h f' l; omega

/-- the double sum over the corners at all vertices as one sum -/
theorem corner_set (n : ℕ) (C : ℕ → ℕ → ℕ → Prop) [∀ v y x, Decidable (C v y x)] (g : ℕ → ℕ → ℕ → ℝ) :
    ∑ v ∈ range n, ∑ y ∈ range n, ∑ x ∈ range y, (if C v y x then g v y x else 0) =
    ∑ q ∈ (range n ×ˢ range n ×ˢ range n).filter (fun q => q.2.2 < q.2.1 ∧ C q.1 q.2.1 q.2.2), g q.1 q.2.1 q.2.2 := by
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_product]
  refine sum_congr rfl fun y hy => ?_
  have : range y = (range n).filter (· < y) := by
    ext x; have := mem_range.mp hy; simp only [mem_range, mem_filter]; omega
  rw [this, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x < y <;> by_cases h' : C v y x <;> simp [h, h']

section
variable {Y : Config} {A : Faceted Y} {M E F : ℕ} {σ : Equiv.Perm Label}
/-- every corner of the triangulation is the corner of a face -/
theorem corner_ex (h10 : S10) (h16 : S16) (hY : Low Y) (hσ : Num A M σ)
    (he : T24.Ang.edgesOK E = true) (hf : T24.Ang.facesOK F E M = true) (hE : edgOK M E = true) {v x y : ℕ} (hv : v < 24) (hx : x < y) (hy : y < 24)
    (vy : adj M v y = true) (vx' : adj M v x = true) (xy : adj M x y = true) :
    ∃ f < 44, ∃ s < 3, fv F f s = v ∧ ea E (fe F f s) = x ∧ eb E (fe F f s) = y := by
  classical
  obtain ⟨-, -, c⟩ := sides he hf hE
  obtain ⟨fo, -⟩ := faces_spec hf
  have top := edges_top he
  obtain ⟨hlt, hM⟩ := edg_spec hE
  have ta {a b : ℕ} (ha : a < 24) (hb : b < 24) : tabOf M (vx a) (vx b) = adj M a b := by rw [tab_adj, vx_val ha, vx_val hb]
  have sy (i j : Label) : A.tab i j = A.tab j i := A.mask_sym i j
  have lp (i : Label) : A.tab i i = false := A.mask_loop i
  have ne {i j : Label} (h : A.tab i j = true) : i ≠ j := fun e => by rw [e, lp] at h; exact absurd h (by decide)
  have hxy : A.tab (σ (vx x)) (σ (vx y)) = true := by rw [hσ, ta (by omega) hy]; exact xy
  -- the number of the edge
  obtain ⟨e, he66, hen⟩ := (hM (vx x) (vx y)).mp (by rw [ta (by omega) hy]; exact xy)
  rw [vx_val (by omega), vx_val hy] at hen
  have l := hlt e he66
  have hen : ea E e = x ∧ eb E e = y := by omega
  -- third vertices of the triangles at the edge
  let W : Finset Label := univ.filter fun k => triangle A.mask (σ (vx x)) (σ (vx y)) k
  have cW : W.card = 2 := A.two_incident hY.1 (by norm_num : (0:ℝ) ≤ 0.84) (h10 Y hY) (h16 Y hY A) _ _ hxy
  have inW {k : Label} (h1 : A.tab (σ (vx x)) k = true) (h2 : A.tab (σ (vx y)) k = true) : k ∈ W :=
    mem_filter.mpr ⟨mem_univ _, ne hxy, ne h2, (ne h1).symm, hxy, h2, (sy _ _).trans h1⟩
  have third (f) (hf4 : f < 44) (s) (hs : s < 3) (q : fe F f s = e) : fv F f s < 24 ∧ σ (vx (fv F f s)) ∈ W := by
    have o := fo f hf4
    obtain ⟨v2, t01, t02, t12⟩ := face_adj hE top o
    obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := o.ends
    have p01 := o.v01; have p12 := o.v12
    rw [← hσ] at t01 t02 t12
    have t10 := (sy _ _).trans t01; have t20 := (sy _ _).trans t02; have t21 := (sy _ _).trans t12
    interval_cases s
    · rw [q, hen.1] at a0; rw [q, hen.2] at b0
      exact ⟨by omega, inW (by rw [a0]; exact t10) (by rw [b0]; exact t20)⟩
    · rw [q, hen.1] at a1; rw [q, hen.2] at b1
      exact ⟨by omega, inW (by rw [a1]; exact t01) (by rw [b1]; exact t21)⟩
    · rw [q, hen.1] at a2; rw [q, hen.2] at b2
      exact ⟨by omega, inW (by rw [a2]; exact t02) (by rw [b2]; exact t12)⟩
  obtain ⟨f0, i0, s0, j0, q0, r0⟩ := c e he66 0 (by norm_num)
  obtain ⟨f1, i1, s1, j1, q1, r1⟩ := c e he66 1 (by norm_num)
  obtain ⟨l0, w0⟩ := third f0 i0 s0 j0 q0
  obtain ⟨l1, w1⟩ := third f1 i1 s1 j1 q1
  have dif : σ (vx (fv F f0 s0)) ≠ σ (vx (fv F f1 s1)) := by
    intro k
    have k := congrArg Fin.val (σ.injective k)
    rw [vx_val l0, vx_val l1] at k
    obtain ⟨u1, u2⟩ := corner_inj hf i0 i1 j0 j1 k (by rw [q0, q1]) (by rw [q0, q1])
    rw [u1, u2, r1] at r0; exact absurd r0 (by norm_num)
  have eW : ({σ (vx (fv F f0 s0)), σ (vx (fv F f1 s1))} : Finset Label) = W := by
    refine eq_of_subset_of_card_le (fun k hk => ?_) ?_
    · rcases mem_insert.mp hk with rfl | hk
      · exact w0
      · rw [mem_singleton.mp hk]; exact w1
    · rw [cW, card_pair dif]
  have wv : σ (vx v) ∈ W := inW (by rw [sy, hσ, ta hv (by omega)]; exact vx') (by rw [sy, hσ, ta hv hy]; exact vy)
  rw [← eW, mem_insert, mem_singleton] at wv
  rcases wv with k | k
  · have k := congrArg Fin.val (σ.injective k)
    rw [vx_val l0, vx_val hv] at k
    exact ⟨f0, i0, s0, j0, k.symm, by rw [q0]; exact hen.1, by rw [q0]; exact hen.2⟩
  · have k := congrArg Fin.val (σ.injective k)
    rw [vx_val l1, vx_val hv] at k
    exact ⟨f1, i1, s1, j1, k.symm, by rw [q1]; exact hen.1, by rw [q1]; exact hen.2⟩

/-- **The angles of the 44 faces**, weighted by the vertex, have the sum `2π ∑ φ`. -/
theorem face_corners (h10 : S10) (h12 : S12) (h16 : S16) (hY : Low Y) (hσ : Num A M σ)
    (he : T24.Ang.edgesOK E = true) (hf : T24.Ang.facesOK F E M = true) (hE : edgOK M E = true) (φ : ℕ → ℝ) :
    ∑ f ∈ range 44, ∑ s ∈ range 3, φ (fv F f s) * ang (fun i => Y (σ i)) (cd F f s) = 2 * Real.pi * ∑ v ∈ range 24, φ v := by
  classical
  obtain ⟨fo, -⟩ := faces_spec hf
  have top := edges_top he
  obtain ⟨hlt, hM⟩ := edg_spec hE
  have ta {a b : ℕ} (ha : a < 24) (hb : b < 24) : tabOf M (vx a) (vx b) = adj M a b := by rw [tab_adj, vx_val ha, vx_val hb]
  have syM {a b : ℕ} (ha : a < 24) (hb : b < 24) : adj M a b = adj M b a := by
    rw [← ta ha hb, ← ta hb ha, ← hσ, ← hσ]; exact A.mask_sym _ _
  have r : 2 * Real.pi * ∑ v ∈ range 24, φ v = ∑ v ∈ range 24, ∑ y ∈ range 24, ∑ x ∈ range y,
      (if adj M v y = true ∧ adj M v x = true ∧ adj M x y = true then φ v * ang (fun i => Y (σ i)) (1024 * v + 32 * x + y) else 0) := by
    rw [mul_sum]
    refine sum_congr rfl fun v hv => ?_
    rw [← corner_sum h12 h16 hY hσ (mem_range.mp hv), list_sum, sum_mul]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · ring
    · ring
  rw [r, corner_set 24 (fun v y x => adj M v y = true ∧ adj M v x = true ∧ adj M x y = true) (fun v y x => φ v * ang (fun i => Y (σ i)) (1024 * v + 32 * x + y)),
    ← sum_product (range 44) (range 3) (fun p : ℕ × ℕ => φ (fv F p.1 p.2) * ang (fun i => Y (σ i)) (cd F p.1 p.2))]
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℕ × ℕ), P = range 44 ×ˢ range 3 := ⟨_, rfl⟩
  have mP (f s : ℕ) : (f, s) ∈ P ↔ f < 44 ∧ s < 3 := by rw [hP, mem_product, mem_range, mem_range]
  obtain ⟨T, hT⟩ : ∃ T : Finset (ℕ × ℕ × ℕ), T = (range 24 ×ˢ range 24 ×ˢ range 24).filter
    (fun q => q.2.2 < q.2.1 ∧ adj M q.1 q.2.1 = true ∧ adj M q.1 q.2.2 = true ∧ adj M q.2.2 q.2.1 = true) := ⟨_, rfl⟩
  have mT (v y x : ℕ) : (v, y, x) ∈ T ↔ (v < 24 ∧ y < 24 ∧ x < 24) ∧ x < y ∧ adj M v y = true ∧ adj M v x = true ∧ adj M x y = true := by
    rw [hT, mem_filter, mem_product, mem_product, mem_range, mem_range, mem_range]
  rw [← hP, ← hT]
  refine sum_bij (fun p _ => (fv F p.1 p.2, eb E (fe F p.1 p.2), ea E (fe F p.1 p.2))) ?_ ?_ ?_ ?_
  · rintro ⟨f, s⟩ h
    obtain ⟨h1, h2⟩ := (mP f s).mp h
    refine (mT _ _ _).mpr ?_
    have o := fo f h1
    obtain ⟨v2, t01, t02, t12⟩ := face_adj hE top o
    obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := o.ends
    have p01 := o.v01; have p12 := o.v12
    rw [ta (by omega) (by omega)] at t01 t02 t12
    have t10 := (syM (by omega) (by omega)).trans t01
    have t20 := (syM (by omega) (by omega)).trans t02
    have t21 := (syM (by omega) (by omega)).trans t12
    show (fv F f s < 24 ∧ eb E (fe F f s) < 24 ∧ ea E (fe F f s) < 24) ∧ ea E (fe F f s) < eb E (fe F f s) ∧ adj M (fv F f s) (eb E (fe F f s)) = true ∧
      adj M (fv F f s) (ea E (fe F f s)) = true ∧ adj M (ea E (fe F f s)) (eb E (fe F f s)) = true
    interval_cases s
    · rw [a0, b0]; exact ⟨by omega, p12, t02, t01, t12⟩
    · rw [a1, b1]; exact ⟨by omega, by omega, t12, t10, t02⟩
    · rw [a2, b2]; exact ⟨by omega, p01, t21, t20, t01⟩
  · rintro ⟨f, s⟩ h ⟨f', s'⟩ h' q
    obtain ⟨h1, h2⟩ := (mP f s).mp h
    obtain ⟨h1', h2'⟩ := (mP f' s').mp h'
    have q1 := congrArg Prod.fst q
    have q2 := congrArg (fun z => z.2.1) q
    have q3 := congrArg (fun z => z.2.2) q
    obtain ⟨x, y⟩ := corner_inj hf h1 h1' h2 h2' q1 q3 q2
    exact Prod.ext x y
  · rintro ⟨v, y, x⟩ h
    obtain ⟨⟨hv, hy, -⟩, hx, a, b, c⟩ := (mT v y x).mp h
    obtain ⟨f, h1, s, h2, q1, q2, q3⟩ := corner_ex h10 h16 hY hσ he hf hE hv hx hy a b c
    exact ⟨(f, s), (mP f s).mpr ⟨h1, h2⟩, Prod.ext q1 (Prod.ext q3 q2)⟩
  · rintro ⟨f, s⟩ h
    obtain ⟨h1, h2⟩ := (mP f s).mp h
    show _ * ang _ (cd F f s) = _ * ang _ (1024 * fv F f s + 32 * ea E (fe F f s) + eb E (fe F f s))
    rw [cd_ends (fo f h1) h2]
end
end
end P24.Ang
