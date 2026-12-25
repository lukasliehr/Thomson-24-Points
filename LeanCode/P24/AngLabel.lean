import P24.AngFits
import P24.AngCase
import P24.AngCov
import P24.AngPlain

/-! # A37 to A42: every angular case has the labelling of the reference configuration -/

namespace P24.Ang
open P24 CaseGeometry Finset
open T24.Ang (Box Root)
noncomputable section

theorem sB_eq : sB = sideB.map fun p => 32 * p.1.val + p.2.val := by decide
theorem sO_eq : sO = sideO.map fun p => 32 * p.1.val + p.2.val := by decide
theorem dgs_eq : dgs = quads.map fun q => (32 * q.1.val + q.2.2.1.val, 32 * q.2.1.val + q.2.2.2.val) := by decide
theorem quads_eq (q : Label × Label × Label × Label) (hq : q ∈ quads) :
    ∃ k < 6, dgs[k]? = some (32 * q.1.val + q.2.2.1.val, 32 * q.2.1.val + q.2.2.2.val) := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
  exact ⟨k, hk, by rw [dgs_eq, List.getElem?_map, List.getElem?_eq_getElem hk]; rfl⟩
instance (i j : Label) : Decidable (Side i j) := by unfold Side; infer_instance
instance (i j : Label) : Decidable (Diag i j) := by unfold Diag; infer_instance
theorem KP_spec : ∀ i j : Label, bt KP (cp i.val j.val) = true → Side i j ∨ Diag i j := by decide +kernel

/-- the numbering of the labels stored in an assignment -/
theorem asg_perm {p q : ℕ} (h : (allB 24 fun i => Nat.blt (f5 p i) 24 && Nat.beq (f5 q (f5 p i)) i) = true) :
    ∃ π : Equiv.Perm Label, (∀ i, (π i).val = f5 p i.val) ∧ ∀ i, f5 q (π i).val = i.val := by
  have k (i : Label) : f5 p i.val < 24 ∧ f5 q (f5 p i.val) = i.val := by
    have := allB_spec h i.val i.isLt
    rw [Bool.and_eq_true] at this
    exact ⟨blt_iff.mp this.1, beq_iff.mp this.2⟩
  have v (i : Label) : (vx (f5 p i.val)).val = f5 p i.val := vx_val (k i).1
  have inj : Function.Injective fun i : Label => vx (f5 p i.val) := fun i j e => by
    have := congrArg Fin.val e
    simp only [v] at this
    exact Fin.ext (by rw [← (k i).2, ← (k j).2, this])
  exact ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj), v, fun i => by
    show f5 q (vx (f5 p i.val)).val = _
    rw [v]; exact (k i).2⟩

/-- one quadrilateral of an assignment -/
theorem quad_spec {A E : ℕ} {a : Asg} {k i p j q : ℕ} (_ : i < 32) (_ : p < 32) (hj : j < 32) (hq : q < 32)
    (h : quadOK A E a k = true) (hd : dgs[k]? = some (32 * i + j, 32 * p + q)) :
    ∃ e < 66, ∃ m1 ∈ a.mks, ∃ m2 ∈ a.mks,
      (ecode E e = cp (f5 a.p i) (f5 a.p j) ∧ adj A (f5 a.p p) (f5 a.p q) = false ∧
        cornOK A (f5 a.p i) (f5 a.p j) (f5 a.p p) (f5 a.p q) m1 = true ∧ cornOK A (f5 a.p j) (f5 a.p i) (f5 a.p p) (f5 a.p q) m2 = true) ∨
      (ecode E e = cp (f5 a.p p) (f5 a.p q) ∧ adj A (f5 a.p i) (f5 a.p j) = false ∧
        cornOK A (f5 a.p p) (f5 a.p q) (f5 a.p i) (f5 a.p j) m1 = true ∧ cornOK A (f5 a.p q) (f5 a.p p) (f5 a.p i) (f5 a.p j) m2 = true) := by
  unfold quadOK at h
  rw [hd] at h
  cases h2 : a.eR[k]? with
  | none => rw [h2] at h; exact absurd h (by simp)
  | some e =>
  cases h3 : a.dg[k]? with
  | none => rw [h2, h3] at h; exact absurd h (by simp)
  | some g =>
  cases h4 : a.ops[k]? with
  | none => rw [h2, h3, h4] at h; exact absurd h (by simp)
  | some o =>
  cases h5 : a.mks[2 * k]? with
  | none => rw [h2, h3, h4, h5] at h; exact absurd h (by simp)
  | some m1 =>
  cases h6 : a.mks[2 * k + 1]? with
  | none => rw [h2, h3, h4, h5, h6] at h; exact absurd h (by simp)
  | some m2 =>
  rw [h2, h3, h4, h5, h6] at h
  have r1 : Nat.div (32 * i + j) 32 = i := by show (32 * i + j) / 32 = i; omega
  have r2 : Nat.div (32 * p + q) 32 = p := by show (32 * p + q) / 32 = p; omega
  have r3 : Nat.mod (32 * i + j) 32 = j := by show (32 * i + j) % 32 = j; omega
  have r4 : Nat.mod (32 * p + q) 32 = q := by show (32 * p + q) % 32 = q; omega
  dsimp only at h
  rw [r1, r2, r3, r4, Bool.and_eq_true] at h
  obtain ⟨he, h⟩ := h
  refine ⟨e, blt_iff.mp he, m1, List.mem_of_getElem? h5, m2, List.mem_of_getElem? h6, ?_⟩
  cases hg : Nat.beq g 0 with
  | true =>
    rw [hg] at h
    simp only [cond_true, Bool.and_eq_true, beq_iff, Bool.not_eq_true'] at h
    exact .inl ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩
  | false =>
    rw [hg] at h
    simp only [cond_false, Bool.and_eq_true, beq_iff, Bool.not_eq_true'] at h
    exact .inr ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

namespace Ctx
variable {Y : Config} {A : Faceted Y} {G : Gr} {bs : List Box} {σ : Equiv.Perm Label} (c : Ctx Y A G bs σ)
include c

/-- the two corners at the end of a diagonal -/
theorem two_corners (h12 : S12) {w : Bool} (hs : c.St w) {u v p q : ℕ} (hu : u < 24) (hv : v < 24) (hp : p < 24) (hq : q < 24)
    {m : List ℕ} (hm : m ∈ (G.as w).mks) (h : cornOK G.A u v p q m = true) :
    angle (prod Y (σ (vx p)) (σ (vx v))) (prod Y (σ (vx u)) (σ (vx p))) (prod Y (σ (vx u)) (σ (vx v))) +
      angle (prod Y (σ (vx q)) (σ (vx v))) (prod Y (σ (vx u)) (σ (vx q))) (prod Y (σ (vx u)) (σ (vx v))) < 2.68 := by
  have h1 := ((List.isPerm_iff.mp h).map (ang fun i => Y (σ i))).sum_eq
  rw [corner_sum h12 c.h16 c.hY c.hσ hu, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons] at h1
  have h2 := c.marked hs hm
  have e1 : ang (fun i => Y (σ i)) (Nat.add (Nat.mul 1024 u) (cp p v)) = _ := ang_code (fun i => Y (σ i)) (u := u) (by omega : p < 32) (by omega : v < 32)
  have e2 : ang (fun i => Y (σ i)) (Nat.add (Nat.mul 1024 u) (cp q v)) = _ := ang_code (fun i => Y (σ i)) (u := u) (by omega : q < 32) (by omega : v < 32)
  rw [e1, e2] at h1
  have e3 : ∀ s t r : ℝ, 2 * Real.pi = s + (t + r) → 2 * Real.pi - 2.68 < r → s + t < 2.68 := fun s t r a b => by linarith
  exact e3 _ _ _ h1 h2

theorem edge_pair {e x y : ℕ} (he : e < 66) (hx : x < 24) (hy : y < 24) (h : ecode G.E e = cp x y) :
    c.T e = prod Y (σ (vx x)) (σ (vx y)) ∧ tabOf G.A (vx x) (vx y) = true := by
  obtain ⟨hlt, hM⟩ := edg_spec c.parts.1
  have l := hlt e he
  have h' : cp (ea G.E e) (eb G.E e) = cp x y := (cp_of_lt l.1).trans h
  rcases cp_inj (by omega) (by omega) (by omega) (by omega) h' with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨by rw [← e1, ← e2]; rfl, (hM _ _).mpr ⟨e, he, .inl ⟨by rw [e1, vx_val hx], by rw [e2, vx_val hy]⟩⟩⟩
  · exact ⟨by rw [← e1, ← e2, prod_comm]; rfl, (hM _ _).mpr ⟨e, he, .inr ⟨by rw [e1, vx_val hy], by rw [e2, vx_val hx]⟩⟩⟩

/-- **A42** for the seven graphs -/
theorem label (h12 : S12) : ∃ τ, Labelled A τ := by
  obtain ⟨w, hall, hbd⟩ := c.good
  have hs : c.St w := fun e he h => by have := hall e he h; show _ ≤ c.T e; linarith
  have ha : asgOK G.A G.E (G.as w) = true := by
    cases w
    exacts [c.parts.2.2.2.2.1, c.parts.2.2.2.1]
  generalize haw : G.as w = a at *
  simp only [asgOK, Bool.and_eq_true] at ha
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, a5⟩ := ha
  obtain ⟨π, p1, p2⟩ := asg_perm a1
  have pv (i : Label) : vx (f5 a.p i.val) = π i := by rw [← p1]; exact vx_fin _
  have pl (i : Label) : f5 a.p i.val < 24 := by rw [← p1]; exact (π i).isLt
  obtain ⟨hlt, hM⟩ := edg_spec c.parts.1
  have tb (i j : Label) : A.tab ((π.trans σ) i) ((π.trans σ) j) = tabOf G.A (π i) (π j) := c.hσ _ _
  have sy (i j : Label) : A.tab i j = A.tab j i := A.mask_sym i j
  have mvp (p : Label × Label) : mv a.p (32 * p.1.val + p.2.val) = cp (f5 a.p p.1.val) (f5 a.p p.2.val) := by
    show cp (f5 a.p ((32 * p.1.val + p.2.val) / 32)) (f5 a.p ((32 * p.1.val + p.2.val) % 32)) = _
    rw [show (32 * p.1.val + p.2.val) / 32 = p.1.val by omega, show (32 * p.1.val + p.2.val) % 32 = p.2.val by omega]
  have sideB' : ∀ p ∈ sideB, 0.60 ≤ prod Y ((π.trans σ) p.1) ((π.trans σ) p.2) ∧ A.tab ((π.trans σ) p.1) ((π.trans σ) p.2) = true := by
    intro p hp
    obtain ⟨e, -, h⟩ := (zip_spec a3).1 _ (by rw [sB_eq]; exact List.mem_map_of_mem hp)
    simp only [Bool.and_eq_true, beq_iff, blt_iff] at h
    obtain ⟨he, h1, h2, h3⟩ := h
    obtain ⟨q1, q2⟩ := c.edge_pair he (pl p.1) (pl p.2) (h3.trans (mvp p))
    rw [pv, pv] at q1 q2
    refine ⟨?_, (tb _ _).trans q2⟩
    have := hbd e he h1; rw [q1] at this; exact this
  have sideO' : ∀ p ∈ sideO, 0.57 ≤ prod Y ((π.trans σ) p.1) ((π.trans σ) p.2) ∧ A.tab ((π.trans σ) p.1) ((π.trans σ) p.2) = true := by
    intro p hp
    obtain ⟨e, -, h⟩ := (zip_spec a4).1 _ (by rw [sO_eq]; exact List.mem_map_of_mem hp)
    simp only [Bool.and_eq_true, beq_iff, blt_iff] at h
    obtain ⟨he, h2, h3⟩ := h
    obtain ⟨q1, q2⟩ := c.edge_pair he (pl p.1) (pl p.2) (h3.trans (mvp p))
    rw [pv, pv] at q1 q2
    refine ⟨?_, (tb _ _).trans q2⟩
    have := hall e he h2; rw [q1] at this; exact this
  have side1 : ∀ i j, (i, j) ∈ sideB ++ sideO → A.tab ((π.trans σ) i) ((π.trans σ) j) = true := by
    intro i j h
    rcases List.mem_append.mp h with h | h
    exacts [(sideB' _ h).2, (sideO' _ h).2]
  -- the quadrilaterals
  have quad : ∀ q ∈ quads,
      (A.tab ((π.trans σ) q.1) ((π.trans σ) q.2.2.1) = true ∧ A.tab ((π.trans σ) q.2.1) ((π.trans σ) q.2.2.2) = false ∧
        Convex4 Y ((π.trans σ) q.1) ((π.trans σ) q.2.1) ((π.trans σ) q.2.2.1) ((π.trans σ) q.2.2.2)) ∨
      (A.tab ((π.trans σ) q.2.1) ((π.trans σ) q.2.2.2) = true ∧ A.tab ((π.trans σ) q.1) ((π.trans σ) q.2.2.1) = false ∧
        Convex4 Y ((π.trans σ) q.2.1) ((π.trans σ) q.1) ((π.trans σ) q.2.2.2) ((π.trans σ) q.2.2.1)) := by
    rintro ⟨i, p, j, q⟩ hq
    obtain ⟨k, hk, hd⟩ := quads_eq _ hq
    have li := i.isLt; have lp := p.isLt; have lj := j.isLt; have lq := q.isLt
    obtain ⟨e, he, m1, hm1, m2, hm2, h⟩ := quad_spec (by omega) (by omega) (by omega) (by omega) (allB_spec a5 k hk) hd
    have na (x y : Label) (h : adj G.A (f5 a.p x.val) (f5 a.p y.val) = false) : A.tab ((π.trans σ) x) ((π.trans σ) y) = false := by
      rw [tb, tab_adj, p1, p1]; exact h
    rw [← haw] at hm1 hm2
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left
      obtain ⟨-, q2⟩ := c.edge_pair he (pl i) (pl j) h1
      have c1 := c.two_corners h12 hs (pl i) (pl j) (pl p) (pl q) hm1 h3
      have c2 := c.two_corners h12 hs (pl j) (pl i) (pl p) (pl q) hm2 h4
      rw [pv, pv] at q2
      rw [pv, pv, pv, pv] at c1 c2
      exact ⟨(tb _ _).trans q2, na _ _ h2, c1, c2⟩
    · right
      obtain ⟨-, q2⟩ := c.edge_pair he (pl p) (pl q) h1
      have c1 := c.two_corners h12 hs (pl p) (pl q) (pl i) (pl j) hm1 h3
      have c2 := c.two_corners h12 hs (pl q) (pl p) (pl i) (pl j) hm2 h4
      rw [pv, pv] at q2
      rw [pv, pv, pv, pv] at c1 c2
      exact ⟨(tb _ _).trans q2, na _ _ h2, c1, c2⟩
  refine ⟨π.trans σ, ⟨?_, ?_, ?_⟩, fun p hp => (sideB' p hp).1, fun p hp => (sideO' p hp).1, ?_⟩
  · rintro i j (h | h)
    · exact side1 _ _ h
    · rw [sy]; exact side1 _ _ h
  · intro i j h
    rw [tb] at h
    obtain ⟨e, he, h⟩ := (hM _ _).mp h
    have k := allB_spec a2 e he
    refine KP_spec i j ?_
    rcases h with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, p2, p2] at k; exact k
    · rw [e1, e2, p2, p2, cp_comm] at k; exact k
  · intro q hq
    rcases quad q hq with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ <;> rw [h1, h2] <;> rfl
  · intro q hq
    rcases quad q hq with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨fun _ => h3, fun h => by rw [h2] at h; exact absurd h (by decide)⟩
    · exact ⟨fun h => by rw [h2] at h; exact absurd h (by decide), fun _ => h3⟩
end Ctx

theorem full_lo : ∀ e < 66, rg 0 e = 0 := by decide
theorem full_hi : ∀ e < 66, rg 0x191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919191919 e = 25 := by decide

theorem specials_fix : T24.specials.all (fun p => p.2.all fun b => fixOK b.R) = true := by decide +kernel

/-- **A37 to A42** from the soundness of the angular program. -/
theorem s42 (snd : AngSound) (h09 : S09) (h11 : S11) (h12 : S12) (h16 : S16) (h17 : S17) : S42 := by
  rintro Y hY A ⟨i, hi, σ₀, hσ₀⟩
  let σ := σ₀.symm
  have hσ : ∀ i' j, A.tab (σ i') (σ j) = tabOf (T24.keyAt i) i' j := fun x y => by
    rw [hσ₀]; simp [σ]
  rcases T24.angular_split i hi with h | h
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
    obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := T24.plains_keys p hp
    have k8 := List.all_eq_true.mp plainsOK p hp
    rw [Bool.and_eq_true, List.isEmpty_iff] at k8
    refine (snd p.2 (plains_closed.mem p hp) (by unfold fixOK mfixOK codesOK; rw [k8.2, k5, k6]; rfl) k8.1 Y hY A σ (fun i j => by rw [k1]; exact hσ i j)
      ⟨fun e he => by rw [k2, k3, full_lo e he, full_hi e he]; omega, fun e he => ?_, fun e he h => absurd h (by rw [k3, full_hi e he]; norm_num), by rw [k5]; simp, by rw [k6]; simp, .inl k7, .inl ⟨k8.2, k4⟩⟩).elim
    have hr := base_range h09 h11 hY k8.1 (σ := σ) (A := A) (fun i j => by rw [k1]; exact hσ i j) he
    rw [k2, k3, full_lo e he, full_hi e he, node_0, node_25]
    exact ⟨hr.1.le, hr.2.le⟩
  · obtain ⟨G, bs, -, k2, k3, p, hp, k4, k5⟩ := c21 i h
    have c : Ctx Y A G bs σ := ⟨snd, h09, h11, h16, h17, hY, k3, fun b hb => by
      have : b.R.A = T24.keyAt p.1 ∧ Closed b ∧ fixOK b.R = true := ⟨T24.specials_keys p hp b (k5 ▸ hb), (specials_closed.mem p hp).mem b (k5 ▸ hb),
        List.all_eq_true.mp (List.all_eq_true.mp specials_fix p hp) b (k5 ▸ hb)⟩
      rwa [k4, k2] at this, fun i j => by rw [← k2]; exact hσ i j⟩
    exact c.label h12
end
end P24.Ang
