import P24.GoodGeom
import P24.GoodRel
import P24.PlanFaces

/-! `Good` for a labelled minimizer (A43). -/

namespace P24.Good
open Finset CaseGeometry Hull24 P24.Term
open scoped RealInnerProductSpace
noncomputable section

variable {Y : Config}

theorem tab_sym (A : Faceted Y) (i j : Label) : A.tab i j = A.tab j i := A.mask_sym i j
theorem tab_ne {A : Faceted Y} {i j : Label} (h : A.tab i j = true) : i ≠ j := by
  rintro rfl
  have := A.mask_loop i
  exact absurd (h.symm.trans this) (by decide)
theorem prod_comm (i j : Label) : prod Y i j = prod Y j i := real_inner_comm _ _

/-! ## Crossing arcs -/
section
variable (A : Faceted Y) (low : Low Y) (h09 : S09) (h10 : S10) (h11 : S11)
include low h09 h10 h11

/-- The opposite corners of two faces at the edge `p q`: the arcs cross if `i·j` is large. -/
theorem crossing {i j p q : Label} (pq : A.tab p q = true) (pi : A.tab p i = true) (pj : A.tab p j = true)
    (qi : A.tab q i = true) (qj : A.tab q j = true) (ne : i ≠ j) (t : 0.509 ≤ prod Y i j)
    (wp : 0.57 ≤ prod Y i p ∨ 0.57 ≤ prod Y j p) (wq : 0.57 ≤ prod Y i q ∨ 0.57 ≤ prod Y j q) : Cross Y i j p q := by
  have cap := h10 Y low
  have f := Plan.s16 h09 h10 Y low A
  have tile {k : Label} (pk : A.tab p k = true) (qk : A.tab q k = true) : {p, q, k} ∈ A.tiles :=
    f (triangle_in_faces A.mask_sym ⟨tab_ne pq, tab_ne qk, (tab_ne pk).symm, pq, qk, (tab_sym A k p).trans pk⟩)
  have opp := A.opposite_sides low.1 (by norm_num : (0:ℝ) ≤ 0.84) cap (tile pi qi) (tile pj qj) (tab_ne pq) (tab_ne pi)
    (tab_ne qi) (tab_ne pj) (tab_ne qj) ne
  have b {k l : Label} (h : A.tab k l = true) : 0.4112 ≤ ⟪Y k, Y l⟫ ∧ ⟪Y k, Y l⟫ ≤ 0.811 :=
    ⟨((h11 Y low A).1 k l h).le, (h09 Y low k l (tab_ne h)).le⟩
  have c {k l : Label} (h : A.tab k l = true) : 0 ≤ ⟪Y k, Y l⟫ ∧ ⟪Y k, Y l⟫ ≤ 0.811 :=
    ⟨le_trans (by norm_num) (b h).1, (b h).2⟩
  have s {k l : Label} (h : A.tab k l = true) : 0.4112 ≤ ⟪Y l, Y k⟫ := (b ((tab_sym A l k).trans h)).1
  obtain ⟨x, y, r, s, h⟩ := P24.Good.cross (low.1.2 i) (low.1.2 j) (low.1.2 p) (low.1.2 q) opp (c qi) (c qj) (c pi) (c pj)
    (c pq) t (wp.elim (fun w => .inr ⟨w, s pj⟩) fun w => .inl ⟨s pi, w⟩)
    (wq.elim (fun w => .inr ⟨w, s qj⟩) fun w => .inl ⟨s qi, w⟩)
  exact ⟨x, y, r, s, h⟩

/-- The products of the two diagonals of a quadrilateral, `i k` an edge of the triangulation. -/
theorem scen (h14 : S14) {i k p q : Label} (ik : A.tab i k = true) (ip : A.tab i p = true) (iq : A.tab i q = true)
    (kp : A.tab k p = true) (kq : A.tab k q = true) (ne : p ≠ q) (wi : 0.57 ≤ prod Y p i) (wk : 0.57 ≤ prod Y p k) :
    Scen (prod Y i k) (prod Y p q) ∨ Scen (prod Y p q) (prod Y i k) := by
  have u0 := ((h11 Y low A).1 i k ik).le
  by_cases v : prod Y p q ≤ 0.509
  · right
    rcases le_total 0.54 (prod Y i k) with h | h
    · exact .inl ⟨v, h⟩
    · exact .inr (.inr ⟨v.trans (by norm_num), u0, h⟩)
  · have v := (not_le.mp v).le
    have c := crossing A low h09 h10 h11 ik ip iq kp kq ne v (.inl wi) (.inl wk)
    obtain ⟨a, b, d⟩ := h14 Y low p q i k ne (tab_ne ik) (tab_ne ip).symm (tab_ne kp).symm (tab_ne iq).symm
      (tab_ne kq).symm c
    set x := prod Y i k
    set y := prod Y p q
    unfold Scen
    rcases le_total x y with xy | xy
    · left
      by_cases y1 : y ≤ 0.54
      · exact .inr (.inr ⟨by by_contra! h; exact b ⟨h.le.trans xy, h.le⟩, by linarith, y1⟩)
      · have y1 := (not_le.mp y1).le
        by_cases y2 : y ≤ 0.542
        · exact .inr (.inl ⟨by by_contra! h; exact a ⟨by linarith, h.le, by linarith⟩, y1, y2⟩)
        · have y2 := not_le.mp y2
          exact .inl ⟨by by_contra! h; exact d ⟨v, h.le, by linarith⟩, y1⟩
    · right
      by_cases y1 : x ≤ 0.54
      · exact .inr (.inr ⟨by by_contra! h; exact b ⟨h.le, h.le.trans xy⟩, u0, y1⟩)
      · have y1 := (not_le.mp y1).le
        by_cases y2 : x ≤ 0.542
        · exact .inr (.inl ⟨by by_contra! h; exact a ⟨h.le, by linarith, by linarith⟩, y1, y2⟩)
        · have y2 := not_le.mp y2
          exact .inl ⟨by by_contra! h; exact d ⟨h.le, by linarith, by linarith⟩, y1⟩
end

/-! ## The graph in relative labels -/
section
variable {A : Faceted Y} {σ : Equiv.Perm Label}

/-- the diagonal at `g` is an edge of the triangulation -/
def on (A : Faceted Y) (σ : Equiv.Perm Label) (g : Label) : Bool := A.tab (σ g) (σ (mu g 1))

theorem on_four (L : Assigned A.tab σ) (g : Label) : on A σ (mu g 4) = !on A σ g := by
  unfold on
  rw [four_one]
  obtain ⟨q, hq, h⟩ := quad_at g
  have e := L.2.2 q hq
  have s1 := tab_sym A (σ (mu g 1)) (σ g)
  have s2 := tab_sym A (σ (mu g 5)) (σ (mu g 4))
  rcases h with ⟨⟨a, b⟩ | ⟨a, b⟩, ⟨c, d⟩ | ⟨c, d⟩⟩ | ⟨⟨a, b⟩ | ⟨a, b⟩, ⟨c, d⟩ | ⟨c, d⟩⟩ <;> rw [a, b, c, d] at e <;>
    (try simp only [s1, s2] at e) <;> first | exact e | rw [e, Bool.not_not]

theorem edge (L : Assigned A.tab σ) (g c : Label) : A.tab (σ g) (σ (mu g c)) = E (on A σ g) c := by
  unfold E
  by_cases s : S c = true
  · rw [L.1 _ _ (side_of s), s, Bool.true_or]
  · have s := Bool.eq_false_iff.mpr s
    rw [s, Bool.false_or]
    by_cases c1 : c = 1
    · subst c1; rw [beq_self_eq_true, Bool.true_and]; rfl
    · rw [beq_eq_false_iff_ne.mpr c1, Bool.false_and]
      refine Bool.eq_false_iff.mpr fun h => ?_
      exact (L.2.1 _ _ h).elim (no_side s) (no_diag c1)

/-- the same seen from the point `mu g a` -/
theorem via (g a c : Label) : mu (mu g a) (mu (iv a) c) = mu g c := by rw [mu_assoc, iv_mu]

theorem edge_via (L : Assigned A.tab σ) (g a c : Label) :
    A.tab (σ (mu g a)) (σ (mu g c)) = E (on A σ (mu g a)) (mu (iv a) c) := by rw [← edge L, via]

theorem com_card (L : Assigned A.tab σ) (g a : Label) :
    (com A.tab (σ g) (σ (mu g a))).card = cn a (on A σ g) (on A σ (mu g a)) := by
  refine (card_bij (fun c _ => σ (mu g c)) (fun c hc => ?_) (fun x _ y _ e => mu_left_inj g _ _ (σ.injective e))
    fun k hk => ?_).symm
  · have h := (mem_filter.mp hc).2
    rw [← edge L, ← edge_via L, Bool.and_eq_true] at h
    exact mem_inter.mpr ⟨hood_mem.mpr h.1, hood_mem.mpr h.2⟩
  · have e : σ (mu g (mu (iv g) (σ.symm k))) = k := by rw [iv_mu, Equiv.apply_symm_apply]
    refine ⟨mu (iv g) (σ.symm k), mem_filter.mpr ⟨mem_univ _, ?_⟩, e⟩
    rw [← edge L, ← edge_via L, e, Bool.and_eq_true]
    exact ⟨hood_mem.mp (mem_inter.mp hk).1, hood_mem.mp (mem_inter.mp hk).2⟩

theorem es_nonneg (c : Label) : (0:ℝ) ≤ es c := by unfold es; split <;> norm_num
theorem es_low (c : Label) : (5700:ℝ) ≤ es c := by unfold es; split <;> norm_num

theorem strong (L : Labelled A σ) {g c : Label} (h : S c = true) :
    (es c : ℝ) / 10000 ≤ prod Y (σ g) (σ (mu g c)) := by
  have top : (es c : ℝ) ≤ 6000 := by unfold es; split <;> norm_num
  rcases side_low g c h with (h | h) | ⟨e, h | h⟩
  · have := L.boundary _ h; norm_num at this ⊢; linarith
  · have := L.boundary _ h; rw [prod_comm] at this; norm_num at this ⊢; linarith
  · have := L.others _ h; rw [e]; norm_num at this ⊢; linarith
  · have := L.others _ h; rw [prod_comm] at this; rw [e]; norm_num at this ⊢; linarith

theorem strong_via (L : Labelled A σ) {g a c : Label} (h : S (mu (iv a) c) = true) :
    (es (mu (iv a) c) : ℝ) / 10000 ≤ prod Y (σ (mu g a)) (σ (mu g c)) := by
  have := strong L (g := mu g a) h
  rwa [via] at this
end

end
end P24.Good
