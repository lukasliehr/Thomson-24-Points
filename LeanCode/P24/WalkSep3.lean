import P24.WalkSep2
/-! # A flip keeps the property that induced cycles separate: a chord of a cycle -/
namespace P24.Walk
open Finset Hull24
section
variable {T : AdjTable} {y z p q : Vertex} (F : FlipAt T y z p q)
include F
/-- the three regions of a cycle `s` with the chord `y z`; `a`, `b` are the vertices opposite to the chord,
`y1`, `y2` the neighbours of `y` on the cycle -/
theorem FlipAt.regions {s C C' : Finset Vertex} {y1 y2 a b : Vertex} (hp : p ∉ s) (hq : q ∉ s)
    (ab : (a = p ∧ b = q) ∨ (a = q ∧ b = p)) (sC : C ⊆ s) (sC' : C' ⊆ s)
    (e : ∀ w, T y w = true → w ∈ s → w = z ∨ w = y1 ∨ w = y2) (h1z : y1 ≠ z) (hy1 : T y y1 = true) (h21 : T y2 y1 = false)
    (y1C : y1 ∈ C) (y2C : y2 ∉ C) (y1C' : y1 ∉ C')
    {P Q : Vertex → Prop} (clP : ClosedOn T (univ \ C) P) (clQ : ClosedOn T (univ \ C') Q)
    (Pa : P a) (Pb : ¬P b) (P2 : ¬P y2) (Qa : Q a) (Qb : ¬Q b) (lk : Linked (flpT T y z p q) (univ \ s)) : False := by
  have m := F.m
  have as' : a ∉ s := by rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have bs : b ∉ s := by rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have ya : T y a = true ∧ a ≠ z := by rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [⟨F.nb.1.1, F.nes.2.2.1.symm⟩, ⟨F.nb.2.1, F.nes.2.2.2.1.symm⟩]
  have yb : T y b = true ∧ b ≠ z := by rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [⟨F.nb.2.1, F.nes.2.2.2.1.symm⟩, ⟨F.nb.1.1, F.nes.2.2.1.symm⟩]
  have un {K : Finset Vertex} {v : Vertex} (h : v ∉ K) : v ∈ univ \ K := by simpa using h
  have E := m.erase_linked (m.link y) (fun _ h => m.link_reg h) (hood_mem.mpr F.yz)
  have inE {v : Vertex} (h : T y v = true ∧ v ≠ z) : v ∈ (hood T y).erase z := mem_erase.mpr ⟨h.2, hood_mem.mpr h.1⟩
  have outE {v : Vertex} (h : v ∈ (hood T y).erase z) : T y v = true ∧ v ≠ z := ⟨hood_mem.mp (mem_erase.mp h).2, (mem_erase.mp h).1⟩
  have inC {v : Vertex} (h : v ∈ (hood T y).erase z) (k : v ∈ C) : v = y1 := by
    rcases e v (outE h).1 (sC k) with rfl | rfl | rfl; exacts [absurd rfl (outE h).2, rfl, absurd k y2C]
  have inC' {v : Vertex} (h : v ∈ (hood T y).erase z) (k : v ∈ C') : v = y2 := by
    rcases e v (outE h).1 (sC' k) with rfl | rfl | rfl; exacts [absurd rfl (outE h).2, absurd k y1C', rfl]
  -- the side of `a` of the second cycle contains `y1`
  have Q1 : Q y1 := by
    by_contra n
    have off {v : Vertex} (h : v ∈ (hood T y).erase z) (k : P v) : v ∉ C' := fun c => by rw [inC' h c] at k; exact P2 k
    exact (E (fun v => v ∉ C ∧ P v ∧ Q v) (by
      intro v w hv hw vw ⟨h1, h2, h3⟩
      have wC : w ∉ C := fun c => by
        rw [inC hw c] at vw
        exact n (clQ v y1 (un (off hv h2)) (un y1C') vw h3)
      have pw := clP v w (un h1) (un wC) vw h2
      exact ⟨wC, pw, clQ v w (un (off hv h2)) (un (off hw pw)) vw h3⟩) a (inE ya) ⟨fun k => as' (sC k), Pa, Qa⟩ y1 (inE ⟨hy1, h1z⟩)).1 y1C
  -- a neighbour of `y1` between the two neighbours of `y`
  have : ∃ x, T x y1 = true ∧ x ∉ s ∧ ¬P x := by
    by_contra n
    push Not at n
    exact (E (fun v => v ∉ C ∧ ¬P v) (by
      intro v w hv hw vw ⟨h1, h2⟩
      have wC : w ∉ C := fun c => by
        rw [inC hw c] at vw
        by_cases vs : v ∈ s
        · rcases e v (outE hv).1 vs with rfl | rfl | rfl
          · exact (outE hv).2 rfl
          · exact h1 y1C
          · rw [h21] at vw; exact absurd vw (by simp)
        · exact h2 (n v vw vs)
      exact ⟨wC, closed_not m clP v w (un h1) (un wC) vw h2⟩) b (inE yb) ⟨fun k => bs (sC k), Pb⟩ y1 (inE ⟨hy1, h1z⟩)).1 y1C
  obtain ⟨x, x1, xs, px⟩ := this
  have qx : Q x := clQ y1 x (un y1C') (un fun k => xs (sC' k)) (m.rev x1) Q1
  have cl' : ClosedOn T (univ \ s) fun v => P v ∨ ¬Q v := by
    intro v w hv hw vw h
    have hv' : v ∉ s := by simpa using hv
    have hw' : w ∉ s := by simpa using hw
    rcases h with h | h
    · exact .inl (clP v w (un fun k => hv' (sC k)) (un fun k => hw' (sC k)) vw h)
    · exact .inr (closed_not m clQ v w (un fun k => hv' (sC' k)) (un fun k => hw' (sC' k)) vw h)
  have pq : ∀ v, v = p ∨ v = q → (P v ∨ ¬Q v) := by
    intro v hv
    have : v = a ∨ v = b := by
      rcases ab with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact hv.imp (·.trans ha.symm) (·.trans hb.symm)
      · exact hv.symm.imp (·.trans ha.symm) (·.trans hb.symm)
    rcases this with rfl | rfl; exacts [.inl Pa, .inr Qb]
  exact (lk _ (F.lift cl' fun _ _ => ⟨fun _ => pq q (.inr rfl), fun _ => pq p (.inl rfl)⟩) p (un hp) (pq p (.inl rfl)) x (un xs)).elim px (fun h => h qx)
theorem FlipAt.theta {s : Finset Vertex} (r : RingSet (flpT T y z p q) s) (hy : y ∈ s) (hz : z ∈ s) (hp : p ∉ s) (hq : q ∉ s)
    (reach : ∀ P : Vertex → Prop, (∀ a ∈ s, ∀ b ∈ s, T a b = true → ¬Two y z a b → P a → P b) → P y → P z) :
    ¬Linked (flpT T y z p q) (univ \ s) := by
  classical
  intro lk
  have m := F.m
  have yz := F.nes.2.2.2.2
  have ch {a b : Vertex} (ha : a ∈ s) (hb : b ∈ s) := F.chord r hz hy hp hq ha hb
  obtain ⟨C, sC, rC, lC, yC, zC⟩ := F.cycle hy hz hp hq reach
  -- the neighbours of `y`
  obtain ⟨y1, y2, n12, e⟩ := card_eq_two.mp (r.2.1 y hy)
  have me (w : Vertex) : (T y w = true ∧ ¬Two y z y w) ∧ w ∈ s ↔ w = y1 ∨ w = y2 := by
    have : w ∈ hood (flpT T y z p q) y ∩ s ↔ w = y1 ∨ w = y2 := by rw [e]; simp
    rw [← this, mem_inter, hood_mem]
    exact and_congr_left fun hw => (ch hy hw).symm
  have ty {w : Vertex} (h : ¬Two y z y w) : w ≠ z := fun k => h (.inl ⟨rfl, k⟩)
  have ty' {w : Vertex} (h : w ≠ z) : ¬Two y z y w := by rintro (⟨-, k⟩ | ⟨k, -⟩); exacts [h k, yz k]
  have all (w : Vertex) (h : T y w = true) (hw : w ∈ s) : w = z ∨ w = y1 ∨ w = y2 := by
    by_cases k : w = z
    · exact .inl k
    · exact .inr ((me w).mp ⟨⟨h, ty' k⟩, hw⟩)
  -- one of them lies on the first cycle
  wlog y1C : y1 ∈ C generalizing y1 y2 with W
  · have : z ∈ hood T y ∩ C := by simp [F.yz, zC]
    obtain ⟨w, wz, k⟩ := other_of_pair (rC.2.1 y yC) this
    have hw : w ∈ hood T y ∩ C := by rw [k]; simp
    rw [mem_inter, hood_mem] at hw
    have y2C : y2 ∈ C := by
      rcases all w hw.1 (sC hw.2) with rfl | rfl | rfl
      exacts [absurd rfl wz, absurd hw.2 y1C, hw.2]
    exact W y2 y1 n12.symm (by rw [e, pair_comm]) (fun w => (me w).trans or_comm) (fun w h hw => (all w h hw).imp id Or.symm) y2C
  have h1 := (me y1).mpr (.inl rfl)
  have h2 := (me y2).mpr (.inr rfl)
  have h1z := ty h1.1.2
  have h2z := ty h2.1.2
  have y2C : y2 ∉ C := fun k => by
    have : ({z, y1, y2} : Finset Vertex) ⊆ hood T y ∩ C := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx; rw [mem_inter, hood_mem]
      rcases hx with rfl | rfl | rfl; exacts [⟨F.yz, zC⟩, ⟨h1.1.1, y1C⟩, ⟨h2.1.1, k⟩]
    have := card_le_card this
    rw [rC.2.1 y yC, card_eq_three.mpr ⟨z, y1, y2, h1z.symm, h2z.symm, n12, rfl⟩] at this; omega
  have h12 : T y2 y1 = false := by
    by_contra k
    have n1 : y1 ≠ y := (m.distinct h1.1.1).symm
    have n2 : y2 ≠ y := (m.distinct h2.1.1).symm
    have t : flpT T y z p q y1 y2 = true := (ch h1.2 h2.2).mpr ⟨m.rev (by simpa using k), by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [n1 h, h1z h]⟩
    have := r.2.2 y hy y1 h1.2 y2 h2.2 ((ch hy h1.2).mpr h1.1) t
    rw [(ch h2.2 hy).mpr ⟨m.rev h2.1.1, by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [n2 h, h2z h]⟩] at this; exact absurd this (by simp)
  -- the rest of the cycle joins the ends of the chord, too
  let K := (s \ C) ∪ {y, z}
  have memK (v : Vertex) : v ∈ K ↔ (v ∈ s ∧ v ∉ C) ∨ v = y ∨ v = z := by simp [K]; tauto
  have Ks {v : Vertex} (h : v ∈ K) : v ∈ s := by rcases (memK v).mp h with h | rfl | rfl; exacts [h.1, hy, hz]
  have K2 (v : Vertex) (hv : v ∈ s) (nC : v ∉ C) (w : Vertex) (hw : w ∈ s) (vw : T v w = true) : w ∈ K := by
    rw [memK]
    by_contra n
    push Not at n
    have wC := n.1 hw
    have sub : hood T w ∩ C ⊆ hood (flpT T y z p q) w ∩ s := by
      intro x hx
      rw [mem_inter, hood_mem] at hx ⊢
      exact ⟨(ch hw (sC hx.2)).mpr ⟨hx.1, by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [n.2.1 h, n.2.2 h]⟩, sC hx.2⟩
    have := eq_of_subset_of_card_le sub (by rw [r.2.1 w hw, rC.2.1 w wC])
    have k : v ∈ hood (flpT T y z p q) w ∩ s := mem_inter.mpr ⟨hood_mem.mpr ((ch hw hv).mpr ⟨m.rev vw, by rintro (⟨h, -⟩ | ⟨h, -⟩); exacts [n.2.1 h, n.2.2 h]⟩), hv⟩
    rw [← this, mem_inter] at k; exact nC k.2
  obtain ⟨C', sC', rC', lC', yC', zC'⟩ := F.cycle (K := K) ((memK y).mpr (.inr (.inl rfl))) ((memK z).mpr (.inr (.inr rfl)))
    (fun k => hp (Ks k)) (fun k => hq (Ks k)) (by
    intro P cl py
    by_contra pz
    let X := K.filter P
    have yX : y ∈ X := mem_filter.mpr ⟨(memK y).mpr (.inr (.inl rfl)), py⟩
    have zX : z ∉ X := fun k => pz (mem_filter.mp k).2
    have inX (v : Vertex) (hv : v ∈ X) : hood T v ∩ X = (hood (flpT T y z p q) v ∩ s).filter (· ∈ K) := by
      obtain ⟨h1, h2⟩ := mem_filter.mp hv
      ext w
      rw [mem_filter, mem_inter, mem_inter, hood_mem, hood_mem, mem_filter]
      constructor
      · rintro ⟨h3, h4, h5⟩
        exact ⟨⟨(ch (Ks h1) (Ks h4)).mpr ⟨h3, by rintro (⟨-, h⟩ | ⟨h, -⟩); exacts [pz (h ▸ h5), pz (h ▸ h2)]⟩, Ks h4⟩, h4⟩
      · rintro ⟨⟨h3, h4⟩, h5⟩
        have := (ch (Ks h1) h4).mp h3
        exact ⟨this.1, h5, cl v h1 w h5 this.1 this.2 h2⟩
    have two (v : Vertex) (hv : v ∈ X) (h : v ≠ y) : (hood T v ∩ X).card = 2 := by
      have k := (memK v).mp (mem_filter.mp hv).1
      have k : v ∈ s ∧ v ∉ C := by
        rcases k with k | k | k; exacts [k, absurd k h, absurd (k ▸ hv) zX]
      rw [inX v hv, filter_true_of_mem, r.2.1 v k.1]
      intro w hw; rw [mem_inter, hood_mem] at hw
      exact K2 v k.1 k.2 w hw.2 ((ch k.1 hw.2).mp hw.1).1
    have one : (hood T y ∩ X).card = 1 := by
      rw [inX y yX, e, card_eq_one]
      refine ⟨y2, ?_⟩
      ext w; rw [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, h⟩
        · rcases (memK w).mp h with h | h | h
          exacts [absurd y1C h.2, absurd h (m.distinct h1.1.1).symm, absurd h h1z]
        · rfl
      · rintro rfl; exact ⟨.inr rfl, (memK w).mpr (.inl ⟨h2.2, y2C⟩)⟩
    obtain ⟨k, hk⟩ := m.degree_even X
    rw [← add_sum_erase _ _ yX, one, sum_congr rfl fun v hv => two v (mem_erase.mp hv).2 (mem_erase.mp hv).1] at hk
    simp only [sum_const, smul_eq_mul] at hk
    omega)
  have y1C' : y1 ∉ C' := fun k => by
    rcases (memK y1).mp (sC' k) with h | h | h
    exacts [h.2 y1C, (m.distinct h1.1.1).symm h, h1z h]
  obtain ⟨P, cP, ⟨i, hi, pi⟩, j, hj, pj⟩ := F.cut rC
  obtain ⟨Q, cQ, ⟨i', hi', qi⟩, j', hj', qj⟩ := F.cut rC'
  -- each cycle separates the two vertices opposite to the chord
  have nP : ¬(P p ↔ P q) := by
    intro h
    by_cases pp : P p
    · exact pj (F.same rC lC yC zC cP pp (h.mp pp) j hj)
    · exact F.same rC lC yC zC (closed_not m cP) pp (fun k => pp (h.mpr k)) i hi pi
  have nQ : ¬(Q p ↔ Q q) := by
    intro h
    by_cases pp : Q p
    · exact qj (F.same rC' lC' yC' zC' cQ pp (h.mp pp) j' hj')
    · exact F.same rC' lC' yC' zC' (closed_not m cQ) pp (fun k => pp (h.mpr k)) i' hi' qi
  have key (P : Vertex → Prop) (cP : ClosedOn T (univ \ C) P) (nP : ¬(P p ↔ P q)) (P2 : ¬P y2) : False := by
    have go (a b : Vertex) (ab : (a = p ∧ b = q) ∨ (a = q ∧ b = p)) (Pa : P a) (Pb : ¬P b) : False := by
      have nQ' : ¬(Q a ↔ Q b) := by rcases ab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [nQ, fun h => nQ h.symm]
      by_cases Qa : Q a
      · exact F.regions hp hq ab sC (fun v hv => Ks (sC' hv)) all h1z h1.1.1 h12 y1C y2C y1C' cP cQ Pa Pb P2 Qa (fun k => nQ' ⟨fun _ => k, fun _ => Qa⟩) lk
      · have Qb : Q b := by by_contra k; exact nQ' ⟨fun h => absurd h Qa, fun h => absurd h k⟩
        exact F.regions hp hq ab sC (fun v hv => Ks (sC' hv)) all h1z h1.1.1 h12 y1C y2C y1C' cP (closed_not m cQ) Pa Pb P2 Qa (fun k => k Qb) lk
    by_cases Pp : P p
    · exact go p q (.inl ⟨rfl, rfl⟩) Pp fun k => nP ⟨fun _ => k, fun _ => Pp⟩
    · refine go q p (.inr ⟨rfl, rfl⟩) ?_ Pp
      by_contra k; exact nP ⟨fun h => absurd h Pp, fun h => absurd h k⟩
  by_cases P2 : P y2
  · exact key _ (closed_not m cP) (fun h => nP (not_iff_not.mp h)) (fun k => k P2)
  · exact key P cP nP P2
/-- a flip keeps the separation property -/
theorem FlipAt.separates (full : support (flpT T y z p q) = univ) : Separates (flpT T y z p q) := by
  intro s r
  rw [full]
  by_cases h1 : y ∈ s ∧ z ∈ s
  · by_cases hp : p ∈ s
    · exact F.corner r h1.1 h1.2 hp
    by_cases hq : q ∈ s
    · have e : flpT T y z q p = flpT T y z p q := funext fun a => funext fun b => F.iff_swap a b
      rw [← e] at r ⊢
      exact F.swap.corner r h1.1 h1.2 hq
    by_cases re : ∀ P : Vertex → Prop, (∀ a ∈ s, ∀ b ∈ s, T a b = true → ¬Two y z a b → P a → P b) → P y → P z
    · exact F.theta r h1.1 h1.2 hp hq re
    · push Not at re; exact F.apart r h1.1 h1.2 hp hq re
  · by_cases h2 : p ∈ s ∧ q ∈ s
    · exact F.across r h2.1 h2.2
    · exact F.easy r h1 h2
end
end P24.Walk
