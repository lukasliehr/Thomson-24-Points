import P24.WalkSep
/-! # A flip keeps the property that induced cycles separate: the two crossing cases -/
namespace P24.Walk
open Finset Hull24
section
variable {T : AdjTable} {y z p q : Vertex} (F : FlipAt T y z p q)
include F
/-- the cycle passes the new edge -/
theorem FlipAt.across {s : Finset Vertex} (r : RingSet (flpT T y z p q) s) (hp : p ∈ s) (hq : q ∈ s) :
    ¬Linked (flpT T y z p q) (univ \ s) := by
  classical
  intro lk
  have m := F.m
  obtain ⟨⟨yp, zp⟩, yq, zq⟩ := F.nb
  obtain ⟨n1, n2, n3, n4, n5⟩ := F.nes
  have rpq : flpT T y z p q p q = true := F.iff.mpr (.inr (.inl ⟨rfl, rfl⟩))
  have out (x : Vertex) (h1 : T x p = true) (h2 : T x q = true) (xs : x ∈ s) (t1 : ¬Two y z q x) (t2 : ¬Two y z x p) : False := by
    have := r.2.2 p hp q hq x xs rpq (F.iff.mpr (.inl ⟨m.rev h2, t1⟩))
    rw [F.iff.mpr (.inl ⟨h1, t2⟩)] at this; exact absurd this (by simp)
  have hy : y ∉ s := fun k => out y yp yq k (by unfold Two; rintro (h | h); exacts [n2 h.1.symm, n4 h.1.symm]) (by unfold Two; rintro (h | h); exacts [n3 h.2.symm, n1 h.2.symm])
  have hz : z ∉ s := fun k => out z zp zq k (by unfold Two; rintro (h | h); exacts [n2 h.1.symm, n4 h.1.symm]) (by unfold Two; rintro (h | h); exacts [n3 h.2.symm, n1 h.2.symm])
  obtain ⟨C, sub, rC, lC, yC, zC⟩ := F.cycle (K := univ \ s) (by simpa using hy) (by simpa using hz) (by simpa using hp) (by simpa using hq) (by
    intro P cl py
    refine lk P (fun a b ha hb e pa => ?_) y (by simpa using hy) py z (by simpa using hz)
    rcases F.iff.mp e with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact cl a ha b hb h.1 h.2 pa
    · exact absurd hp (by simpa using ha)
    · exact absurd hq (by simpa using ha))
  have off {x : Vertex} (hx : x ∈ s) : x ∈ univ \ C := by
    rw [mem_sdiff]; exact ⟨mem_univ _, fun k => by have := sub k; simp [hx] at this⟩
  obtain ⟨P, cl, ⟨i, hi, pi⟩, j, hj, pj⟩ := F.cut rC
  have ne : ¬(P p ↔ P q) := by
    intro h
    by_cases pp : P p
    · exact pj (F.same rC lC yC zC cl pp (h.mp pp) j hj)
    · exact F.same rC lC yC zC (closed_not m cl) pp (fun k => pp (h.mpr k)) i hi pi
  -- the part of the cycle on the side of `p`
  let X := s.filter fun v => (P v ↔ P p)
  have pX : p ∈ X := mem_filter.mpr ⟨hp, Iff.rfl⟩
  have qX : q ∉ X := fun k => ne (mem_filter.mp k).2.symm
  have inX (v : Vertex) (hv : v ∈ X) : hood T v ∩ X = hood T v ∩ s := by
    obtain ⟨h1, h2⟩ := mem_filter.mp hv
    ext w; rw [mem_inter, mem_inter, mem_filter, hood_mem]
    refine ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, ?_⟩⟩
    exact Iff.trans ⟨cl w v (off h.2) (off h1) (m.rev h.1), cl v w (off h1) (off h.2) h.1⟩ h2
  have two (v : Vertex) (hv : v ∈ X) (h : v ≠ p) : (hood T v ∩ X).card = 2 := by
    have vs := (mem_filter.mp hv).1
    rw [inX v hv, ← F.hood_ne (fun e => hy (e ▸ vs)) (fun e => hz (e ▸ vs)) h (fun e => qX (e ▸ hv))]
    exact r.2.1 v vs
  have one : (hood T p ∩ X).card = 1 := by
    rw [inX p pX]
    have e : hood (flpT T y z p q) p ∩ s = insert q (hood T p ∩ s) := by
      ext w; rw [mem_inter, mem_insert, mem_inter, hood_mem, hood_mem, F.iff]
      constructor
      · rintro ⟨h | h | h, hw⟩
        · exact .inr ⟨h.1, hw⟩
        · exact .inl h.2
        · exact absurd h.1 F.ne
      · rintro (rfl | ⟨h, hw⟩)
        · exact ⟨.inr (.inl ⟨rfl, rfl⟩), hq⟩
        · exact ⟨.inl ⟨h, by unfold Two; rintro (h | h); exacts [n1 h.1.symm, n3 h.1.symm]⟩, hw⟩
    have := r.2.1 p hp
    rw [e, card_insert_of_notMem (by simp [F.pq])] at this; omega
  obtain ⟨k, hk⟩ := m.degree_even X
  rw [← add_sum_erase _ _ pX, one, sum_congr rfl fun v hv => two v (mem_erase.mp hv).2 (mem_erase.mp hv).1] at hk
  simp only [sum_const, smul_eq_mul] at hk
  omega
/-- facts at an end of the chord -/
theorem FlipAt.chord {s : Finset Vertex} (r : RingSet (flpT T y z p q) s) (hz : z ∈ s) (hy : y ∈ s) (hp : p ∉ s) (hq : q ∉ s) {a b : Vertex} (ha : a ∈ s) (hb : b ∈ s) :
    flpT T y z p q a b = true ↔ T a b = true ∧ ¬Two y z a b := by
  rw [F.iff]; constructor
  · rintro (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [h, absurd ha hp, absurd ha hq]
  · exact .inl
/-- the ends of the chord lie on different cycles -/
theorem FlipAt.apart {s : Finset Vertex} (r : RingSet (flpT T y z p q) s) (hy : y ∈ s) (hz : z ∈ s) (hp : p ∉ s) (hq : q ∉ s)
    (no : ∃ P : Vertex → Prop, (∀ a ∈ s, ∀ b ∈ s, T a b = true → ¬Two y z a b → P a → P b) ∧ P y ∧ ¬P z) :
    ¬Linked (flpT T y z p q) (univ \ s) := by
  classical
  intro lk
  have m := F.m
  have ch {a b : Vertex} (ha : a ∈ s) (hb : b ∈ s) := F.chord r hz hy hp hq ha hb
  let Q (v : Vertex) : Prop := ∀ P : Vertex → Prop, (∀ a ∈ s, ∀ b ∈ s, T a b = true → ¬Two y z a b → P a → P b) → P y → P v
  have Qy : Q y := fun P _ h => h
  have Qz : ¬Q z := fun k => by obtain ⟨P, h1, h2, h3⟩ := no; exact h3 (k P h1 h2)
  have Qc : ∀ a ∈ s, ∀ b ∈ s, T a b = true → ¬Two y z a b → Q a → Q b := fun a ha b hb e n k P h1 h2 => h1 a ha b hb e n (k P h1 h2)
  let C := s.filter Q
  have yC : y ∈ C := mem_filter.mpr ⟨hy, Qy⟩
  have zC : z ∉ C := fun k => Qz (mem_filter.mp k).2
  have nt {a b : Vertex} (ha : a ∈ C) (hb : b ∈ C) : ¬Two y z a b := by
    rintro (⟨-, rfl⟩ | ⟨rfl, -⟩); exacts [zC hb, zC ha]
  have rC : RingSet T C := by
    refine ⟨⟨y, yC⟩, fun i hi => ?_, fun i hi j hj k hk a b => ?_⟩
    · obtain ⟨h1, h2⟩ := mem_filter.mp hi
      rw [← r.2.1 i h1]; congr 1; ext w
      simp only [mem_inter, hood_mem]
      constructor
      · rintro ⟨h, hw⟩; exact ⟨(ch h1 (mem_filter.mp hw).1).mpr ⟨h, nt hi hw⟩, (mem_filter.mp hw).1⟩
      · rintro ⟨h, hw⟩
        have := (ch h1 hw).mp h
        exact ⟨this.1, mem_filter.mpr ⟨hw, Qc i h1 w hw this.1 this.2 h2⟩⟩
    · have s1 := (mem_filter.mp hi).1; have s2 := (mem_filter.mp hj).1; have s3 := (mem_filter.mp hk).1
      have := r.2.2 i s1 j s2 k s3 ((ch s1 s2).mpr ⟨a, nt hi hj⟩) ((ch s2 s3).mpr ⟨b, nt hj hk⟩)
      by_contra c
      rw [(ch s3 s1).mpr ⟨by simpa using c, nt hk hi⟩] at this; exact absurd this (by simp)
  have lC : Linked T C := by
    intro P cl a ha pa b hb
    have clP : ∀ a ∈ s, ∀ b ∈ s, T a b = true → ¬Two y z a b → (Q a ∧ P a) → (Q b ∧ P b) := fun a ha b hb e n k => by
      have := Qc a ha b hb e n k.1
      exact ⟨this, cl a b (mem_filter.mpr ⟨ha, k.1⟩) (mem_filter.mpr ⟨hb, this⟩) e k.2⟩
    have clN : ∀ a ∈ s, ∀ b ∈ s, T a b = true → ¬Two y z a b → (Q a ∧ ¬P a) → (Q b ∧ ¬P b) := fun a ha b hb e n k => by
      have := Qc a ha b hb e n k.1
      exact ⟨this, fun h => k.2 (cl b a (mem_filter.mpr ⟨hb, this⟩) (mem_filter.mpr ⟨ha, k.1⟩) (m.rev e) h)⟩
    have py : P y := by
      by_contra n
      exact ((mem_filter.mp ha).2 _ clN ⟨Qy, n⟩).2 pa
    exact ((mem_filter.mp hb).2 _ clP ⟨Qy, py⟩).2
  have pC : p ∉ C := fun k => hp (mem_filter.mp k).1
  have qC : q ∉ C := fun k => hq (mem_filter.mp k).1
  have key (P : Vertex → Prop) (cl : ClosedOn T (univ \ C) P) (pz : P z) (j : Vertex) (hj : j ∉ C) (pj : ¬P j) : False := by
    have h1 : P p := cl z p (by simpa using zC) (by simpa using pC) F.nb.1.2 pz
    have h2 : P q := cl z q (by simpa using zC) (by simpa using qC) F.nb.2.2 pz
    have : ∃ x, T y x = true ∧ x ∉ C ∧ ¬P x := by
      by_contra n
      push Not at n
      have cl' : ClosedOn T (support T \ C) P := by rw [F.full]; exact cl
      exact pj (m.reach_out rC lC (by rw [F.full]; exact F.conn) yC cl' n j (by rw [F.full]; simpa using hj))
    obtain ⟨x, yx, xC, px⟩ := this
    have xs : x ∉ s := fun k => xC (mem_filter.mpr ⟨k, Qc y hy x k yx (by
      rintro (⟨-, rfl⟩ | ⟨h, -⟩); exacts [px pz, F.nes.2.2.2.2 h]) Qy⟩)
    have cl' : ClosedOn T (univ \ s) P := fun a b ha hb => cl a b (by simp [C] at ha ⊢; tauto) (by simp [C] at hb ⊢; tauto)
    exact px (lk P (F.lift cl' fun _ _ => ⟨fun _ => h2, fun _ => h1⟩) p (by simpa using hp) h1 x (by simpa using xs))
  obtain ⟨P, cl, ⟨i, hi, pi⟩, j, hj, pj⟩ := F.cut rC
  by_cases pz : P z
  · exact key P cl pz j hj pj
  · exact key _ (closed_not m cl) pz i hi (fun k => k pi)
end
end P24.Walk
