import P24.WalkCon
import P24.WalkFlip
/-! # Listed flips, and the end of the traversal -/
namespace P24.Walk
open Finset Hull24
theorem rel_flpT (σ : Equiv.Perm Vertex) (T : AdjTable) (y z p q : Vertex) : rel σ (flpT T (σ y) (σ z) (σ p) (σ q)) = flpT (rel σ T) y z p q := by
  funext i j; simp only [rel, flpT, σ.injective.eq_iff]
theorem Vis.leaf {R : AdjTable} (v : Vis 24 R) : ∃ H, T24.leaf T24.keyAt (word R) (dw R) (nb R) H ≠ 0 := v
section
variable {R : AdjTable}
/-- what a leaf of the traversal contains -/
theorem leaf_split (f : Fam 24 R) {H : ℕ} (h : T24.leaf T24.keyAt (word R) (dw R) (nb R) H ≠ 0) :
    T24.excl T24.keyAt (word R) (dw R) (nb R) H ≠ 0 ∧ ((dset R 7).Nonempty → (dset R 4).card ≤ 3 →
      ∃ H', T24.run (T24.tflp T24.keyAt (nb R) (word R) (dw R) (wd (dset R 5)) (wd (nx7 R)) (dset R 4).card)
        (mb ((dart R).filter fun p => p.2 < p.1) &&& ((T24.flips (dset R 4).card (wd (dset R 5)) (wd (dset R 6)) (ls (dset R 5)) (ls (dset R 6)) 3 (mb (twoC R (dset R 6 ∩ nx7 R))) |||
          T24.flips (dset R 4).card (wd (dset R 5)) (wd (dset R 6)) (ls (dset R 5)) (ls (dset R 6)) 2 (mb (oneC R (dset R 6 ∩ nx7 R) ∩ oneC R (dset R 6 \ (dset R 6 ∩ nx7 R))))) |||
          T24.flips (dset R 4).card (wd (dset R 5)) (wd (dset R 6)) (ls (dset R 5)) (ls (dset R 6)) 1 (mb (twoC R (dset R 6 \ (dset R 6 ∩ nx7 R)))))) H' ≠ 0) := by
  have dg : Dg R := f.toTri.dg
  unfold T24.leaf at h
  beta_reduce at h
  rw [s7_dw dg, s4_dw dg, s6_dw dg, msk_ls, msk_ls, cnt_ls, sev_word f.one7] at h
  by_cases z : dset R 7 = ∅
  · rw [ls_zero.mpr z, ifz_zero] at h
    exact ⟨h, fun k => absurd z k.ne_empty⟩
  rw [ifz_pos (mt ls_zero.mp z)] at h
  by_cases c : (dset R 4).card ≤ 3
  · rw [show Nat.sub (dset R 4).card 3 = 0 from Nat.sub_eq_zero_of_le c, ifz_zero] at h
    unfold T24.flp0 T24.flp at h
    rw [s4_dw dg, s5_dw dg, s6_dw dg, msk_ls, cnt_ls, show Nat.land (wd (dset R 6)) (wd (nx7 R)) = wd (dset R 6 ∩ nx7 R) from wd_and _ _,
      show Nat.sub (wd (dset R 6)) (wd (dset R 6 ∩ nx7 R)) = wd (dset R 6 \ (dset R 6 ∩ nx7 R)) from wd_sub inter_subset_left, twos_word, twos_word,
      show Nat.land (mb (oneC R (dset R 6 ∩ nx7 R))) (mb (oneC R (dset R 6 \ (dset R 6 ∩ nx7 R)))) = _ from mb_and _ _, show Nat.land (word R) T24.LT = _ from word_LT R] at h
    exact ⟨(run_sound (lt_of_le_of_lt Nat.and_le_left (mb_lt _)) h).1, fun _ _ => ⟨_, h⟩⟩
  · rw [ifz_pos (by change (dset R 4).card - 3 ≠ 0; omega)] at h
    exact ⟨h, fun _ k => absurd k c⟩
end
section
variable {R T : AdjTable} {y z p q : Vertex}
theorem flp_core (f : Fam 24 R) (v : Vis 24 R) (A : Adm T) (B : BelowABC T) (F : FlipAt T y z p q) (eR : flpT T y z p q = R) (hy : dgr T y = 7) (hz : dgr T z = 7)
    (hp : dgr T p ≤ 5) (hq : dgr T q ≤ 5) (lt : q < p) (h : T24.has (pats T) (42 + ((if dgr T p = 4 then 1 else 0) + if dgr T q = 4 then 1 else 0)) ≠ 0) :
    Up T (42 + ((if dgr T p = 4 then 1 else 0) + if dgr T q = 4 then 1 else 0)) (r1 T y + r1 T z) (r2 T y + r2 T z) := by
  have hiT : ∀ i, dgr T i ≤ 7 := A.high
  have loT : ∀ i, 4 ≤ dgr T i := A.low
  obtain ⟨d1, d2, d3, d4, d5⟩ := F.dgr'
  rw [eR] at d1 d2 d3 d4 d5
  have lp := loT p; have lq := loT q
  obtain ⟨yp, yq, zp, zq, yz⟩ := F.nes
  have pq := F.ne
  have eT : T = flpT R p q y z := by rw [← eR]; exact F.back.symm
  have cR : hood R p ∩ hood R q = {y, z} := by rw [← eR]; exact F.com'
  have epq : R p q = true := by rw [← eR, F.iff]; exact .inr (.inl ⟨rfl, rfl⟩)
  have eyz : R y z = false := by
    rw [← eR]; simp [flpT]
  have mP {i : Vertex} : i ∈ ({y, z} : Finset Vertex) ↔ i = y ∨ i = z := by simp
  have mE {i : Vertex} : i ∈ ({p, q} : Finset Vertex) ↔ i = p ∨ i = q := by simp
  obtain ⟨pe, m7, m46⟩ := pats_open h
  have two : 2 ≤ num T 7 := by
    rw [num_dset, ← card_pair yz]
    apply card_le_card; intro i hi; rw [mem_dset]; rcases mP.mp hi with rfl | rfl <;> assumption
  have bump : Bump R T {y, z} {p, q} := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [mE, not_or] at hi
      by_cases k : i ∈ ({y, z} : Finset Vertex)
      · rw [if_pos k]; rcases mP.mp k with rfl | rfl; exacts [d1.symm, d2.symm]
      · rw [if_neg k]; rw [mP, not_or] at k; exact (d5 i k.1 k.2 hi.1 hi.2).symm
    · rcases mP.mp hi with rfl | rfl <;> omega
    · rw [disjoint_left]; intro i h1 h2
      rcases mP.mp h1 with rfl | rfl <;> rcases mE.mp h2 with h | h
      exacts [yp h, yq h, zp h, zq h]
    · rcases mE.mp hi with rfl | rfl <;> omega
    · rcases mE.mp hi with rfl | rfl <;> omega
    · rcases mE.mp hi with rfl | rfl <;> omega
    · rcases mP.mp hi with rfl | rfl <;> omega
  have y6 : y ∈ dset R 6 := mem_dset.mpr (by omega)
  have z6 : z ∈ dset R 6 := mem_dset.mpr (by omega)
  have sub6 : ({y, z} : Finset Vertex) ∩ dset R 6 = {y, z} := inter_eq_left.mpr fun i hi => by rcases mP.mp hi with rfl | rfl <;> assumption
  have n7 := bump.num7
  rw [sub6, card_pair yz] at n7
  have n4 : num T 4 = num R 4 + (({p, q} : Finset Vertex) ∩ dset R 5).card := by
    rw [bump.num4, show ({y, z} : Finset Vertex) ∩ dset R 4 = ∅ by
      rw [eq_empty_iff_forall_notMem]; intro i hi; rw [mem_inter, mP, mem_dset] at hi
      rcases hi with ⟨rfl | rfl, h⟩ <;> omega, card_empty, Nat.sub_zero]
    congr 2; ext i; rw [mem_inter, mem_inter, mE, mem_dset, mem_dset]
    refine and_congr_right fun h => ?_
    rcases h with rfl | rfl <;> omega
  have e7 : e77 T = (({y, z} : Finset Vertex) ∩ nx7 R).card + 1 := by
    have e := bump.e77 A.mesh.sym A.mesh.loop f.one7 fun s hs x hx => by
      rw [mem_dset] at hs
      have sy : s ≠ y := fun e => by rw [e] at hs; omega
      have sz : s ≠ z := fun e => by rw [e] at hs; omega
      have xE : x ≠ p ∧ x ≠ q := by rcases mP.mp hx with rfl | rfl; exacts [⟨yp, yq⟩, ⟨zp, zq⟩]
      rw [← eR]; simp [flpT, sy, sz, xE.1, xE.2]
    rw [sub6, ← inter_assoc, sub6] at e
    have c2 : ((({y, z} : Finset Vertex) ×ˢ ({y, z} : Finset Vertex)).filter fun p => T p.1 p.2 = true) = {(y, z), (z, y)} := by
      ext ⟨i, j⟩; simp only [mem_filter, mem_product, mP, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨rfl | rfl, rfl | rfl⟩, h⟩
        · rw [A.mesh.loop] at h; exact absurd h (by simp)
        · exact .inl ⟨rfl, rfl⟩
        · exact .inr ⟨rfl, rfl⟩
        · rw [A.mesh.loop] at h; exact absurd h (by simp)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨.inl rfl, .inr rfl⟩, F.yz⟩
        · exact ⟨⟨.inr rfl, .inl rfl⟩, (A.mesh.sym _ _).trans F.yz⟩
    rw [c2, card_pair (by simp [yz])] at e; omega
  have q48 := has_lt (by rw [pe]; exact cls_lt _ _ _) h
  have three : num T 7 = 3 := by
    have table := T24.patterns_table (num T 4) (num T 7) (e77 T) _ (by omega) two (by omega) (e77_lt A.mesh.sym A.mesh.loop m7) q48 (by rw [← pe]; exact h)
    omega
  have one : num R 7 = 1 := by omega
  obtain ⟨H, w⟩ := v.leaf
  obtain ⟨H', w⟩ := (leaf_split f w).2 (card_pos.mp (by change 0 < num R 7; omega)) (by change num R 4 ≤ 3; omega)
  have k5 : (if dgr T p = 4 then 1 else 0) + (if dgr T q = 4 then 1 else 0) = (({p, q} : Finset Vertex) ∩ dset R 5).card := by
    rw [card_two pq]; simp only [mem_dset]; rw [d3, d4]; simp only [show ∀ x : ℕ, x + 1 = 5 ↔ x = 4 from fun x => by omega]
  have h' := h; rw [k5, pe, three, n4, e7] at h'
  have p5 : dgr R p = 5 ∨ dgr R p = 6 := by omega
  have q5 : dgr R q = 5 ∨ dgr R q = 6 := by omega
  have sym := f.mesh.sym
  obtain ⟨H2, w⟩ := (run_sound (lt_of_le_of_lt Nat.and_le_left (mb_lt _)) w).2 (32 * p.val + q.val) (and_bit.mpr ⟨(mb_bit_at _ (p, q)).mpr (mem_filter.mpr ⟨mem_dart.mpr epq, lt⟩), by
    set I := dset R 6 ∩ nx7 R with hI
    have cI : ({y, z} : Finset Vertex) ∩ nx7 R = {y, z} ∩ I := by rw [hI, ← inter_assoc, sub6]
    rw [cI, card_two yz] at h'
    by_cases yI : y ∈ I <;> by_cases zI : z ∈ I
    · rw [if_pos yI, if_pos zI] at h'
      exact or_bit.mpr (.inl (or_bit.mpr (.inl (flips_mem ((two_iff sym yz cR _).mpr ⟨yI, zI⟩) p5 q5 h' pq))))
    · rw [if_pos yI, if_neg zI] at h'
      exact or_bit.mpr (.inl (or_bit.mpr (.inr (flips_mem (mem_inter.mpr ⟨(one_iff sym cR _).mpr (.inl yI), (one_iff sym cR _).mpr (.inr (mem_sdiff.mpr ⟨z6, zI⟩))⟩) p5 q5 h' pq))))
    · rw [if_neg yI, if_pos zI] at h'
      exact or_bit.mpr (.inl (or_bit.mpr (.inr (flips_mem (mem_inter.mpr ⟨(one_iff sym cR _).mpr (.inr zI), (one_iff sym cR _).mpr (.inl (mem_sdiff.mpr ⟨y6, yI⟩))⟩) p5 q5 h' pq))))
    · rw [if_neg yI, if_neg zI] at h'
      exact or_bit.mpr (.inr (flips_mem ((two_iff sym yz cR _).mpr ⟨mem_sdiff.mpr ⟨y6, yI⟩, mem_sdiff.mpr ⟨z6, zI⟩⟩) p5 q5 h' pq))⟩)
  obtain ⟨H3, w⟩ := tflp_sound sym f.mesh.loop epq yz eyz cR f.high (by rw [← eT]; exact hiT) (by rw [← eT]; exact hy) (by rw [← eT]; exact hz) (by rw [← eT]; exact F.yz)
    (by rw [← eT]; exact F.com) w
  rw [← eT, ← e7, ← three, show (dset R 4).card = num R 4 from rfl, ← n4, ← pe] at w
  have ef : T24.fpat (dgr T p) (dgr T q) = 42 + ((if dgr T p = 4 then 1 else 0) + if dgr T q = 4 then 1 else 0) := by
    rw [fpat_eq, show ((dgr T p - 5) + (dgr T q - 5)) + ((4 - dgr T p) + (4 - dgr T q)) = 0 by omega, ifz_zero]
    split_ifs <;> omega
  rw [ef] at w
  have b1 : r1 T y + r1 T z < 2^20 := by have := r1_lt T y hiT; have := r1_lt T z hiT; omega
  have b2 : r2 T y + r2 T z < 2^24 := by have := r2_lt T y (hiT y); have := r2_lt T z (hiT z); omega
  exact tact_sound A B (Class.com23 A) (by rw [pe]; exact cls_lt _ _ _) h b1 b2 w
/-- the flipped graph belongs to the family -/
theorem flip_fam (A : Adm T) (F : FlipAt T y z p q) (hy : dgr T y = 7) (hz : dgr T z = 7) (hp : dgr T p ≤ 5) (hq : dgr T q ≤ 5) (three : num T 7 = 3) : Fam 24 (flpT T y z p q) := by
  have hiT : ∀ i, dgr T i ≤ 7 := A.high
  obtain ⟨d1, d2, d3, d4, d5⟩ := F.dgr'
  obtain ⟨yp, yq, zp, zq, yz⟩ := F.nes
  have full := (F.full' (by omega) (by omega)).1
  have deg (i : Vertex) : dgr (flpT T y z p q) i + (if i = y ∨ i = z then 1 else 0) = dgr T i + if i = p ∨ i = q then 1 else 0 := by
    by_cases h1 : i = y
    · rw [h1, if_pos (.inl rfl), if_neg (by tauto), d1]; rfl
    by_cases h2 : i = z
    · rw [h2, if_pos (.inr rfl), if_neg (by tauto), d2]; rfl
    by_cases h3 : i = p
    · rw [h3, if_neg (by rintro (h | h); exacts [yp h.symm, zp h.symm]), if_pos (.inl rfl), d3]
    by_cases h4 : i = q
    · rw [h4, if_neg (by rintro (h | h); exacts [yq h.symm, zq h.symm]), if_pos (.inr rfl), d4]
    rw [if_neg (by tauto), if_neg (by tauto), d5 i h1 h2 h3 h4]
  refine ⟨⟨F.mesh' (by omega) (by omega), by rw [full]; exact F.conn', F.separates full, full.trans (by ext i; simp [i.isLt]), fun i => ?_, ?_⟩, ?_⟩
  · by_cases h3 : i = p
    · rw [h3, d3]; omega
    by_cases h4 : i = q
    · rw [h4, d4]; omega
    have := deg i; have := hiT i; rw [if_neg (by tauto : ¬(i = p ∨ i = q))] at *; omega
  · have s := sum_congr rfl fun i (_ : i ∈ (univ : Finset Vertex)) => deg i
    rw [sum_add_distrib, sum_add_distrib] at s
    have cnt {a b : Vertex} (ab : a ≠ b) : ∑ i : Vertex, (if i = a ∨ i = b then 1 else 0) = 2 := by
      rw [sum_boole, show (univ.filter fun i : Vertex => i = a ∨ i = b) = {a, b} by ext; simp, card_pair ab]; rfl
    rw [cnt yz, cnt F.ne] at s
    have t := (Tri.of_adm A).sum
    omega
  · have sub : insert y (insert z (dset (flpT T y z p q) 7)) ⊆ dset T 7 := by
      intro i hi; rw [mem_insert, mem_insert, mem_dset] at hi; rw [mem_dset]
      rcases hi with rfl | rfl | h
      · exact hy
      · exact hz
      · have := deg i
        have k : ¬(i = p ∨ i = q) := by rintro (rfl | rfl) <;> omega
        have := hiT i; rw [if_neg k] at *; omega
    have := card_le_card sub
    rw [card_insert_of_notMem (by rw [mem_insert, mem_dset]; rintro (h | h); exacts [yz h, by omega]), card_insert_of_notMem (by rw [mem_dset]; omega)] at this
    have t : (dset T 7).card = 3 := three
    omega
/-- **listed flips** -/
theorem list_flip (ih : ∀ R, Fam 24 R → Seen 24 R) (A : Adm T) (B : BelowABC T) (e : T y z = true) (hy : dgr T y = 7) (hz : dgr T z = 7) (ne : p ≠ q)
    (com : hood T y ∩ hood T z = {p, q}) (hp : dgr T p ≤ 5) (hq : dgr T q ≤ 5) (h : T24.has (pats T) (42 + ((if dgr T p = 4 then 1 else 0) + if dgr T q = 4 then 1 else 0)) ≠ 0) :
    Up T (42 + ((if dgr T p = 4 then 1 else 0) + if dgr T q = 4 then 1 else 0)) (r1 T y + r1 T z) (r2 T y + r2 T z) := by
  have F := Class.flip_ok A e (by omega) (by omega) com ne
  have three : num T 7 = 3 := by
    obtain ⟨pe, m7, m46⟩ := pats_open h
    have q48 := has_lt (by rw [pe]; exact cls_lt _ _ _) h
    have yz := F.nes.2.2.2.2
    have two : 2 ≤ num T 7 := by
      rw [num_dset, ← card_pair yz]
      apply card_le_card; intro i hi; rw [mem_dset]; simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl <;> assumption
    have table := T24.patterns_table (num T 4) (num T 7) (e77 T) _ (by omega) two (by omega) (e77_lt A.mesh.sym A.mesh.loop m7) q48 (by rw [← pe]; exact h)
    have pos : 0 < (p77 T).card := card_pos.mpr ⟨(y, z), by simp [p77, e, hy, hz]⟩
    rw [e77_two A.mesh.sym A.mesh.loop] at pos
    omega
  obtain ⟨R, ⟨σ, -, eR⟩, v⟩ := ih _ (flip_fam A F hy hz hp hq three)
  have fR : Fam 24 R := by rw [eR]; exact (flip_fam A F hy hz hp hq three).rel (fun i hi => absurd i.isLt (by omega))
  suffices H : Up (rel σ T) (42 + ((if dgr T p = 4 then 1 else 0) + if dgr T q = 4 then 1 else 0)) (r1 T y + r1 T z) (r2 T y + r2 T z) from H.rel A.mesh
  have eR' : flpT (rel σ T) (σ.symm y) (σ.symm z) (σ.symm p) (σ.symm q) = R := by rw [eR, ← rel_flpT]; simp
  have A' := adm_rel σ A
  have B' := below_rel σ B
  have ds (x : Vertex) : dgr (rel σ T) (σ.symm x) = dgr T x := by rw [dgr_rel, Equiv.apply_symm_apply]
  have rs1 (x : Vertex) : r1 (rel σ T) (σ.symm x) = r1 T x := by rw [r1_rel, Equiv.apply_symm_apply]
  have rs2 (x : Vertex) : r2 (rel σ T) (σ.symm x) = r2 T x := by rw [r2_rel, Equiv.apply_symm_apply]
  have c2 : hood (rel σ T) (σ.symm y) ∩ hood (rel σ T) (σ.symm z) = {σ.symm p, σ.symm q} := by
    rw [com_rel_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply, com]; simp
  have F' := Class.flip_ok A' (by change T (σ (σ.symm y)) (σ (σ.symm z)) = true; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact e) (by rw [ds]; omega) (by rw [ds]; omega) c2 (σ.symm.injective.ne ne)
  have h' : T24.has (pats (rel σ T)) (42 + ((if dgr T p = 4 then 1 else 0) + if dgr T q = 4 then 1 else 0)) ≠ 0 := by rw [pats_rel _ A.mesh.sym A.mesh.loop]; exact h
  rw [← ds p, ← ds q] at h' ⊢
  rw [← rs1 y, ← rs1 z, ← rs2 y, ← rs2 z]
  rw [← ds y] at hy; rw [← ds z] at hz; rw [← ds p] at hp; rw [← ds q] at hq
  rcases lt_or_gt_of_ne (σ.symm.injective.ne ne) with lt | lt
  · have F'' : FlipAt (rel σ T) (σ.symm y) (σ.symm z) (σ.symm q) (σ.symm p) := Class.flip_ok A' F'.yz (by omega) (by omega) (by rw [c2, pair_comm]) F'.ne.symm
    have eR'' : flpT (rel σ T) (σ.symm y) (σ.symm z) (σ.symm q) (σ.symm p) = R := by
      rw [← eR']; funext i j; unfold flpT; simp only [or_comm]
    rw [add_comm (if dgr (rel σ T) (σ.symm p) = 4 then 1 else 0)] at h' ⊢
    exact flp_core fR v A' B' F'' eR'' hy hz hq hp lt h'
  · exact flp_core fR v A' B' F' eR' hy hz hp hq lt h'
end
end P24.Walk
