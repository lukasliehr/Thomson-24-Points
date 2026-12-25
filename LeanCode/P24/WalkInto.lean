import P24.WalkDel
/-! # Insertions into classes with several vertices of degree 7 -/
namespace P24.Walk
open Finset Hull24
theorem Vis.node {R : AdjTable} (v : Vis 23 R) : ∃ H, T24.node23 T24.rootAt T24.keyAt (T24.walk T24.rootAt T24.keyAt 0 24) (word R) (dw R) (nb R) H ≠ 0 := by
  obtain ⟨H, h⟩ := v
  rw [show 24 - 23 = 0 + 1 from rfl, walk_succ, ifz_zero] at h
  exact ⟨H, h⟩
theorem card_two {c d : Vertex} (cd : c ≠ d) (S : Finset Vertex) : (({c, d} : Finset Vertex) ∩ S).card = (if c ∈ S then 1 else 0) + if d ∈ S then 1 else 0 := by
  by_cases h : c ∈ S <;> by_cases k : d ∈ S
  · rw [if_pos h, if_pos k, inter_eq_left.mpr (by intro x; simp; rintro (rfl | rfl) <;> assumption), card_pair cd]
  · rw [if_pos h, if_neg k, insert_inter_of_mem h, singleton_inter_of_notMem k]; rfl
  · rw [if_neg h, if_pos k, insert_inter_of_notMem h, singleton_inter_of_mem k]; rfl
  · rw [if_neg h, if_neg k, insert_inter_of_notMem h, singleton_inter_of_notMem k]; rfl
theorem lost_vals : T24.lost7 0 = 0 ∧ T24.lost7 1 = 0 ∧ T24.lost7 2 = 1 ∧ T24.lost7 3 = 0 ∧ T24.lost7 4 = 1 ∧ T24.lost7 5 = 2 := by decide
section
variable {R : AdjTable} {N a b c d : Vertex}
theorem one_iff (sym : ∀ i j, R i j = R j i) (com : hood R a ∩ hood R b = {c, d}) (S : Finset Vertex) : (a, b) ∈ oneC R S ↔ c ∈ S ∨ d ∈ S := by
  have (v : Vertex) : v ∈ cms R (a, b) S ↔ (v = c ∨ v = d) ∧ v ∈ S := by
    rw [mem_cms, ← hood_mem, ← hood_mem, ← mem_inter, com]; simp
  rw [mem_oneC sym]
  constructor
  · rintro ⟨v, hv⟩; rcases (this v).mp hv with ⟨rfl | rfl, k⟩; exacts [.inl k, .inr k]
  · rintro (k | k); exacts [⟨c, (this c).mpr ⟨.inl rfl, k⟩⟩, ⟨d, (this d).mpr ⟨.inr rfl, k⟩⟩]
theorem two_iff (sym : ∀ i j, R i j = R j i) (cd : c ≠ d) (com : hood R a ∩ hood R b = {c, d}) (S : Finset Vertex) : (a, b) ∈ twoC R S ↔ c ∈ S ∧ d ∈ S := by
  have : cms R (a, b) S = {c, d} ∩ S := by
    ext v; rw [mem_cms, ← hood_mem, ← hood_mem, ← mem_inter, com, mem_inter]
  rw [mem_twoC sym, this, card_two cd]
  by_cases h : c ∈ S <;> by_cases k : d ∈ S <;> simp [h, k]
/-- the step for the end `a` with the larger number and `d` with the larger degree -/
theorem ins_core (f : Fam 23 R) (hN : N.val = 23) (v : Vis 23 R) (ab : R a b = true) (cd : c ≠ d) (com : hood R a ∩ hood R b = {c, d}) (lt : b < a) (le : dgr R c ≤ dgr R d)
    (A : Adm (insT R N a b ({a, b} ∪ {c, d}))) (B : BelowABC (insT R N a b ({a, b} ∪ {c, d}))) (C : Com23 (insT R N a b ({a, b} ∪ {c, d})))
    (ncd : insT R N a b ({a, b} ∪ {c, d}) c d = false) (two : 2 ≤ num (insT R N a b ({a, b} ∪ {c, d})) 7) :
    let T := insT R N a b ({a, b} ∪ {c, d})
    T24.has (pats T) (6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d)) ≠ 0 →
    Stored T ∨ Larger T (pats T) (6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d)) (r1 T N) (r2 T N) := by
  intro T h
  have two : 2 ≤ num T 7 := two
  have sym := f.mesh.sym; have loop := f.mesh.loop
  obtain ⟨off, nX, aC, bC, nC⟩ := insT_nX f hN ab cd com
  have dT (i : Vertex) : dgr T i = if i = N then 4 else dgr R i + if i ∈ ({c, d} : Finset Vertex) then 1 else 0 := by
    have := insT_deg off ab aC bC nC i; rw [card_pair cd] at this; exact this
  have cC : c ∈ ({c, d} : Finset Vertex) := by simp
  have dC : d ∈ ({c, d} : Finset Vertex) := by simp
  have ne_of {x : Vertex} (hx : x ∈ ({c, d} : Finset Vertex)) : x ≠ N := fun e => nC (e ▸ hx)
  have aN : a ≠ N := (off.ne ab).1
  have bN : b ≠ N := (off.ne ab).2
  have N0 : dgr R N = 0 := off.deg
  have rlow {x y : Vertex} (h : R x y = true) : 4 ≤ dgr R x := by
    have : dgr R x ≠ 0 := card_ne_zero.mpr ⟨y, hood_mem.mpr h⟩
    have := f.toTri.dg x; omega
  have ca := mem_inter.mp (com.symm ▸ cC : c ∈ hood R a ∩ hood R b)
  have da := mem_inter.mp (com.symm ▸ dC : d ∈ hood R a ∩ hood R b)
  have lowc : 4 ≤ dgr R c := rlow ((sym _ _).trans (hood_mem.mp ca.1))
  have lowd : 4 ≤ dgr R d := rlow ((sym _ _).trans (hood_mem.mp da.1))
  have Ta : dgr T a = dgr R a := by rw [dT, if_neg aN, if_neg aC]; rfl
  have Tb : dgr T b = dgr R b := by rw [dT, if_neg bN, if_neg bC]; rfl
  have Tc : dgr T c = dgr R c + 1 := by rw [dT, if_neg (ne_of cC), if_pos cC]
  have Td : dgr T d = dgr R d + 1 := by rw [dT, if_neg (ne_of dC), if_pos dC]
  have TN : dgr T N = 4 := by rw [dT, if_pos rfl]
  have hiT : ∀ i, dgr T i ≤ 7 := A.high
  have loT : ∀ i, 4 ≤ dgr T i := A.low
  have bump : Bump R T {c, d} {N} := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, by simpa using nC, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [dT, if_neg (by simpa using hi)]
    · simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl <;> assumption
    · rw [mem_singleton.mp hi, N0]; decide
    · rw [mem_singleton.mp hi, N0]; decide
    · rw [mem_singleton.mp hi, TN]; decide
    · simp only [mem_insert, mem_singleton] at hi; have h1 := hiT c; have h2 := hiT d
      rcases hi with rfl | rfl <;> omega
  -- the class of `T`
  have n4 : num T 4 = num R 4 + 1 - (({c, d} : Finset Vertex) ∩ dset R 4).card := by
    have e := bump.num4
    rw [show ({N} : Finset Vertex) ∩ dset T 4 = {N} from inter_eq_left.mpr (by simp [TN]), card_singleton] at e
    have := card_le_card (inter_subset_right : ({c, d} : Finset Vertex) ∩ dset R 4 ⊆ dset R 4)
    rw [← num_dset] at this; omega
  have n7 := bump.num7
  have e7 : e77 T = (({c, d} : Finset Vertex) ∩ (dset R 6 ∩ nx7 R)).card := by
    refine bump.e77_free A.mesh.sym A.mesh.loop f.one7 (fun s hs x hx => ?_) fun x hx y hy => ?_
    · have sN : s ≠ N := fun e => by rw [mem_dset, e, N0] at hs; omega
      have xN := ne_of hx
      have xa : x ≠ a := fun e => aC (e ▸ hx)
      have xb : x ≠ b := fun e => bC (e ▸ hx)
      simp [T, insT, sN, xN, xa, xb]
    · simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      exacts [A.mesh.loop _, ncd, (A.mesh.sym _ _).trans ncd, A.mesh.loop _]
  obtain ⟨pe, m7, m46⟩ := pats_open h
  have q48 := has_lt (by rw [pe]; exact cls_lt _ _ _) h
  obtain ⟨a5, b5⟩ := prd_four (loT a) (hiT a) (loT b) (hiT b) (by omega)
  obtain ⟨c5, d5⟩ := prd_four (loT c) (hiT c) (loT d) (hiT d) (by omega)
  have pab : T24.prd (dgr T a) (dgr T b) ≤ 5 := by
    have h1 := hiT a; have h2 := hiT b
    rw [prd_vals a5 h1 b5 h2]; split_ifs <;> omega
  have table := T24.patterns_table (num T 4) (num T 7) (e77 T) _ (by omega) two (by omega) (e77_lt A.mesh.sym A.mesh.loop m7) q48 (by rw [← pe]; exact h)
  have pcd := prd_vals c5 (hiT c) d5 (hiT d)
  rw [Tc, Td] at pcd
  have hc7 := hiT c; have hd7 := hiT d; rw [Tc] at hc7; rw [Td] at hd7
  have r7 : num R 7 ≤ 1 := f.one7
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := lost_vals
  have k7 := card_two cd (dset R 6)
  simp only [mem_dset] at k7
  -- the vertex `d` has degree 6 before the move
  have d6 : dgr R d = 6 ∧ num T 7 ≤ 1 + (({c, d} : Finset Vertex) ∩ dset R 6).card := by
    rcases table with ⟨-, t, -⟩ | ⟨t, -⟩
    · have hq : (6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d)) % 6 = T24.prd (dgr R c + 1) (dgr R d + 1) := by
        rw [← Tc, ← Td, Nat.mul_add_mod]; apply Nat.mod_eq_of_lt; rw [Tc, Td, pcd]; split_ifs <;> omega
      rw [hq] at t
      have cc : dgr R c = 4 ∨ dgr R c = 5 ∨ dgr R c = 6 := by omega
      have cd' : dgr R d = 4 ∨ dgr R d = 5 ∨ dgr R d = 6 := by omega
      rcases cc with e1 | e1 | e1 <;> rcases cd' with e2 | e2 | e2 <;> rw [e1, e2] at pcd t k7 <;> norm_num at pcd k7 <;> rw [pcd] at t <;> omega
    · exfalso; have : T24.prd (dgr T c) (dgr T d) ≤ 5 := by rw [Tc, Td, pcd]; split_ifs <;> omega
      omega
  obtain ⟨d6, n7'⟩ := d6
  have a7 := hiT a; have b7 := hiT b; rw [Ta] at a7 a5; rw [Tb] at b7 b5
  have nab : ¬(dgr R a = 7 ∧ dgr R b = 7) := fun ⟨h1, h2⟩ => f.mesh.distinct ab (card_le_one.mp f.one7 a (mem_dset.mpr h1) b (mem_dset.mpr h2))
  have fin {n : ℕ} {X : Finset Vertex} {H : ℕ} (hn : n = num R 7) (hX : dset R 6 ∩ X = dset R 6 ∩ nx7 R)
      (k : T24.tins T24.keyAt (nb R) (word R) (dw R) (wd (dset R 4)) (wd (dset R 6)) (wd X) (dset R 4).card n (32 * a.val + b.val) H ≠ 0) :
      Stored T ∨ Larger T (pats T) (6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d)) (r1 T N) (r2 T N) := by
    obtain ⟨H', k⟩ := tins_sound loop off hN ab cd com f.high hiT k
    rw [hX, ← e7, hn, ← n7, show (dset R 4).card + 1 = num R 4 + 1 from rfl, ← n4, ← pe] at k
    obtain ⟨y1, y2, y3⟩ : r1 T N < 2^20 ∧ r2 T N < 2^24 ∧ True := by
      have := r1_lt T N hiT; have := r2_lt T N (hiT N); exact ⟨by omega, by omega, trivial⟩
    exact tact_sound A B C (by rw [pe]; exact cls_lt _ _ _) h y1 y2 k
  have dg : Dg R := f.toTri.dg
  obtain ⟨H, w⟩ := v.node
  have pq : 6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d) = 6 * T24.prd (dgr R a) (dgr R b) + T24.prd (dgr R c + 1) (dgr R d + 1) := by rw [Ta, Tb, Tc, Td]
  have h' := h; rw [pq, pe] at h'
  have d6' : d ∈ dset R 6 := mem_dset.mpr d6
  rcases Nat.eq_zero_or_pos (num R 7) with z | p
  · -- no vertex of degree 7 before the move
    have z' : dset R 7 = ∅ := card_eq_zero.mp z
    have c6 : dgr R c = 6 := by by_contra k; rw [if_neg k, if_pos d6] at k7; omega
    obtain ⟨-, ⟨H', w⟩, -⟩ := nodeA_split dg sym z' w
    have nx : nx7 R = ∅ := by ext i; simp [nx7, z']
    refine fin (n := 0) (X := ∅) z.symm (by rw [nx]) ((run_sound (lt_of_le_of_lt Nat.and_le_left (mb_lt _)) w).2 _ (and_bit.mpr ⟨?_, ?_⟩)).choose_spec
    · exact (mb_bit_at _ (a, b)).mpr (mem_filter.mpr ⟨mem_dart.mpr ab, lt⟩)
    · have := kept_bit (R := R) (l := 5) (m := T24.cls ((dset R 4).card + 1) 2 0) (M := mb (twoC R (dset R 6))) (a := a) (b := b)
        ((mb_bit_at _ (a, b)).mpr ((two_iff sym cd com _).mpr ⟨mem_dset.mpr c6, d6'⟩)) a5 a7 b5 b7 nab (by
          have e4 : num T 4 = (dset R 4).card + 1 := by
            rw [n4, card_two cd]; simp [c6, d6]; rfl
          have e2 : num T 7 = 2 := by rw [n7, z, k7]; simp [c6, d6]
          have e0 : e77 T = 0 := by rw [e7, nx]; simp
          rw [e4, e2, e0, c6, d6] at h'; exact h')
      rw [z'] at this; exact this
  · have one : num R 7 = 1 := by omega
    obtain ⟨-, ⟨H', w⟩, -⟩ := nodeB_split dg sym one w
    refine fin (n := 1) (X := nx7 R) one.symm rfl ((run_sound (lt_of_le_of_lt Nat.and_le_left (mb_lt _)) w).2 _ (and_bit.mpr ⟨?_, ?_⟩)).choose_spec
    · refine (mb_bit_at _ (a, b)).mpr (mem_Ed0.mpr ⟨ab, lt, ?_⟩)
      rw [com, ← disjoint_iff_inter_eq_empty, disjoint_left]; intro x hx; rw [mem_dset]; exact bump.hi x hx
    · have M0 {S : Finset Vertex} : (mb (oneC R S)).testBit (32 * a.val + b.val) = true ↔ c ∈ S ∨ d ∈ S := (mb_bit_at _ (a, b)).trans (one_iff sym com S)
      have M2 {S : Finset Vertex} : (mb (twoC R S)).testBit (32 * a.val + b.val) = true ↔ c ∈ S ∧ d ∈ S := (mb_bit_at _ (a, b)).trans (two_iff sym cd com S)
      set I := dset R 6 ∩ nx7 R with hI
      have IO (x : Vertex) : x ∈ dset R 6 \ I ↔ dgr R x = 6 ∧ x ∉ I := by rw [mem_sdiff, mem_dset]
      have I6 (x : Vertex) (h : x ∈ I) : dgr R x = 6 := mem_dset.mp (mem_inter.mp h).1
      rw [card_two cd] at e7 n4
      simp only [mem_dset] at n4
      have cc : dgr R c = 4 ∨ dgr R c = 5 ∨ dgr R c = 6 := by omega
      rcases cc with c4 | c4 | c4
      · have cI : c ∉ I := fun h => by have := I6 c h; omega
        have e2 : num T 7 = 2 := by rw [n7, one, k7]; simp [c4, d6]
        have e4 : num T 4 = (dset R 4).card := by rw [n4]; simp [c4, d6]; rfl
        rw [if_neg cI, zero_add] at e7
        refine insX_two (e := e77 T) (by rw [e7]; split_ifs <;> omega) (kept_bit ?_ a5 a7 b5 b7 nab ?_)
        · rw [e7]; by_cases dI : d ∈ I
          · rw [if_pos dI, if_pos rfl]; exact and_bit.mpr ⟨M0.mpr (.inr dI), M0.mpr (.inl (mem_dset.mpr c4))⟩
          · rw [if_neg dI, if_neg (by decide)]; exact and_bit.mpr ⟨M0.mpr (.inr ((IO d).mpr ⟨d6, dI⟩)), M0.mpr (.inl (mem_dset.mpr c4))⟩
        · rw [e2, e4, c4, d6] at h'; exact h'
      · have cI : c ∉ I := fun h => by have := I6 c h; omega
        have e2 : num T 7 = 2 := by rw [n7, one, k7]; simp [c4, d6]
        have e4 : num T 4 = (dset R 4).card + 1 := by rw [n4]; simp [c4, d6]; rfl
        rw [if_neg cI, zero_add] at e7
        refine insX_four (e := e77 T) (by rw [e7]; split_ifs <;> omega) (kept_bit ?_ a5 a7 b5 b7 nab ?_)
        · have no (dd : ¬(d ∈ I ∧ d ∈ dset R 6 \ I)) : (a, b) ∉ ((twoC R I ∪ twoC R (dset R 6 \ I)) ∪ (oneC R I ∩ oneC R (dset R 6 \ I))) ∪ oneC R (dset R 4) := by
            simp only [mem_union, mem_inter, two_iff sym cd com, one_iff sym com, IO, mem_dset]
            simp only [cI, c4, d6]; rw [IO] at dd; revert dd; simp
          have dd : ¬(d ∈ I ∧ d ∈ dset R 6 \ I) := fun h => (mem_sdiff.mp h.2).2 h.1
          rw [mb_or, mb_and, mb_or, mb_or, minus_mb, minus_mb, e7]
          by_cases dI : d ∈ I
          · rw [if_pos dI, if_pos rfl]; exact (mb_bit_at _ (a, b)).mpr (mem_sdiff.mpr ⟨(one_iff sym com _).mpr (.inr dI), no dd⟩)
          · rw [if_neg dI, if_neg (by decide)]; exact (mb_bit_at _ (a, b)).mpr (mem_sdiff.mpr ⟨(one_iff sym com _).mpr (.inr ((IO d).mpr ⟨d6, dI⟩)), no dd⟩)
        · rw [e2, e4, c4, d6] at h'; exact h'
      · have e2 : num T 7 = 3 := by rw [n7, one, k7]; simp [c4, d6]
        have e4 : num T 4 = (dset R 4).card + 1 := by rw [n4]; simp [c4, d6]; rfl
        refine insX_five (e := e77 T) (by rw [e7]; split_ifs <;> omega) (kept_bit ?_ a5 a7 b5 b7 nab ?_)
        · rw [e7]; by_cases cI : c ∈ I <;> by_cases dI : d ∈ I
          · rw [if_pos cI, if_pos dI, if_pos rfl]; exact M2.mpr ⟨cI, dI⟩
          · rw [if_pos cI, if_neg dI, if_neg (by decide), if_pos rfl]; exact and_bit.mpr ⟨M0.mpr (.inl cI), M0.mpr (.inr ((IO d).mpr ⟨d6, dI⟩))⟩
          · rw [if_neg cI, if_pos dI, if_neg (by decide), if_pos rfl]; exact and_bit.mpr ⟨M0.mpr (.inr dI), M0.mpr (.inl ((IO c).mpr ⟨c4, cI⟩))⟩
          · rw [if_neg cI, if_neg dI, if_neg (by decide), if_neg (by decide)]; exact M2.mpr ⟨(IO c).mpr ⟨c4, cI⟩, (IO d).mpr ⟨d6, dI⟩⟩
        · rw [e2, e4, c4, d6] at h'; exact h'
end
end P24.Walk
