import P24.WalkLess
/-! # Listed contractions: every one leads to a stored graph or to a larger listed reduction -/
namespace P24.Walk
open Finset Hull24
section
variable {R : AdjTable}
def CC (R : AdjTable) (e : ℕ) : Finset Vertex :=
  (pk (T24.cls ((dset R 4).card - 1) 2 e) 38 (dset R 4) ∪ pk (T24.cls (dset R 4).card 2 e) 40 (dset R 5)) ∪
    (pk (T24.cls (dset R 4).card 3 e) 41 (dset R 6 \ (dset R 6 ∩ nx7 R)) ∪ pk (T24.cls (dset R 4).card 3 (e+1)) 41 (dset R 6 ∩ nx7 R))
theorem con_word (e : ℕ) : Nat.add (Nat.add (T24.on (T24.cls (Nat.pred (dset R 4).card) 2 e) 38 (wd (dset R 4))) (T24.on (T24.cls (dset R 4).card 2 e) 40 (wd (dset R 5))))
    (Nat.add (T24.on (T24.cls (dset R 4).card 3 e) 41 (wd (dset R 6 \ (dset R 6 ∩ nx7 R)))) (T24.on (T24.cls (dset R 4).card 3 (e+1)) 41 (wd (dset R 6 ∩ nx7 R)))) = wd (CC R e) := by
  rw [on_wd, on_wd, on_wd, on_wd]
  change (wd _ + wd _) + (wd _ + wd _) = _
  have s6 : pk (T24.cls (dset R 4).card 3 e) 41 (dset R 6 \ (dset R 6 ∩ nx7 R)) ∪ pk (T24.cls (dset R 4).card 3 (e+1)) 41 (dset R 6 ∩ nx7 R) ⊆ dset R 6 :=
    union_subset ((pk_sub _ _ _).trans sdiff_subset) ((pk_sub _ _ _).trans inter_subset_left)
  rw [wd_add, wd_add, wd_add]
  · rfl
  · rw [disjoint_union_left]
    exact ⟨disjoint_of_subset_left (pk_sub _ _ _) (disjoint_of_subset_right s6 (dset_disj (by decide))), disjoint_of_subset_left (pk_sub _ _ _) (disjoint_of_subset_right s6 (dset_disj (by decide)))⟩
  · exact disjoint_of_subset_left (pk_sub _ _ _) (disjoint_of_subset_right (pk_sub _ _ _) sdiff_disjoint)
  · exact disjoint_of_subset_left (pk_sub _ _ _) (disjoint_of_subset_right (pk_sub _ _ _) (dset_disj (by decide)))
end
section
variable {R T : AdjTable} {N u x y j k : Vertex}
theorem con_core (f : Fam 23 R) (hN : N.val = 23) (v : Vis 23 R) (A : Adm T) (B : BelowABC T) (C : Contractible T u N x y) (eR : merge T u N = R) (hu : dgr T u = 5) (hv : dgr T N = 5)
    (jk : j ≠ k) (ne : x ≠ j ∧ x ≠ k ∧ y ≠ j ∧ y ≠ k) (uj : R u j = true) (uk : R u k = true) (o1 : T24.opp (word R) u.val x.val = y.val) (o2 : T24.mov (word R) u.val x.val = wd {j, k})
    (sp : T = splT R N u (insert u ({x, y} ∪ {j, k})) {j, k}) (two : 2 ≤ num T 7) (x6 : dgr R x = 6) (ord : dgr R y = 6 → y.val < x.val)
    (h : T24.has (pats T) (36 + T24.prd (dgr T x) (dgr T y)) ≠ 0) :
    Up T (36 + T24.prd (dgr T x) (dgr T y)) (r1 T u + r1 T N) (r2 T u + r2 T N) := by
  have xy := C.ab
  have uN := C.distinct
  have hx := C.marker (.inl rfl); have hy := C.marker (.inr rfl)
  have dR {i : Vertex} (iu : i ≠ u) (iv : i ≠ N) : dgr R i + (if i = x ∨ i = y then 1 else 0) = dgr T i := by rw [← eR]; exact merge_dgr C iu iv
  have dRu : dgr R u = 6 := by have := merge_dgr_u C; rw [eR] at this; omega
  have dRN : dgr R N = 0 := by rw [← eR]; exact merge_dgr_v
  have Tx : dgr T x = 7 := by have := dR hx.1 hx.2.1; rw [if_pos (.inl rfl), x6] at this; exact this.symm
  have Ty : dgr T y = dgr R y + 1 := by have := dR hy.1 hy.2.1; rw [if_pos (.inr rfl)] at this; exact this.symm
  have hiT : ∀ i, dgr T i ≤ 7 := A.high
  have loT : ∀ i, 4 ≤ dgr T i := A.low
  have com : hood T u ∩ hood T N = {x, y} := by ext i; rw [mem_inter, hood_mem, hood_mem, C.common]; simp
  obtain ⟨pe, m7, m46⟩ := pats_open h
  have q48 := has_lt (by rw [pe]; exact cls_lt _ _ _) h
  obtain ⟨-, y5⟩ := prd_four (loT x) (hiT x) (loT y) (hiT y) (by omega)
  have y7 := hiT y
  have pv := prd_vals (by omega : 5 ≤ dgr T x) (hiT x) y5 y7
  have mP {i : Vertex} : i ∈ ({x, y} : Finset Vertex) ↔ i = x ∨ i = y := by simp
  have mE {i : Vertex} : i ∈ ({u, N} : Finset Vertex) ↔ i = u ∨ i = N := by simp
  have bump : Bump R T {x, y} {u, N} := by
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
    · rw [mE, not_or] at hi; rw [← dR hi.1 hi.2]; simp only [mP]
    · rcases mP.mp hi with rfl | rfl <;> omega
    · rw [disjoint_left]; intro i h1 h2
      rcases mP.mp h1 with rfl | rfl <;> rcases mE.mp h2 with h | h
      exacts [hx.1 h, hx.2.1 h, hy.1 h, hy.2.1 h]
    · rcases mE.mp hi with rfl | rfl <;> omega
    · rcases mE.mp hi with rfl | rfl <;> omega
    · rcases mE.mp hi with rfl | rfl <;> omega
    · rcases mP.mp hi with rfl | rfl <;> omega
  have n4 : num T 4 = num R 4 - (({x, y} : Finset Vertex) ∩ dset R 4).card := by
    rw [bump.num4, show ({u, N} : Finset Vertex) ∩ dset T 4 = ∅ by
      rw [eq_empty_iff_forall_notMem]; intro i hi; rw [mem_inter, mE, mem_dset] at hi
      rcases hi with ⟨rfl | rfl, h⟩ <;> omega]; rfl
  have n7 := bump.num7
  have e7 : e77 T = (({x, y} : Finset Vertex) ∩ (dset R 6 ∩ nx7 R)).card := by
    refine bump.e77_free A.mesh.sym A.mesh.loop f.one7 (fun s hs i hi => ?_) fun i hi i' hi' => ?_
    · rw [mem_dset] at hs
      have su : s ≠ u := fun e => by rw [e] at hs; omega
      have sN : s ≠ N := fun e => by rw [e] at hs; omega
      have iE : i ≠ u ∧ i ≠ N := by rcases mP.mp hi with rfl | rfl; exacts [⟨hx.1, hx.2.1⟩, ⟨hy.1, hy.2.1⟩]
      rw [← eR, C.merge_off su sN iE.1 iE.2]
    · rcases mP.mp hi with rfl | rfl <;> rcases mP.mp hi' with rfl | rfl
      exacts [A.mesh.loop _, C.nonedge, (A.mesh.sym _ _).trans C.nonedge, A.mesh.loop _]
  have table := T24.patterns_table (num T 4) (num T 7) (e77 T) _ (by omega) two (by omega) (e77_lt A.mesh.sym A.mesh.loop m7) q48 (by rw [← pe]; exact h)
  have k7 := card_two xy (dset R 6)
  rw [if_pos (mem_dset.mpr x6)] at k7
  have r7 : num R 7 ≤ 1 := f.one7
  have x6' : x ∈ dset R 6 := mem_dset.mpr x6
  have one : num R 7 = 1 := by
    by_contra z
    have z : num R 7 = 0 := by omega
    have z' : dset R 7 = ∅ := card_eq_zero.mp z
    have nx : nx7 R = ∅ := by ext i; simp [nx7, z']
    have e0 : e77 T = 0 := by rw [e7, nx]; simp
    have y6 : dgr R y = 6 := by
      by_contra c; rw [if_neg (mt mem_dset.mp c)] at k7; omega
    have : T24.prd (dgr T x) (dgr T y) = 5 := by rw [pv, Tx, Ty, y6]; decide
    rw [this, e0, n7, z, k7, if_pos (mem_dset.mpr y6)] at table
    omega
  obtain ⟨H, w⟩ := v.node
  obtain ⟨⟨H1, w⟩, -⟩ := nodeB_split f.toTri.dg f.mesh.sym one w
  set I := dset R 6 ∩ nx7 R with hI
  have h' := h; rw [pe] at h'
  have cy : dgr R y = 4 ∨ dgr R y = 5 ∨ dgr R y = 6 := by omega
  have I6 {i : Vertex} (h : i ∈ I) : dgr R i = 6 := mem_dset.mp (mem_inter.mp h).1
  rw [card_two xy] at e7 n4
  simp only [mem_dset] at n4 k7
  rw [if_neg (by omega : ¬dgr R x = 4), zero_add] at n4
  have xO : x ∈ I ∪ dset R 6 \ I := by rw [union_sdiff_of_subset inter_subset_left]; exact x6'
  have mem : y ∈ CC R (if x ∈ I then 1 else 0) := by
    unfold CC; rw [← hI]
    rcases cy with c | c | c
    · have yI : y ∉ I := fun h => by have := I6 h; omega
      have e2 : num T 7 = 2 := by rw [n7, one, k7, if_neg (by omega)]
      have e4 : num T 4 = (dset R 4).card - 1 := by rw [n4, if_pos c]; rfl
      rw [if_neg yI, add_zero] at e7
      have e0 : T24.prd (dgr T x) (dgr T y) = 2 := by rw [pv, Tx, Ty, c]; decide
      rw [e2, e4, e7, e0] at h'
      exact mem_union_left _ (mem_union_left _ (mem_pk.mpr ⟨has_bit.mp h', mem_dset.mpr c⟩))
    · have yI : y ∉ I := fun h => by have := I6 h; omega
      have e2 : num T 7 = 2 := by rw [n7, one, k7, if_neg (by omega)]
      have e4 : num T 4 = (dset R 4).card := by rw [n4, if_neg (by omega)]; rfl
      rw [if_neg yI, add_zero] at e7
      have e0 : T24.prd (dgr T x) (dgr T y) = 4 := by rw [pv, Tx, Ty, c]; decide
      rw [e2, e4, e7, e0] at h'
      exact mem_union_left _ (mem_union_right _ (mem_pk.mpr ⟨has_bit.mp h', mem_dset.mpr c⟩))
    · have e2 : num T 7 = 3 := by rw [n7, one, k7, if_pos c]
      have e4 : num T 4 = (dset R 4).card := by rw [n4, if_neg (by omega)]; rfl
      have e0 : T24.prd (dgr T x) (dgr T y) = 5 := by rw [pv, Tx, Ty, c]; decide
      rw [e2, e4, e7, e0] at h'
      by_cases yI : y ∈ I
      · rw [if_pos yI] at h'
        exact mem_union_right _ (mem_union_right _ (mem_pk.mpr ⟨has_bit.mp h', yI⟩))
      · rw [if_neg yI, add_zero] at h'
        exact mem_union_right _ (mem_union_left _ (mem_pk.mpr ⟨has_bit.mp h', mem_sdiff.mpr ⟨mem_dset.mpr c, yI⟩⟩))
  unfold T24.nodeC T24.nodeD at w
  rw [con_word 1, con_word 0, show Nat.sub (wd (dset R 6)) (wd I) = wd (dset R 6 \ I) from wd_sub inter_subset_left] at w
  have nz : Nat.add (wd (CC R 1)) (wd (CC R 0)) ≠ 0 := by
    have : wd (CC R (if x ∈ I then 1 else 0)) ≠ 0 := fun e => by rw [wd_zero.mp e] at mem; exact notMem_empty _ mem
    change wd (CC R 1) + wd (CC R 0) ≠ 0
    by_cases c : x ∈ I
    · rw [if_pos c] at this; omega
    · rw [if_neg c] at this; omega
  rw [ifz_pos nz] at w
  have off := f.toTri.off hN.ge
  have ux : R u x = true := by rw [← eR]; exact C.mark_a
  have uy : R u y = true := by rw [← eR]; exact C.mark_b
  obtain ⟨H2, w⟩ := tspl_sound (N := N) f.mesh.loop off hN f.high xy jk ne ux uy uj uk o1 o2 (by rw [← sp]; exact hiT) (mem_dset.mpr dRu) disjoint_sdiff xO
    (by split_ifs at mem ⊢ <;> exact mem) (fun h => ord (mem_dset.mp h)) w
  rw [← sp, epat_five hiT C.edge hu hv xy com] at w
  rw [← hI, card_two xy I, ← e7, card_two xy, card_two xy] at w
  simp only [mem_dset] at w
  rw [if_neg (by omega : ¬dgr R x = 4), zero_add, if_pos x6, show (dset R 4).card = num R 4 from rfl, ← n4, ← k7, ← one, ← n7, ← pe] at w
  have b1 : r1 T u + r1 T N < 2^20 := by have := r1_lt T N hiT; have := r1_lt T u hiT; omega
  have b2 : r2 T u + r2 T N < 2^24 := by have := r2_lt T N (hiT N); have := r2_lt T u (hiT u); omega
  exact tact_sound A B (Class.com23 A) (by rw [pe]; exact cls_lt _ _ _) h b1 b2 w
end
section
variable {T : AdjTable} {y z a c : Vertex}
theorem lost_con (A : Adm T) (ac : a ≠ c) (two : 2 ≤ num T 7) (h : T24.has (pats T) (36 + T24.prd (dgr T a) (dgr T c)) ≠ 0) :
    dgr T a ≠ 4 ∧ dgr T c ≠ 4 ∧ num T 7 ≤ 1 + (({a, c} : Finset Vertex) ∩ dset T 7).card := by
  have hiT : ∀ i, dgr T i ≤ 7 := A.high
  have loT : ∀ i, 4 ≤ dgr T i := A.low
  obtain ⟨pe, m7, m46⟩ := pats_open h
  have q48 := has_lt (by rw [pe]; exact cls_lt _ _ _) h
  obtain ⟨c5, d5⟩ := prd_four (loT a) (hiT a) (loT c) (hiT c) (by omega)
  have h3 := hiT a; have h4 := hiT c
  have table := T24.patterns_table (num T 4) (num T 7) (e77 T) _ (by omega) two (by omega) (e77_lt A.mesh.sym A.mesh.loop m7) q48 (by rw [← pe]; exact h)
  have pcd := prd_vals c5 h3 d5 h4
  have p5 : T24.prd (dgr T a) (dgr T c) ≤ 5 := by rw [pcd]; split_ifs <;> omega
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := lost_vals
  have k7 := card_two ac (dset T 7)
  simp only [mem_dset] at k7
  refine ⟨by omega, by omega, ?_⟩
  rcases table with ⟨-, t, -⟩ | ⟨t, -⟩
  · rw [show (36 + T24.prd (dgr T a) (dgr T c)) % 6 = T24.prd (dgr T a) (dgr T c) by omega] at t
    have cc : dgr T a = 5 ∨ dgr T a = 6 ∨ dgr T a = 7 := by omega
    have cd' : dgr T c = 5 ∨ dgr T c = 6 ∨ dgr T c = 7 := by omega
    rcases cc with e1 | e1 | e1 <;> rcases cd' with e2 | e2 | e2 <;> rw [e1, e2] at pcd t k7 <;> norm_num at pcd k7 <;> rw [pcd] at t <;> omega
  · omega
theorem merge_fam23c (A : Adm T) {u N : Vertex} (hN : N.val = 23) (K : Contractible T u N a c) (hu : dgr T u = 5) (hv : dgr T N = 5)
    (l : num T 7 ≤ 1 + (({a, c} : Finset Vertex) ∩ dset T 7).card) : Fam 23 (merge T u N) := by
  have t := Tri.of_adm A
  refine ⟨t.merge K hN (by omega), ?_⟩
  have N7 : dgr (merge T u N) N = 0 := merge_dgr_v
  have u7 : dgr (merge T u N) u = 6 := by have := merge_dgr_u K; omega
  have sub : dset (merge T u N) 7 ⊆ dset T 7 \ ({a, c} ∩ dset T 7) := by
    intro i hi'
    rw [mem_dset] at hi'
    have iN : i ≠ N := fun e => by rw [e, N7] at hi'; omega
    have iu : i ≠ u := fun e => by rw [e, u7] at hi'; omega
    rw [mem_sdiff, mem_inter, mem_dset]
    have := merge_dgr K iu iN; have h7 := t.high i
    have k : ¬(i = a ∨ i = c) := fun k => by rw [if_pos k] at this; omega
    rw [if_neg k] at this
    exact ⟨by omega, fun k' => k (by simpa using k'.1)⟩
  have := card_le_card sub
  rw [card_sdiff_of_subset inter_subset_right] at this
  have l' : (dset T 7).card ≤ 1 + (({a, c} : Finset Vertex) ∩ dset T 7).card := l
  omega
/-- the contraction of an edge at the last vertex, the smaller graph being visited -/
theorem con_last {R : AdjTable} (A : Adm T) (B : BelowABC T) (two : 2 ≤ num T 7) {u N : Vertex} (hN : N.val = 23) (K : Contractible T u N a c) (hu : dgr T u = 5) (hv : dgr T N = 5)
    (eR : merge T u N = R) (fR : Fam 23 R) (v : Vis 23 R) (h : T24.has (pats T) (36 + T24.prd (dgr T a) (dgr T c)) ≠ 0) :
    Up T (36 + T24.prd (dgr T a) (dgr T c)) (r1 T u + r1 T N) (r2 T u + r2 T N) := by
  obtain ⟨-, -, l⟩ := lost_con A K.ab two h
  have deg {i : Vertex} (hi : dgr T i = 7) (hi' : i = a ∨ i = c) : dgr R i = 6 := by
    have := merge_dgr K (i := i) (fun e => by rw [e] at hi; omega) (fun e => by rw [e] at hi; omega)
    rw [eR, if_pos hi'] at this; omega
  have deg' {i : Vertex} (hi : dgr R i = 6) (hi' : i = a ∨ i = c) : dgr T i = 7 := by
    have m : i ≠ u ∧ i ≠ N := by rcases hi' with rfl | rfl; exacts [⟨(K.marker (.inl rfl)).1, (K.marker (.inl rfl)).2.1⟩, ⟨(K.marker (.inr rfl)).1, (K.marker (.inr rfl)).2.1⟩]
    have := merge_dgr K m.1 m.2
    rw [eR, if_pos hi'] at this; omega
  -- the first marked vertex has degree 7 in the larger graph
  wlog pick : dgr T a = 7 ∧ (dgr T c = 7 → c.val < a.val) generalizing a c with W
  · have k7 := card_two K.ab (dset T 7)
    simp only [mem_dset] at k7
    have ne : a.val ≠ c.val := fun e => K.ab (Fin.ext e)
    rw [prd_comm (dgr T a)] at h ⊢
    refine W (con_comm K) h (by rw [pair_comm]; exact l) (fun h1 h2 => deg h1 h2.symm) (fun h1 h2 => deg' h1 h2.symm) ?_
    rw [not_and_or, Classical.not_imp] at pick
    by_cases a7 : dgr T a = 7
    · obtain ⟨c7, lt⟩ := pick.resolve_left (not_not.mpr a7)
      exact ⟨c7, fun _ => by omega⟩
    · rw [if_neg a7] at k7
      refine ⟨by by_contra c7; rw [if_neg c7] at k7; omega, fun h => absurd h a7⟩
  obtain ⟨T', j, k, eT, jk, ne, uj, uk, o1, o2, sp⟩ := split_core K hu hv (by rw [eR]; exact fR.mesh)
  rw [eR] at uj uk o1 o2 sp
  have x6 := deg pick.1 (.inl rfl)
  have ord : dgr R c = 6 → c.val < a.val := fun h => pick.2 (deg' h (.inr rfl))
  rcases eT with rfl | rfl
  · exact con_core fR hN v A B K eR hu hv jk ne uj uk o1 o2 sp two x6 ord h
  · have ha := K.marker (.inl rfl); have hc := K.marker (.inr rfl)
    have sa : Equiv.swap u N a = a := Equiv.swap_apply_of_ne_of_ne ha.1 ha.2.1
    have sc : Equiv.swap u N c = c := Equiv.swap_apply_of_ne_of_ne hc.1 hc.2.1
    have r := con_core fR hN v (adm_rel _ A) (below_rel _ B) (con_flip K) (by rw [merge_swap K.sym]; exact eR) (by rw [dgr_rel, Equiv.swap_apply_left]; exact hv) (by rw [dgr_rel, Equiv.swap_apply_right]; exact hu)
      jk ne uj uk o1 o2 sp (by rw [num_rel]; exact two) x6 ord (by rw [pats_rel _ A.mesh.sym A.mesh.loop, dgr_rel, dgr_rel, sa, sc]; exact h)
    rw [dgr_rel, dgr_rel, r1_rel, r1_rel, r2_rel, r2_rel, sa, sc, Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm (r1 T N), add_comm (r2 T N)] at r
    exact r.rel A.mesh
/-- **listed contractions** -/
theorem list_con (ih : ∀ R, Fam 23 R → Seen 23 R) (A : Adm T) (B : BelowABC T) (two : 2 ≤ num T 7) (e : T y z = true) (hy : dgr T y = 5) (hz : dgr T z = 5) (ac : a ≠ c)
    (com : hood T y ∩ hood T z = {a, c}) (h : T24.has (pats T) (36 + T24.prd (dgr T a) (dgr T c)) ≠ 0) :
    Up T (36 + T24.prd (dgr T a) (dgr T c)) (r1 T y + r1 T z) (r2 T y + r2 T z) := by
  obtain ⟨N, hN⟩ : ∃ N : Vertex, N.val = 23 := ⟨⟨23, by decide⟩, rfl⟩
  have key {S : AdjTable} {u a c : Vertex} (A : Adm S) (B : BelowABC S) (two : 2 ≤ num S 7) (K : Contractible S u N a c) (hu : dgr S u = 5) (hv : dgr S N = 5)
      (h : T24.has (pats S) (36 + T24.prd (dgr S a) (dgr S c)) ≠ 0) : Up S (36 + T24.prd (dgr S a) (dgr S c)) (r1 S u + r1 S N) (r2 S u + r2 S N) := by
    have fR := merge_fam23c A hN K hu hv (lost_con A K.ab two h).2.2
    obtain ⟨R, ⟨σ, hσ, eR⟩, v⟩ := ih _ fR
    have σN : σ N = N := hσ N hN.ge
    have eR' : merge (rel σ S) (σ.symm u) N = R := by rw [eR, ← merge_rel]; simp [σN]
    have A' := adm_rel σ A
    have hu' : dgr (rel σ S) (σ.symm u) = 5 := by rw [dgr_rel, Equiv.apply_symm_apply]; exact hu
    have hv' : dgr (rel σ S) N = 5 := by rw [dgr_rel, σN]; exact hv
    have K' : Contractible (rel σ S) (σ.symm u) N (σ.symm a) (σ.symm c) := by
      have c1 : hood S u ∩ hood S N = {a, c} := by ext i; rw [mem_inter, hood_mem, hood_mem, K.common]; simp
      have c2 : hood (rel σ S) (σ.symm u) ∩ hood (rel σ S) N = {σ.symm a, σ.symm c} := by
        rw [com_rel_iff, Equiv.apply_symm_apply, σN, c1]; simp
      have l := lost_con A K.ab two h
      have g := Class.con_ok A' (by change S (σ (σ.symm u)) (σ N) = true; rw [Equiv.apply_symm_apply, σN]; exact K.edge) c2
        (by rw [dgr_rel, Equiv.apply_symm_apply]; exact l.1) (by rw [dgr_rel, Equiv.apply_symm_apply]; exact l.2.1)
      obtain ⟨a', c', K''⟩ := A'.mesh.contract_of_good g
      have c3 : ({a', c'} : Finset Vertex) = {σ.symm a, σ.symm c} := by rw [← c2]; ext i; rw [mem_inter, hood_mem, hood_mem, K''.common]; simp
      have ne := K''.ab
      have m1 : a' = σ.symm a ∨ a' = σ.symm c := by have : a' ∈ ({σ.symm a, σ.symm c} : Finset Vertex) := by { rw [← c3]; simp }
                                                    simpa using this
      have m2 : c' = σ.symm a ∨ c' = σ.symm c := by have : c' ∈ ({σ.symm a, σ.symm c} : Finset Vertex) := by { rw [← c3]; simp }
                                                    simpa using this
      rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2
      · exact absurd (e1.trans e2.symm) ne
      · rw [← e1, ← e2]; exact K''
      · rw [← e1, ← e2]; exact con_comm K''
      · exact absurd (e1.trans e2.symm) ne
    have r := con_last A' (below_rel σ B) (by rw [num_rel]; exact two) hN K' hu' hv' eR' (by rw [eR]; exact fR.rel hσ) v
      (by rw [pats_rel _ A.mesh.sym A.mesh.loop, dgr_rel, dgr_rel, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact h)
    simp only [dgr_rel, r1_rel, r2_rel, Equiv.apply_symm_apply, σN] at r
    exact r.rel A.mesh
  -- the last vertex becomes an end of the edge
  obtain ⟨τ, τN, ττ⟩ : ∃ τ : Equiv.Perm Vertex, τ N = z ∧ ∀ x, τ (τ x) = x := ⟨Equiv.swap z N, Equiv.swap_apply_right z N, Equiv.swap_apply_self z N⟩
  have A' := adm_rel τ A
  obtain ⟨l1, l2, -⟩ := lost_con A ac two h
  have c2 : hood (rel τ T) (τ y) ∩ hood (rel τ T) N = {τ a, τ c} := by rw [com_rel_iff, ττ, τN, com]; simp [ττ]
  have g := Class.con_ok A' (by change T (τ (τ y)) (τ N) = true; rw [ττ, τN]; exact e) c2 (by rw [dgr_rel, ττ]; exact l1) (by rw [dgr_rel, ττ]; exact l2)
  obtain ⟨a', c', K⟩ := A'.mesh.contract_of_good g
  have c3 : ({a', c'} : Finset Vertex) = {τ a, τ c} := by rw [← c2]; ext i; rw [mem_inter, hood_mem, hood_mem, K.common]; simp
  have val : T24.prd (dgr (rel τ T) a') (dgr (rel τ T) c') = T24.prd (dgr T a) (dgr T c) := by
    have m1 : a' = τ a ∨ a' = τ c := by have : a' ∈ ({τ a, τ c} : Finset Vertex) := by { rw [← c3]; simp }
                                        simpa using this
    have m2 : c' = τ a ∨ c' = τ c := by have : c' ∈ ({τ a, τ c} : Finset Vertex) := by { rw [← c3]; simp }
                                        simpa using this
    rw [dgr_rel, dgr_rel]
    rcases m1 with e1 | e1 <;> rcases m2 with e2 | e2
    · exact absurd (e1.trans e2.symm) K.ab
    · rw [e1, e2, ττ, ττ]
    · rw [e1, e2, ττ, ττ, prd_comm]
    · exact absurd (e1.trans e2.symm) K.ab
  have r := key A' (below_rel τ B) (by rw [num_rel]; exact two) K (by rw [dgr_rel, ττ]; exact hy) (by rw [dgr_rel, τN]; exact hz) (by rw [val, pats_rel _ A.mesh.sym A.mesh.loop]; exact h)
  rw [val, r1_rel, r1_rel, r2_rel, r2_rel, ττ, τN] at r
  exact r.rel A.mesh
end
end P24.Walk
