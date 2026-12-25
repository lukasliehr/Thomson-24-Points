import P24.WalkSplit
/-! # The induction: every triangulation of the family of order 6, ..., 24 is met by the traversal -/
namespace P24.Walk
open Finset Hull24
section
variable {n : ℕ} {T : AdjTable}
theorem merge_fam5 (f : Fam (n+1) T) {u N a c : Vertex} (hN : N.val = n) (C : Contractible T u N a c) (hu : dgr T u = 5) (hv : dgr T N = 5) : Fam n (merge T u N) := by
  have t := f.toTri.merge C hN (by omega)
  refine ⟨t, le_trans (card_le_card ?_) f.one7⟩
  intro x hx
  rw [mem_dset] at hx ⊢
  by_cases xv : x = N
  · rw [xv, merge_dgr_v] at hx; omega
  by_cases xu : x = u
  · have := merge_dgr_u C; rw [xu] at hx; omega
  · have := merge_dgr C xu xv; have := f.high x; omega
theorem split_core {u N x y : Vertex} (C : Contractible T u N x y) (hu : dgr T u = 5) (hv : dgr T N = 5) (m' : Mesh (merge T u N)) :
    ∃ T' j k, (T' = T ∨ T' = rel (Equiv.swap u N) T) ∧ j ≠ k ∧ (x ≠ j ∧ x ≠ k ∧ y ≠ j ∧ y ≠ k) ∧ merge T u N u j = true ∧ merge T u N u k = true ∧
      T24.opp (word (merge T u N)) u.val x.val = y.val ∧ T24.mov (word (merge T u N)) u.val x.val = wd {j, k} ∧
      T' = splT (merge T u N) N u (insert u ({x, y} ∪ {j, k})) {j, k} := by
  have d6 : dgr (merge T u N) u = 6 := by have := merge_dgr_u C; omega
  obtain ⟨j, k, c', q, l, L, nd, o1, o2⟩ := opp_mov m' d6 C.mark_a
  have H := halves C hu hv
  have hj : j ∈ hood (merge T u N) u ∩ hood (merge T u N) x := by rw [L.ca]; simp
  have uk : k ∈ hood (merge T u N) u := by rw [L.hood_eq]; simp
  rw [mem_inter] at hj
  have jx : j ≠ x := (m'.distinct (hood_mem.mp hj.2)).symm
  have jy : j ≠ y := fun e => by have := hood_mem.mp hj.2; rw [e, H.ac] at this; exact absurd this (by simp)
  have jk : j ≠ k := by simp only [List.nodup_cons, List.mem_cons, not_or] at nd; exact nd.2.1.1
  have pq : j ∈ half T u N x y ∨ j ∈ half T N u x y := by
    have := hj.1; rw [H.eq] at this; simp only [mem_union, mem_insert, mem_singleton] at this; tauto
  have side {P Q : Finset Vertex} (H' : Halves (merge T u N) u x y P Q) (hp : j ∈ P) : c' = y ∧ P = {j, k} ∧ (x ≠ j ∧ x ≠ k ∧ y ≠ j ∧ y ≠ k) := by
    obtain ⟨h1, h2⟩ := H'.main m' L nd hp
    have kP : k ∈ P := by rw [h2]; simp
    exact ⟨h1, h2, fun e => H'.aP (e ▸ hp), fun e => H'.aP (e ▸ kP), fun e => H'.cP (e ▸ hp), fun e => H'.cP (e ▸ kP)⟩
  rcases pq with h | h
  · obtain ⟨h1, h2, h3⟩ := side H h
    refine ⟨T, j, k, .inl rfl, jk, h3, hood_mem.mp hj.1, hood_mem.mp uk, h1 ▸ o1, o2, ?_⟩
    have k1 := (half_card C hv).2
    rw [h2] at k1
    have hh : ∀ z ∈ ({j, k} : Finset Vertex), T N z = true ∧ z ≠ u ∧ z ≠ x ∧ z ≠ y := fun z hz => by rw [← h2] at hz; exact mem_half.mp hz
    exact (split_eq C k1 (fun e => (hh _ e).2.1 rfl) (fun e => (hh _ e).2.2.1 rfl) (fun e => (hh _ e).2.2.2 rfl)).symm
  · obtain ⟨h1, h2, h3⟩ := side (H.swap m') h
    refine ⟨rel (Equiv.swap u N) T, j, k, .inr rfl, jk, h3, hood_mem.mp hj.1, hood_mem.mp uk, h1 ▸ o1, o2, ?_⟩
    have C' := con_flip C
    have k1 := (half_card C' (by rw [dgr_rel]; simpa using hu)).2
    have eh : half (rel (Equiv.swap u N) T) u N x y = {j, k} := by
      rw [← h2]
      ext z
      rw [mem_half, mem_half]
      change T (Equiv.swap u N N) (Equiv.swap u N z) = true ∧ _ ↔ _
      rw [Equiv.swap_apply_right]
      by_cases zu : z = u
      · rw [zu, C.loop]; simp
      by_cases zN : z = N
      · rw [zN, Equiv.swap_apply_right, C.loop]; simp
      rw [Equiv.swap_apply_of_ne_of_ne zu zN]; tauto
    rw [eh] at k1
    have hh : ∀ z ∈ ({j, k} : Finset Vertex), rel (Equiv.swap u N) T N z = true ∧ z ≠ u ∧ z ≠ x ∧ z ≠ y := fun z hz => by rw [← eh] at hz; exact mem_half.mp hz
    have := split_eq C' k1 (fun e => (hh _ e).2.1 rfl) (fun e => (hh _ e).2.2.1 rfl) (fun e => (hh _ e).2.2.2 rfl)
    rw [merge_swap C.sym] at this
    exact this.symm
theorem rkC_comm (T : AdjTable) (y z : Vertex) : rkC T y z = rkC T z y := by
  unfold rkC; rw [Nat.add_comm (r1 T y), Nat.add_comm (r2 T y)]
theorem step_con_last (roots : Roots) (h6 : 6 ≤ n) (n0 : n ≤ 23) (ih : ∀ R, Fam n R → Seen n R) (f : Fam (n+1) T) (no : ∀ i, dgr T i ≠ 4)
    {N y : Vertex} (hN : N.val = n) (hy : dgr T y = 5) (hz : dgr T N = 5) (g : Mesh.Good T y N) {r : ℕ} (e : r = rkC T y N) :
    Seen (n+1) T ∨ ∃ r', r < r' ∧ ConR T r' := by
  obtain ⟨a0, c0, C0⟩ := f.mesh.contract_of_good g
  obtain ⟨R, ⟨σ, hσ, eR⟩, v⟩ := ih _ (merge_fam5 f hN C0 hy hz)
  have σN : σ N = N := hσ N hN.ge
  have fx : ∀ i, n + 1 ≤ i.val → σ i = i := fun i hi => hσ i (by omega)
  have eR' : R = merge (rel σ T) (σ.symm y) N := by rw [eR, ← merge_rel]; simp [σN]
  have f2 : Fam (n+1) (rel σ T) := f.rel fx
  have g2 : Mesh.Good (rel σ T) (σ.symm y) N := good_rel σ (by simpa [σN] using g)
  have hy2 : dgr (rel σ T) (σ.symm y) = 5 := by rw [dgr_rel]; simpa using hy
  have hz2 : dgr (rel σ T) N = 5 := by rw [dgr_rel, σN]; exact hz
  have no2 : ∀ i, dgr (rel σ T) i ≠ 4 := fun i => by rw [dgr_rel]; exact no _
  have er : r = rkC (rel σ T) (σ.symm y) N := by rw [e, rkC_rel]; simp [σN]
  suffices Seen (n+1) (rel σ T) ∨ ∃ r', r < r' ∧ ConR (rel σ T) r' from
    this.imp (fun h => h.rel fx) fun ⟨r', h1, h2⟩ => ⟨r', h1, h2.rel σ⟩
  generalize rel σ T = S at *
  generalize σ.symm y = u at *
  clear eR
  obtain ⟨a, c, C⟩ := f2.mesh.contract_of_good g2
  have fR : Fam n R := by rw [eR']; exact merge_fam5 f2 hN C hy2 hz2
  have uN := C.distinct
  have dR {i : Vertex} (iu : i ≠ u) (iv : i ≠ N) : dgr R i + (if i = a ∨ i = c then 1 else 0) = dgr S i := by rw [eR']; exact merge_dgr C iu iv
  have dRu : dgr R u = 6 := by have := merge_dgr_u C; rw [eR']; omega
  have dRN : dgr R N = 0 := by rw [eR']; exact merge_dgr_v
  have sub4 : dset R 4 ⊆ {a, c} := by
    intro i hi
    rw [mem_dset] at hi
    by_contra k
    simp only [mem_insert, mem_singleton] at k
    have := dR (i := i) (fun e => by rw [e] at hi; omega) (fun e => by rw [e] at hi; omega)
    rw [if_neg k, hi] at this; exact no2 i this.symm
  -- the order in which the program sees the two marked vertices
  have pick : ∃ x y, Contractible S u N x y ∧ ({x, y} : Finset Vertex) = {a, c} ∧ (dset R 4 = ∅ → y.val < x.val) ∧ (dset R 4 ≠ ∅ → T24.low (wd (dset R 4)) = wd {x}) := by
    by_cases e4 : dset R 4 = ∅
    · rcases lt_or_gt_of_ne C.ab with lt | gt
      · exact ⟨c, a, con_comm C, pair_comm _ _, fun _ => lt, fun k => absurd e4 k⟩
      · exact ⟨a, c, C, rfl, fun _ => gt, fun k => absurd e4 k⟩
    · obtain ⟨i, hi, -, hl⟩ := ix_low (nonempty_iff_ne_empty.mpr e4)
      have := sub4 hi
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact ⟨_, _, C, rfl, fun k => absurd k e4, fun _ => hl⟩
      · exact ⟨_, _, con_comm C, pair_comm _ _, fun k => absurd k e4, fun _ => hl⟩
  obtain ⟨x, y', C', exy, ord, ord'⟩ := pick
  rw [← exy] at sub4
  have hx := C'.marker (.inl rfl); have hy' := C'.marker (.inr rfl)
  have dR' {i : Vertex} (hi : i ∈ ({x, y'} : Finset Vertex)) : dgr R i + 1 = dgr S i := by
    have t : i ≠ u ∧ i ≠ N := by
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl; exacts [⟨hx.1, hx.2.1⟩, ⟨hy'.1, hy'.2.1⟩]
    have := dR t.1 t.2
    rwa [if_pos (by rw [exy] at hi; simpa using hi)] at this
  have x7 : dgr R x ≠ 7 := by have := dR' (i := x) (by simp); have := f2.high x; omega
  have y7 : dgr R y' ≠ 7 := by have := dR' (i := y') (by simp); have := f2.high y'; omega
  have sev : (dset R 7).card + (({x, y'} : Finset Vertex) ∩ dset R 6).card ≤ 1 := by
    refine le_trans ?_ f2.one7
    have h7 : ∀ i ∈ ({x, y'} : Finset Vertex), dgr R i ≠ 7 := fun i hi => by
      simp only [mem_insert, mem_singleton] at hi; rcases hi with rfl | rfl; exacts [x7, y7]
    rw [← card_union_of_disjoint (by
      rw [disjoint_left]; intro i h1 h2; rw [mem_dset] at h1; exact h7 i (mem_inter.mp h2).1 h1)]
    apply card_le_card
    intro i hi
    rw [mem_dset]
    rcases mem_union.mp hi with h | h
    · rw [mem_dset] at h
      have nx : i ∉ ({x, y'} : Finset Vertex) := fun k => h7 i k h
      have := dR (i := i) (fun e => by rw [e] at h; omega) (fun e => by rw [e] at h; omega)
      rw [if_neg (by rw [exy] at nx; simpa using nx), h] at this; exact this.symm
    · obtain ⟨h1, h2⟩ := mem_inter.mp h
      rw [mem_dset] at h2
      have := dR' h1; omega
  -- the program runs over this split
  have m' : Mesh (merge S u N) := eR' ▸ fR.mesh
  obtain ⟨S', j, k, eS, jk, ⟨xj, xk, yj, yk⟩, uj, uk, o1, o2, sp⟩ := split_core C' hy2 hz2 m'
  rw [← eR'] at uj uk o1 o2 sp
  obtain ⟨H, h⟩ := v.fam fR hN n0
  obtain ⟨H1, h1⟩ := (fam_split fR.toTri.dg h).2.2 ((card_le_card sub4).trans card_le_two)
  have ux : R u x = true := by rw [eR']; exact C'.mark_a
  have uy : R u y' = true := by rw [eR']; exact C'.mark_b
  obtain ⟨-, H2, h2⟩ := fspl_sound (n := N) (rt := T24.rootAt) (visit := T24.walk T24.rootAt T24.keyAt (24 - (n+1)) (n+1)) dRu ux C'.ab o1 o2 x7 y7 sev sub4 ord ord'
    (by rw [hN]; exact h1)
  have fx' : ∀ i : Vertex, n + 1 ≤ i.val → Equiv.swap u N i = i := swap_fix (f2.toTri.lt (by rw [hy2]; decide)) (by omega)
  have fS : Fam (n+1) S' := by
    rcases eS with rfl | rfl
    · exact f2
    · exact f2.rel fx'
  have back1 : Seen (n+1) S' → Seen (n+1) S := by
    rcases eS with rfl | rfl
    · exact id
    · exact fun h => h.rel fx'
  have back2 {r : ℕ} : ConR S' r → ConR S r := by
    rcases eS with rfl | rfl
    · exact id
    · exact fun h => h.rel _
  have er' : r = rkC S' u N := by
    rcases eS with rfl | rfl
    · exact er
    · rw [er, rkC_rel, rkC_comm]; simp
  have := fsp2_sound (n := N) fR.mesh.loop (fR.toTri.off hN.ge) C'.ab jk ux uy uj uk xj xk yj yk fR.high (by rw [← sp]; exact fS.high) (by rw [← sp]; exact fS.mesh) h2
  simp only [← sp] at this
  rcases this with ⟨H3, h⟩ | ⟨p, q, h1, h2, h3, h4⟩ | ⟨H3, h⟩
  · exact .inl (back1 (Vis.seen ⟨H3, h⟩))
  · exact .inr ⟨_, by rw [er']; exact h4, back2 ⟨p, q, h1, h2, h3, rfl⟩⟩
  · rw [hN] at h
    exact .inl (back1 (reg_sound roots (by omega) (by omega) fS.mesh.sym fS.bel fS.ne fS.high h))
theorem step_con (roots : Roots) (h6 : 6 ≤ n) (n0 : n ≤ 23) (ih : ∀ R, Fam n R → Seen n R) (f : Fam (n+1) T) (no : ∀ i, dgr T i ≠ 4) {r : ℕ} (hr : ConR T r) :
    Seen (n+1) T ∨ ∃ r', r < r' ∧ ConR T r' := by
  obtain ⟨y, z, hy, hz, g, e⟩ := hr
  let N : Vertex := ⟨n, by omega⟩
  have zn : z.val < n + 1 := f.toTri.lt (by rw [hz]; decide)
  have fx := swap_fix (n := n+1) zn (show N.val < n+1 from Nat.lt_succ_self n)
  have g' : Mesh.Good (rel (Equiv.swap z N) T) ((Equiv.swap z N) y) N := good_rel _ (by simpa using g)
  rcases step_con_last roots h6 n0 ih (f.rel fx) (fun i => by rw [dgr_rel]; exact no _) rfl (by rw [dgr_rel]; simpa using hy) (by rw [dgr_rel]; simpa using hz) g'
    (r := r) (by rw [e, rkC_rel]; simp) with h | ⟨r', h1, h2⟩
  · exact .inl (h.rel fx)
  · exact .inr ⟨r', h1, h2.rel _⟩
theorem DelR.lt (dg : ∀ i, dgr T i ≤ 7) {r : ℕ} (h : DelR T r) : r < 2^160 := by
  obtain ⟨y, a, b, c, d, -, e⟩ := h
  have h1 := rkD_lt dg a b; have h2 := r1_lt T y dg; have h3 := r2_lt T y (dg y); have h4 := r3_lt T y dg
  rw [e]; unfold rkV
  generalize rkD T a b = x1 at *; generalize r1 T y = x2 at *; generalize r2 T y = x3 at *; generalize r3 T y = x4 at *
  omega
theorem ConR.lt (dg : ∀ i, dgr T i ≤ 7) {r : ℕ} (h : ConR T r) : r < 2^160 := by
  obtain ⟨y, z, -, -, -, e⟩ := h
  have h2 := r1_lt T y dg; have h3 := r2_lt T y (dg y); have h4 := r1_lt T z dg; have h5 := r2_lt T z (dg z)
  rw [e]; unfold rkC
  generalize r1 T y = x1 at *; generalize r1 T z = x2 at *; generalize r2 T y = x3 at *; generalize r2 T z = x4 at *
  omega
theorem step_seen (roots : Roots) (h6 : 6 ≤ n) (n0 : n ≤ 23) (ih : ∀ R, Fam n R → Seen n R) (f : Fam (n+1) T) : Seen (n+1) T := by
  by_cases h : ∃ y, dgr T y = 4
  · obtain ⟨y, hy⟩ := h
    obtain ⟨a, b, c, d, D⟩ := del_exists f.toTri (by omega) (by omega) hy
    exact climb (fun r => DelR.lt f.high) (fun r hr => step_del roots h6 n0 ih f hr) ⟨y, a, b, c, d, D, rfl⟩
  · push Not at h
    obtain ⟨y, z, g, hy, hz⟩ := good_five f.toTri (by omega) h
    exact climb (fun r => ConR.lt f.high) (fun r hr => step_con roots h6 n0 ih f h hr) ⟨y, z, hy, hz, g, rfl⟩
/-! ### The octahedron -/
theorem root_seen (roots : Roots) {j n : ℕ} {R : AdjTable} (n0 : 0 < n) (hn : n ≤ 24) (s3 : T24.rootAt j = word R) (b : Bel T n)
    (ne : ∀ i : Vertex, i.val < n → hood T i ≠ ∅) (dg : ∀ i, dgr T i ≤ 7) {σ : Equiv.Perm Vertex} (h1 : ∀ i, n ≤ i.val → σ i = i) (h2 : R = rel σ T) : Seen n T := by
  have hood_ne (i : Vertex) (hi : i.val < n) : hood R i ≠ ∅ := by
    rw [h2, hood_rel, Ne, map_eq_empty]; exact ne _ ((fix_lt h1 i).mpr hi)
  have bR : Bel R n := fun i hi => by
    rw [h2, hood_rel, map_eq_empty]; exact b _ (not_lt.mp fun k => absurd ((fix_lt h1 i).mp k) (not_lt.mpr hi))
  have hj : j < 6689 := by
    by_contra k
    have : T24.rootAt j = 0 := (T24.roots_table j).1.mpr (not_lt.mp k)
    exact hood_ne ⟨0, by norm_num⟩ n0 (bel_word (by rw [← s3, this]) _)
  obtain ⟨hs, k⟩ := roots j hj
  refine ⟨R, ⟨σ, h1, h2⟩, T24.join hs, ?_⟩
  have dR (i : Vertex) : dgr R i ≤ 7 := by rw [h2, dgr_rel]; exact dg _
  unfold T24.rootGood T24.rootOK T24.rootOK1 at k
  rw [s3, ordOf_word hn bR hood_ne, degs_word, nbrs_word R dR] at k
  change T24.walk T24.rootAt T24.keyAt (24 - n) n (word R) (dw R) (nb R) (T24.join hs) = 1 at k
  rw [k]; exact one_ne_zero
def Root0 : Prop := T24.rootAt 0 = 0xf0000000f00000033000000330000003c0000003c
theorem oct_word : tabOf 0xf0000000f00000033000000330000003c0000003c = octahedral := by
  have : ∀ i j : Fin 24, tabOf 0xf0000000f00000033000000330000003c0000003c i j = octahedral i j := by decide +kernel
  exact funext fun i => funext fun j => this i j
theorem oct_off (i j : Vertex) (h : 6 ≤ i.val) : octahedral i j = false := by
  have : ∀ i j : Fin 24, 6 ≤ i.val → octahedral i j = false := by decide +kernel
  exact this i j h
theorem oct_on (i : Vertex) (h : i.val < 6) : ∃ j, octahedral i j = true := by
  have : ∀ i : Fin 24, i.val < 6 → ∃ j, octahedral i j = true := by decide +kernel
  exact this i h
theorem base_seen (roots : Roots) (zero : Root0) (f : Fam 6 T) : Seen 6 T := by
  have c6 : (support T).card = 6 := by rw [f.supp, card_lows (by norm_num)]
  obtain ⟨σ, hσ⟩ := same_rel.mp (Base.identify (Base.six_of_sum f.mesh c6 (f.toTri.weight (by norm_num))))
  have inv (i : Vertex) : (σ i).val < 6 ↔ i.val < 6 := by
    rw [← mem_lows, ← f.supp, mem_support]
    constructor
    · rintro ⟨j, hj⟩; by_contra k
      have := oct_off i (σ.symm j) (not_lt.mp k)
      rw [hσ] at this; simp only [rel, Equiv.apply_symm_apply] at this; rw [hj] at this; exact absurd this (by simp)
    · intro h; obtain ⟨j, hj⟩ := oct_on i h
      rw [hσ] at hj; exact ⟨_, hj⟩
  let τ : Equiv.Perm Vertex := Equiv.Perm.ofSubtype (σ.subtypePerm (p := fun i : Vertex => i.val < 6) inv)
  have t1 (i : Vertex) (h : i.val < 6) : τ i = σ i := Equiv.Perm.ofSubtype_apply_of_mem (p := fun i : Vertex => i.val < 6) (σ.subtypePerm (p := fun i : Vertex => i.val < 6) inv) h
  have t2 (i : Vertex) (h : 6 ≤ i.val) : τ i = i := Equiv.Perm.ofSubtype_apply_of_not_mem (p := fun i : Vertex => i.val < 6) (σ.subtypePerm (p := fun i : Vertex => i.val < 6) inv) (not_lt.mpr h)
  have off (i j : Vertex) (h : 6 ≤ i.val) : T i j = false := by
    have := f.toTri.zero h
    by_contra k
    have : j ∈ hood T i := by simpa using k
    rw [f.toTri.zero h] at this; simp at this
  have e : octahedral = rel τ T := by
    funext i j
    by_cases hi : i.val < 6
    · by_cases hj : j.val < 6
      · rw [hσ]; change T _ _ = T _ _; rw [t1 i hi, t1 j hj]
      · have h1 := oct_off j i (not_lt.mp hj)
        have h2 : T (τ i) (τ j) = false := by rw [t2 j (not_lt.mp hj), f.mesh.sym]; exact off _ _ (not_lt.mp hj)
        change _ = T (τ i) (τ j)
        rw [h2]
        have : octahedral i j = octahedral j i := by rw [hσ]; exact f.mesh.sym _ _
        rw [this, h1]
    · rw [oct_off i j (not_lt.mp hi)]; change _ = T (τ i) (τ j)
      rw [t2 i (not_lt.mp hi)]; exact (off _ _ (not_lt.mp hi)).symm
  obtain ⟨R, -, -, s3⟩ := graph_of (T24.roots_table 0).2
  have eR : R = octahedral := by
    rw [← oct_word, ← tabOf_word R, ← s3, zero]
  exact root_seen roots (by norm_num) (by norm_num) (s3.trans (by rw [eR])) f.bel f.ne f.high t2 e
theorem fam_seen (roots : Roots) (zero : Root0) : ∀ n, 6 ≤ n → n ≤ 24 → ∀ T, Fam n T → Seen n T := by
  intro n h
  induction n, h using Nat.le_induction with
  | base => exact fun _ T f => base_seen roots zero f
  | succ n h ih => exact fun h' T f => step_seen roots h (by omega) (ih (by omega)) f
end
end P24.Walk
