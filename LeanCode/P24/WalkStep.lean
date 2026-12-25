import P24.WalkNode
import P24.WalkGood
/-! # One more vertex: every member of the family is met by the traversal -/
namespace P24.Walk
open Finset Hull24
/-! ### Relabelling -/
section
variable {T : AdjTable} (σ : Equiv.Perm Vertex)
theorem rkV_rel (v : Vertex) : rkV (rel σ T) v = rkV T (σ v) := by simp only [rkV, r1_rel, r2_rel, r3_rel]
theorem rkD_rel (a b : Vertex) : rkD (rel σ T) a b = rkD T (σ a) (σ b) := by simp only [rkD, r1_rel, r2_rel, dgr_rel]
theorem rkC_rel (a b : Vertex) : rkC (rel σ T) a b = rkC T (σ a) (σ b) := by simp only [rkC, r1_rel, r2_rel]
theorem good_rel {y z : Vertex} (g : Mesh.Good T (σ y) (σ z)) : Mesh.Good (rel σ T) y z := by
  refine ⟨g.1, fun i j iz jy h1 h2 h3 h4 => ?_⟩
  exact g.2 (σ i) (σ j) (σ.injective.ne iz) (σ.injective.ne jy) h1 h2 h3 h4
theorem good_rel' {y z : Vertex} (g : Mesh.Good (rel σ T) y z) : Mesh.Good T (σ y) (σ z) := by
  have := good_rel (T := rel σ T) σ.symm (y := σ y) (z := σ z) (by simpa using g)
  rwa [rel_symm] at this
theorem com_rel_iff (a b : Vertex) (K : Finset Vertex) : hood (rel σ T) a ∩ hood (rel σ T) b = K ↔ hood T (σ a) ∩ hood T (σ b) = K.map σ.toEmbedding := by
  rw [com_rel]
  constructor
  · rintro rfl; ext x; simp
  · intro h; rw [h]; ext x; simp
theorem del_rel {y a b c d : Vertex} : Del (rel σ T) y a b c d ↔ Del T (σ y) (σ a) (σ b) (σ c) (σ d) := by
  have h (i : Vertex) (K : Finset Vertex) : hood (rel σ T) i = K ↔ hood T (σ i) = K.map σ.toEmbedding := by
    rw [hood_rel]; constructor
    · rintro rfl; ext x; simp
    · intro h; rw [h]; ext x; simp
  constructor
  · intro D
    exact ⟨by rw [(h _ _).mp D.hood_eq]; simp [map_insert], (dgr_rel σ T y).symm.trans D.four, σ.injective.ne D.ab, σ.injective.ne D.cd, D.nab, D.ncd,
      by rw [(com_rel_iff σ _ _ _).mp D.free]; simp [map_insert]⟩
  · intro D
    exact ⟨by rw [h, D.hood_eq]; simp [map_insert], (dgr_rel σ T y).trans D.four, fun e => D.ab (congrArg σ e), fun e => D.cd (congrArg σ e), D.nab, D.ncd,
      by rw [com_rel_iff, D.free]; simp [map_insert]⟩
end
theorem Seen.rel {n : ℕ} {T : AdjTable} {σ : Equiv.Perm Vertex} (h : ∀ i, n ≤ i.val → σ i = i) (s : Seen n (rel σ T)) : Seen n T := by
  obtain ⟨R, ⟨τ, hτ, e⟩, v⟩ := s
  exact ⟨R, ⟨τ.trans σ, fun i hi => by simp [hτ i hi, h i hi], by rw [e, rel_rel]⟩, v⟩
theorem Vis.seen {n : ℕ} {T : AdjTable} (v : Vis n T) : Seen n T := ⟨T, ⟨Equiv.refl _, fun _ _ => rfl, rfl⟩, v⟩
theorem swap_fix {n : ℕ} {y z : Vertex} (hy : y.val < n) (hz : z.val < n) (i : Vertex) (h : n ≤ i.val) : Equiv.swap y z i = i :=
  Equiv.swap_apply_of_ne_of_ne (fun e => by rw [e] at h; omega) (fun e => by rw [e] at h; omega)

/-! ### Reductions with their ranks -/
def DelR (T : AdjTable) (r : ℕ) : Prop := ∃ y a b c d, Del T y a b c d ∧ r = rkV T y * 2^64 + rkD T a b
def ConR (T : AdjTable) (r : ℕ) : Prop := ∃ y z, dgr T y = 5 ∧ dgr T z = 5 ∧ Mesh.Good T y z ∧ r = rkC T y z
theorem DelR.rel {T : AdjTable} (σ : Equiv.Perm Vertex) {r : ℕ} (h : DelR (rel σ T) r) : DelR T r := by
  obtain ⟨y, a, b, c, d, D, e⟩ := h
  exact ⟨σ y, σ a, σ b, σ c, σ d, (del_rel σ).mp D, by rw [e, rkV_rel, rkD_rel]⟩
theorem ConR.rel {T : AdjTable} (σ : Equiv.Perm Vertex) {r : ℕ} (h : ConR (rel σ T) r) : ConR T r := by
  obtain ⟨y, z, h1, h2, g, e⟩ := h
  exact ⟨σ y, σ z, (dgr_rel σ T y).symm.trans h1, (dgr_rel σ T z).symm.trans h2, good_rel' σ g, by rw [e, rkC_rel]⟩
theorem rkD_lt {T : AdjTable} (dg : ∀ i, dgr T i ≤ 7) (a b : Vertex) : rkD T a b < 2^64 := by
  have h1 := dg a; have h2 := dg b; have h3 := r1_lt T a dg; have h4 := r1_lt T b dg; have h5 := r2_lt T a h1; have h6 := r2_lt T b h2
  unfold rkD
  generalize r1 T a = x1 at *; generalize r1 T b = x2 at *; generalize r2 T a = x3 at *; generalize r2 T b = x4 at *
  generalize dgr T a = x5 at *; generalize dgr T b = x6 at *
  omega
/-- the largest value of a bounded nonempty predicate -/
theorem climb {P : ℕ → Prop} {Q : Prop} {B : ℕ} (hb : ∀ r, P r → r < B) (h : ∀ r, P r → Q ∨ ∃ r', r < r' ∧ P r') {r : ℕ} (hr : P r) : Q := by
  by_contra q
  have : ∀ k r, P r → B ≤ r + k → False := by
    intro k
    induction k with
    | zero => intro r p b; have := hb r p; omega
    | succ k ih =>
      intro r p b
      obtain ⟨r', h1, h2⟩ := (h r p).resolve_left q
      exact ih r' h2 (by omega)
  exact this B r hr (by omega)

/-! ### Insertions -/
section
variable {n : ℕ} {R T : AdjTable} {N a b c d : Vertex}
theorem insT_comm (R : AdjTable) (n a b : Vertex) (X : Finset Vertex) : insT R n b a X = insT R n a b X := by
  funext i j; unfold insT; split_ifs <;> first | rfl | (exfalso; tauto)
theorem walk_succ (rt ky : ℕ → ℕ) (k n A D S H : ℕ) : T24.walk rt ky (k+1) n A D S H =
    T24.ifz k (T24.node23 rt ky (T24.walk rt ky k 24) A D S H) (T24.node rt (T24.walk rt ky k (n+1)) n A D S H) := rfl
theorem Vis.fam (f : Fam n R) (hN : N.val = n) (n0 : n ≤ 23) (v : Vis n R) :
    ∃ H, T24.fam T24.rootAt (T24.walk T24.rootAt T24.keyAt (24 - (n+1)) (n+1)) n (word R) (dw R) (nb R) (mb (Ed R)) H ≠ 0 := by
  obtain ⟨H, h⟩ := v
  have dg : Dg R := f.toTri.dg
  have sym := f.mesh.sym
  rcases Nat.lt_or_ge n 23 with lt | ge
  · obtain ⟨k, hk⟩ : ∃ k, 24 - n = k + 2 := ⟨22 - n, by omega⟩
    have e : 24 - (n+1) = k + 1 := by omega
    rw [hk, walk_succ, ifz_pos (by omega)] at h
    rw [e]
    exact ⟨H, node_split dg sym f.one7 h⟩
  · obtain rfl : n = 23 := le_antisymm n0 ge
    rw [show 24 - 23 = 0 + 1 from rfl, walk_succ, ifz_zero] at h
    rw [show 24 - (23+1) = 0 from rfl]
    have := f.one7
    rcases Nat.eq_zero_or_pos (dset R 7).card with z | p
    · exact (nodeA_split dg sym (card_eq_zero.mp z) h).2.2
    · exact (nodeB_split dg sym (by omega) h).2.2
theorem Fam.bel (f : Fam n T) : Bel T n := fun i hi => f.toTri.zero hi
theorem Fam.ne (f : Fam n T) : ∀ i : Vertex, i.val < n → hood T i ≠ ∅ := fun i hi e => by
  have := f.toTri.low hi; unfold dgr at this; rw [e] at this; simp at this
theorem insT_nX (f : Fam n R) (hN : N.val = n) (ab : R a b = true) (cd : c ≠ d) (com : hood R a ∩ hood R b = {c, d}) :
    Off R N ∧ N ∉ ({a, b} ∪ {c, d} : Finset Vertex) ∧ a ∉ ({c, d} : Finset Vertex) ∧ b ∉ ({c, d} : Finset Vertex) ∧ N ∉ ({c, d} : Finset Vertex) := by
  have off : Off R N := f.toTri.off hN.ge
  have hc : c ∈ hood R a ∩ hood R b := by rw [com]; simp
  have hd : d ∈ hood R a ∩ hood R b := by rw [com]; simp
  rw [mem_inter, hood_mem, hood_mem] at hc hd
  have m := f.mesh
  have h3 : N ∉ ({c, d} : Finset Vertex) := by
    rw [mem_insert, mem_singleton]; rintro (e | e)
    · exact (off.ne hc.1).2 e.symm
    · exact (off.ne hd.1).2 e.symm
  refine ⟨off, ?_, ?_, ?_, h3⟩
  · rw [mem_union, not_or]; refine ⟨?_, h3⟩
    rw [mem_insert, mem_singleton]; rintro (e | e)
    · exact (off.ne ab).1 e.symm
    · exact (off.ne ab).2 e.symm
  · rw [mem_insert, mem_singleton]; rintro (e | e)
    · exact m.distinct hc.1 e
    · exact m.distinct hd.1 e
  · rw [mem_insert, mem_singleton]; rintro (e | e)
    · exact m.distinct hc.2 e
    · exact m.distinct hd.2 e
theorem mem_Ed0 {a b : Vertex} : (a, b) ∈ Ed0 R ↔ R a b = true ∧ b < a ∧ hood R a ∩ hood R b ∩ dset R 7 = ∅ := by
  unfold Ed0; rw [mem_filter, mem_dart]; rfl
theorem mem_Ed {a b : Vertex} : (a, b) ∈ Ed R ↔ (R a b = true ∧ b < a ∧ hood R a ∩ hood R b ∩ dset R 7 = ∅) ∧
    (dset R 7).card + (hood R a ∩ hood R b ∩ dset R 6).card ≤ 1 := by
  unfold Ed; rw [mem_filter, mem_Ed0]; rfl
theorem step_ins (roots : Roots) (f : Fam n R) (hN : N.val = n) (v : Vis n R) (ab : R a b = true) (cd : c ≠ d) (com : hood R a ∩ hood R b = {c, d})
    (ft : Fam (n+1) (insT R N a b ({a, b} ∪ {c, d}))) :
    let T := insT R N a b ({a, b} ∪ {c, d})
    Seen (n+1) T ∨ (∃ v, dgr T v = 4 ∧ rkV T N < rkV T v) ∨ (hood T c ∩ hood T d = {a, b, N} ∧ rkD T a b < rkD T c d) := by
  intro T
  have n0 : n ≤ 23 := by have := N.isLt; omega
  -- the order of the two ends
  wlog lt : b < a generalizing a b with W
  · have gt : a < b := lt_of_le_of_ne (not_lt.mp lt) (f.mesh.distinct ab)
    have e : insT R N b a ({b, a} ∪ {c, d}) = T := by rw [insT_comm, pair_comm b a]
    have := W (f.mesh.rev ab) (by rw [inter_comm]; exact com) (by rw [e]; exact ft) gt
    simp only [e] at this
    rcases this with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨by rw [h.1]; ext x; simp; tauto, by rw [rkD_comm T a b]; exact h.2⟩)
  obtain ⟨off, nX, aC, bC, nC⟩ := insT_nX f hN ab cd com
  obtain ⟨H, h⟩ := v.fam f hN n0
  have dT := insT_deg off ab aC bC nC
  have c2 : ({c, d} : Finset Vertex).card = 2 := card_pair cd
  have mem : (a, b) ∈ Ed R := by
    have h7 : ∀ x ∈ ({c, d} : Finset Vertex), dgr R x ≠ 7 := fun x hx e => by
      have xN : x ≠ N := fun k => nC (k ▸ hx)
      have := ft.high x; rw [dT, if_neg xN, if_pos hx, e] at this; omega
    rw [mem_Ed, com]
    refine ⟨⟨ab, lt, ?_⟩, ?_⟩
    · rw [← disjoint_iff_inter_eq_empty, disjoint_left]
      intro x hx; rw [mem_dset]; exact h7 x hx
    · refine le_trans ?_ ft.one7
      rw [← card_union_of_disjoint (by
        rw [disjoint_left]; intro x hx hy; rw [mem_dset] at hx; rw [mem_inter] at hy; exact h7 x hy.1 hx)]
      apply card_le_card
      intro x hx
      rw [mem_dset, dT]
      rcases mem_union.mp hx with h | h
      · rw [mem_dset] at h
        have xN : x ≠ N := fun k => by rw [k, off.deg] at h; omega
        rw [if_neg xN, if_neg (fun k => h7 x k h), h]
      · rw [mem_inter, mem_dset] at h
        have xN : x ≠ N := fun k => nC (k ▸ h.1)
        rw [if_neg xN, if_pos h.1, h.2]
  obtain ⟨H', h'⟩ := (fam_split f.toTri.dg h).2.1 a b mem
  rw [← hN] at h'
  rcases fins_sound f.mesh.loop off ab cd com f.high ft.high h' with h | h | h | ⟨H'', h⟩
  · rw [hN] at h; exact .inl (Vis.seen h)
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · rw [hN] at h
    exact .inl (reg_sound roots (by omega) (by omega) ft.mesh.sym ft.bel ft.ne ft.high h)
end
/-! ### Deletions exist with larger rank or the graph is seen -/
section
variable {n : ℕ} {T : AdjTable}
theorem merge_fam4 (f : Fam (n+1) T) {N a b c d : Vertex} (hN : N.val = n) (D : Del T N a b c d) : Fam n (merge T a N) := by
  have C := D.contract f.mesh
  have t := f.toTri.merge C hN (by rw [D.four]; have := f.high a; omega)
  refine ⟨t, le_trans (card_le_card ?_) f.one7⟩
  intro x hx
  rw [mem_dset] at hx ⊢
  by_cases xv : x = N
  · rw [xv, merge_dgr_v] at hx; omega
  by_cases xu : x = a
  · have := merge_dgr_u C; rw [D.four] at this; rw [xu] at hx ⊢; omega
  · have := merge_dgr C xu xv; have := f.high x; omega
theorem step_del_last (roots : Roots) (h6 : 6 ≤ n) (n0 : n ≤ 23) (ih : ∀ R, Fam n R → Seen n R) (f : Fam (n+1) T) {N a b c d : Vertex} (hN : N.val = n)
    (D : Del T N a b c d) {r : ℕ} (e : r = rkV T N * 2^64 + rkD T a b) : Seen (n+1) T ∨ ∃ r', r < r' ∧ DelR T r' := by
  have fR := merge_fam4 f hN D
  obtain ⟨R, ⟨σ, hσ, eR⟩, v⟩ := ih _ fR
  have σN : σ N = N := hσ N hN.ge
  have fx : ∀ i, n + 1 ≤ i.val → σ i = i := fun i hi => hσ i (by omega)
  have eR' : R = merge (rel σ T) (σ.symm a) N := by rw [eR, ← merge_rel]; simp [σN]
  have f2 : Fam (n+1) (rel σ T) := f.rel fx
  have D2 : Del (rel σ T) N (σ.symm a) (σ.symm b) (σ.symm c) (σ.symm d) := by rw [del_rel]; simpa [σN] using D
  have fR2 : Fam n R := by rw [eR']; exact merge_fam4 f2 hN D2
  have e2 := D2.insert_eq f2.mesh
  rw [← eR'] at e2
  have er : r = rkV (rel σ T) N * 2^64 + rkD (rel σ T) (σ.symm a) (σ.symm b) := by rw [e, rkV_rel, rkD_rel]; simp [σN]
  -- the merged edge
  have C2 := D2.contract f2.mesh
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne D2.hood_eq D2.four
  have hb (x : Vertex) : rel σ T N x = true ↔ x = σ.symm a ∨ x = σ.symm b ∨ x = σ.symm c ∨ x = σ.symm d := by
    rw [← hood_mem, D2.hood_eq]; simp
  have neN {x : Vertex} (h : rel σ T N x = true) : x ≠ N := fun k => by rw [k, f2.mesh.loop] at h; exact absurd h (by simp)
  have aN := neN ((hb _).mpr (.inl rfl)); have bN := neN ((hb _).mpr (.inr (.inl rfl)))
  have cN := neN ((hb _).mpr (.inr (.inr (.inl rfl)))); have dN := neN ((hb _).mpr (.inr (.inr (.inr rfl))))
  have ab : R (σ.symm a) (σ.symm b) = true := by
    rw [eR', C2.merged_neighbor]; exact ⟨n1.symm, bN, .inr ((hb _).mpr (.inr (.inl rfl)))⟩
  have com : hood R (σ.symm a) ∩ hood R (σ.symm b) = {σ.symm c, σ.symm d} := by
    have k := fR2.mesh.adj _ _ ab
    have (x : Vertex) (hx : x ∈ ({σ.symm c, σ.symm d} : Finset Vertex)) : x ∈ hood R (σ.symm a) ∩ hood R (σ.symm b) := by
      have h1 : x ∈ hood (rel σ T) (σ.symm a) ∩ hood (rel σ T) (σ.symm b) := by
        rw [D2.free]; simp only [mem_insert, mem_singleton] at hx ⊢; tauto
      have xN : x ≠ N := by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exacts [cN, dN]
      have xa : x ≠ σ.symm a := by
        simp only [mem_insert, mem_singleton] at hx; rcases hx with h | h
        · rw [h]; exact n2.symm
        · rw [h]; exact n3.symm
      rw [mem_inter, hood_mem, hood_mem] at h1 ⊢
      rw [eR']
      exact ⟨C2.merged_neighbor.mpr ⟨xa, xN, .inl h1.1⟩, by rw [C2.merge_off n1.symm bN xa xN]; exact h1.2⟩
    exact (eq_of_subset_of_card_le this (by rw [k, card_pair n6])).symm
  have key := step_ins (N := N) roots fR2 hN v ab n6 com (by rw [e2]; exact f2)
  simp only [e2] at key
  have lift {r' : ℕ} (h1 : r < r') (h2 : DelR (rel σ T) r') : ∃ r', r < r' ∧ DelR T r' := ⟨r', h1, h2.rel σ⟩
  rcases key with h | ⟨v, h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl (h.rel fx)
  · obtain ⟨a', b', c', d', D'⟩ := del_exists f2.toTri (by omega) (by omega) h1
    refine .inr (lift ?_ ⟨v, a', b', c', d', D', rfl⟩)
    rw [er]
    have := rkD_lt f2.high (σ.symm a) (σ.symm b)
    generalize rkV (rel σ T) N = x1 at *; generalize rkV (rel σ T) v = x2 at *
    generalize rkD (rel σ T) (σ.symm a) (σ.symm b) = x3 at *; generalize rkD (rel σ T) a' b' = x4 at *
    omega
  · refine .inr (lift ?_ ⟨N, σ.symm c, σ.symm d, σ.symm a, σ.symm b, ⟨?_, D2.four, n6, n1, D2.ncd, D2.nab, h1⟩, rfl⟩)
    · rw [er]; exact Nat.add_lt_add_left h2 _
    · rw [D2.hood_eq]; ext x; simp only [mem_insert, mem_singleton]; tauto
theorem step_del (roots : Roots) (h6 : 6 ≤ n) (n0 : n ≤ 23) (ih : ∀ R, Fam n R → Seen n R) (f : Fam (n+1) T) {r : ℕ} (hr : DelR T r) :
    Seen (n+1) T ∨ ∃ r', r < r' ∧ DelR T r' := by
  obtain ⟨y, a, b, c, d, D, e⟩ := hr
  let N : Vertex := ⟨n, by omega⟩
  have yn : y.val < n + 1 := f.toTri.lt (by rw [D.four]; decide)
  have fx := swap_fix (n := n+1) yn (show N.val < n+1 from Nat.lt_succ_self n)
  have D' : Del (rel (Equiv.swap y N) T) N ((Equiv.swap y N) a) ((Equiv.swap y N) b) ((Equiv.swap y N) c) ((Equiv.swap y N) d) := by
    rw [del_rel]; simpa using D
  rcases step_del_last roots h6 n0 ih (f.rel fx) rfl D' (r := r) (by rw [e, rkV_rel, rkD_rel]; simp) with h | ⟨r', h1, h2⟩
  · exact .inl (h.rel fx)
  · exact .inr ⟨r', h1, h2.rel _⟩
end
end P24.Walk
