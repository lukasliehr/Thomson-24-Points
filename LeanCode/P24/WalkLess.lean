import P24.WalkInto
/-! # Listed deletions: every one leads to a stored graph or to a larger listed reduction -/
namespace P24.Walk
open Finset Hull24
theorem Red.rel {T : AdjTable} {σ : Equiv.Perm Vertex} {q s t : ℕ} (h : Red (rel σ T) q s t) : Red T q s t := by
  have hh {y : Vertex} {K : Finset Vertex} (e : hood (Walk.rel σ T) y = K) : hood T (σ y) = K.map σ.toEmbedding := by
    rw [← e, hood_rel, map_map]; ext x; simp
  have cc {y z a c : Vertex} (e : hood (Walk.rel σ T) y ∩ hood (Walk.rel σ T) z = {a, c}) : hood T (σ y) ∩ hood T (σ z) = {σ a, σ c} := by
    rw [(com_rel_iff σ y z {a, c}).mp e]; simp
  rcases h with ⟨y, a, b, c, d, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | ⟨y, z, a, c, h1, h2, h3, h4, h5, h6, h7, h8⟩ | ⟨y, z, a, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · refine .inl ⟨σ y, σ a, σ b, σ c, σ d, by rw [hh h1]; simp, by rw [← dgr_rel]; exact h2, σ.injective.ne h3, σ.injective.ne h4, h5, h6, ?_, ?_, ?_⟩
    · rw [h7]; simp only [dgr_rel]
    · rw [h8, r1_rel]
    · rw [h9, r2_rel]
  · refine .inr (.inl ⟨σ y, σ z, σ a, σ c, h1, by rw [← dgr_rel]; exact h2, by rw [← dgr_rel]; exact h3, σ.injective.ne h4, cc h5, ?_, ?_, ?_⟩)
    · rw [h6]; simp only [dgr_rel]
    · rw [h7, r1_rel, r1_rel]
    · rw [h8, r2_rel, r2_rel]
  · refine .inr (.inr ⟨σ y, σ z, σ a, σ c, h1, by rw [← dgr_rel]; exact h2, by rw [← dgr_rel]; exact h3, σ.injective.ne h4, cc h5, by rw [← dgr_rel]; exact h6, by rw [← dgr_rel]; exact h7, ?_, ?_, ?_⟩)
    · rw [h8]; simp only [dgr_rel]
    · rw [h9, r1_rel, r1_rel]
    · rw [h10, r2_rel, r2_rel]
theorem Stored.rel {T : AdjTable} {σ : Equiv.Perm Vertex} (h : Stored (rel σ T)) : Stored T := by
  obtain ⟨i, hi, s⟩ := h
  exact ⟨i, hi, Same.trans (Same.symm (same_rel.mpr ⟨σ, rfl⟩)) s⟩
/-- the aim of every step -/
def Up (T : AdjTable) (q s t : ℕ) : Prop := Stored T ∨ Larger T (pats T) q s t
theorem Up.rel {T : AdjTable} (m : Mesh T) {σ : Equiv.Perm Vertex} {q s t : ℕ} (h : Up (rel σ T) q s t) : Up T q s t := by
  rcases h with h | ⟨q', s', t', h1, h2, h3⟩
  · exact .inl h.rel
  · rw [pats_rel σ m.sym m.loop] at h2; exact .inr ⟨q', s', t', h1.rel, h2, h3⟩
section
variable {R : AdjTable} {N a b c d : Vertex}
theorem ins_step (f : Fam 23 R) (hN : N.val = 23) (v : Vis 23 R) (ab : R a b = true) (cd : c ≠ d) (com : hood R a ∩ hood R b = {c, d}) {T : AdjTable}
    (eT : insT R N a b ({a, b} ∪ {c, d}) = T) (A : Adm T) (B : BelowABC T) (ncd : T c d = false) (two : 2 ≤ num T 7)
    (h : T24.has (pats T) (6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d)) ≠ 0) :
    Up T (6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d)) (r1 T N) (r2 T N) := by
  have C := Class.com23 A
  wlog lt : b < a generalizing a b with W
  · have gt : a < b := lt_of_le_of_ne (not_lt.mp lt) (f.mesh.distinct ab)
    rw [prd_comm (dgr T a)] at h ⊢
    exact W (f.mesh.rev ab) (by rw [inter_comm]; exact com) (by rw [insT_comm, pair_comm b a]; exact eT) h gt
  wlog le : dgr R c ≤ dgr R d generalizing c d with W
  · rw [prd_comm (dgr T c)] at h ⊢
    exact W cd.symm ((A.mesh.sym _ _).trans ncd) (by rw [com, pair_comm]) (by rw [pair_comm d c]; exact eT) h (not_le.mp le).le
  subst eT
  exact ins_core f hN v ab cd com lt le A B C ncd two h
end
section
variable {T : AdjTable} {y a b c d : Vertex}
/-- the pattern of a listed deletion: at most one vertex of degree 7 is not lowered -/
theorem lost_seven (A : Adm T) (cd : c ≠ d) (two : 2 ≤ num T 7) (h : T24.has (pats T) (6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d)) ≠ 0) :
    num T 7 ≤ 1 + (({c, d} : Finset Vertex) ∩ dset T 7).card := by
  have hiT : ∀ i, dgr T i ≤ 7 := A.high
  have loT : ∀ i, 4 ≤ dgr T i := A.low
  obtain ⟨pe, m7, m46⟩ := pats_open h
  have q48 := has_lt (by rw [pe]; exact cls_lt _ _ _) h
  obtain ⟨a5, b5⟩ := prd_four (loT a) (hiT a) (loT b) (hiT b) (by omega)
  obtain ⟨c5, d5⟩ := prd_four (loT c) (hiT c) (loT d) (hiT d) (by omega)
  have h1 := hiT a; have h2 := hiT b; have h3 := hiT c; have h4 := hiT d
  have pab : T24.prd (dgr T a) (dgr T b) ≤ 5 := by rw [prd_vals a5 h1 b5 h2]; split_ifs <;> omega
  have table := T24.patterns_table (num T 4) (num T 7) (e77 T) _ (by omega) two (by omega) (e77_lt A.mesh.sym A.mesh.loop m7) q48 (by rw [← pe]; exact h)
  have pcd := prd_vals c5 h3 d5 h4
  have p5 : T24.prd (dgr T c) (dgr T d) ≤ 5 := by rw [pcd]; split_ifs <;> omega
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := lost_vals
  have k7 := card_two cd (dset T 7)
  simp only [mem_dset] at k7
  rcases table with ⟨-, t, -⟩ | ⟨t, -⟩
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : T24.prd (dgr T c) (dgr T d) < 6)] at t
    have cc : dgr T c = 5 ∨ dgr T c = 6 ∨ dgr T c = 7 := by omega
    have cd' : dgr T d = 5 ∨ dgr T d = 6 ∨ dgr T d = 7 := by omega
    rcases cc with e1 | e1 | e1 <;> rcases cd' with e2 | e2 | e2 <;> rw [e1, e2] at pcd t k7 <;> norm_num at pcd k7 <;> rw [pcd] at t <;> omega
  · omega
theorem merge_fam23 (A : Adm T) {N : Vertex} (hN : N.val = 23) (D : Del T N a b c d) (l : num T 7 ≤ 1 + (({c, d} : Finset Vertex) ∩ dset T 7).card) : Fam 23 (merge T a N) := by
  have t := Tri.of_adm A
  have K := D.contract t.mesh
  have hi := t.high a
  refine ⟨t.merge K hN (by rw [D.four]; omega), ?_⟩
  have N7 : dgr (merge T a N) N = 0 := merge_dgr_v
  have sub : dset (merge T a N) 7 ⊆ dset T 7 \ ({c, d} ∩ dset T 7) := by
    intro i hi'
    rw [mem_dset] at hi'
    have iN : i ≠ N := fun e => by rw [e, N7] at hi'; omega
    rw [mem_sdiff, mem_inter, mem_dset]
    by_cases ia : i = a
    · have := merge_dgr_u K; rw [D.four] at this; rw [ia] at hi'; rw [ia]
      refine ⟨by omega, fun k => ?_⟩
      obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne D.hood_eq D.four
      have := k.1; simp only [mem_insert, mem_singleton] at this; tauto
    · have := merge_dgr K ia iN; have h7 := t.high i
      have k : ¬(i = c ∨ i = d) := fun k => by rw [if_pos k] at this; omega
      rw [if_neg k] at this
      exact ⟨by omega, fun k' => k (by simpa using k'.1)⟩
  have := card_le_card sub
  rw [card_sdiff_of_subset inter_subset_right] at this
  have l' : (dset T 7).card ≤ 1 + (({c, d} : Finset Vertex) ∩ dset T 7).card := l
  omega
/-- a deletion of the last vertex, seen from a visited name of the smaller graph -/
theorem del_lift (m : Mesh T) {N : Vertex} (hN : N.val = 23) (D : Del T N a b c d) (fR : Fam 23 (merge T a N)) (ih : ∀ R, Fam 23 R → Seen 23 R) :
    ∃ (σ : Equiv.Perm Vertex) (R : AdjTable) (a' b' c' d' : Vertex), Fam 23 R ∧ Vis 23 R ∧ R a' b' = true ∧ c' ≠ d' ∧ hood R a' ∩ hood R b' = {c', d'} ∧
      rel σ T c' d' = false ∧ insT R N a' b' ({a', b'} ∪ {c', d'}) = rel σ T ∧ σ N = N ∧ σ a' = a ∧ σ b' = b ∧ σ c' = c ∧ σ d' = d := by
  obtain ⟨R, ⟨σ, hσ, eR⟩, v⟩ := ih _ fR
  have σN : σ N = N := hσ N hN.ge
  have eR' : R = merge (rel σ T) (σ.symm a) N := by rw [eR, ← merge_rel]; simp [σN]
  have D2 : Del (rel σ T) N (σ.symm a) (σ.symm b) (σ.symm c) (σ.symm d) := by rw [del_rel]; simpa [σN] using D
  have fR2 : Fam 23 R := by rw [eR]; exact fR.rel hσ
  have m2 := mesh_rel σ m
  have e2 := D2.insert_eq m2
  rw [← eR'] at e2
  have C2 := D2.contract m2
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := four_ne D2.hood_eq D2.four
  have hb (x : Vertex) : rel σ T N x = true ↔ x = σ.symm a ∨ x = σ.symm b ∨ x = σ.symm c ∨ x = σ.symm d := by
    rw [← hood_mem, D2.hood_eq]; simp
  have neN {x : Vertex} (h : rel σ T N x = true) : x ≠ N := fun k => by rw [k, m2.loop] at h; exact absurd h (by simp)
  have bN := neN ((hb _).mpr (.inr (.inl rfl)))
  have cN := neN ((hb _).mpr (.inr (.inr (.inl rfl)))); have dN := neN ((hb _).mpr (.inr (.inr (.inr rfl))))
  have ab : R (σ.symm a) (σ.symm b) = true := by
    rw [eR', C2.merged_neighbor]; exact ⟨n1.symm, bN, .inr ((hb _).mpr (.inr (.inl rfl)))⟩
  have com : hood R (σ.symm a) ∩ hood R (σ.symm b) = {σ.symm c, σ.symm d} := by
    have k := fR2.mesh.adj _ _ ab
    have (x : Vertex) (hx : x ∈ ({σ.symm c, σ.symm d} : Finset Vertex)) : x ∈ hood R (σ.symm a) ∩ hood R (σ.symm b) := by
      have h1 : x ∈ hood (rel σ T) (σ.symm a) ∩ hood (rel σ T) (σ.symm b) := by
        rw [D2.free]; simp only [mem_insert, mem_singleton] at hx; rcases hx with h | h <;> simp [h]
      have xN : x ≠ N := by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl; exacts [cN, dN]
      have xa : x ≠ σ.symm a := by
        simp only [mem_insert, mem_singleton] at hx; rcases hx with h | h
        · rw [h]; exact n2.symm
        · rw [h]; exact n3.symm
      rw [mem_inter, hood_mem, hood_mem] at h1 ⊢
      rw [eR']
      exact ⟨C2.merged_neighbor.mpr ⟨xa, xN, .inl h1.1⟩, by rw [C2.merge_off n1.symm bN xa xN]; exact h1.2⟩
    exact (eq_of_subset_of_card_le this (by rw [k, card_pair n6])).symm
  exact ⟨σ, R, σ.symm a, σ.symm b, σ.symm c, σ.symm d, fR2, v, ab, n6, com, D2.ncd, e2, σN, by simp, by simp, by simp, by simp⟩
/-- **listed deletions** -/
theorem list_del (ih : ∀ R, Fam 23 R → Seen 23 R) (A : Adm T) (B : BelowABC T) (two : 2 ≤ num T 7) (D : Del T y a b c d)
    (h : T24.has (pats T) (6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d)) ≠ 0) :
    Up T (6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d)) (r1 T y) (r2 T y) := by
  obtain ⟨N, hN⟩ : ∃ N : Vertex, N.val = 23 := ⟨⟨23, by decide⟩, rfl⟩
  obtain ⟨τ, τN, ττ⟩ : ∃ τ : Equiv.Perm Vertex, τ N = y ∧ ∀ x, τ (τ x) = x := ⟨Equiv.swap y N, Equiv.swap_apply_right y N, Equiv.swap_apply_self y N⟩
  suffices H : Up (rel τ T) (6 * T24.prd (dgr T a) (dgr T b) + T24.prd (dgr T c) (dgr T d)) (r1 T y) (r2 T y) from H.rel A.mesh
  have D' : Del (rel τ T) N (τ a) (τ b) (τ c) (τ d) := by rw [del_rel, τN, ττ, ττ, ττ, ττ]; exact D
  have A' := adm_rel τ A
  have B' := below_rel τ B
  have two' : 2 ≤ num (rel τ T) 7 := by rw [num_rel]; exact two
  have ds (x : Vertex) : dgr (rel τ T) (τ x) = dgr T x := by rw [dgr_rel, ττ]
  have rs1 : r1 (rel τ T) N = r1 T y := by rw [r1_rel, τN]
  have rs2 : r2 (rel τ T) N = r2 T y := by rw [r2_rel, τN]
  have h' : T24.has (pats (rel τ T)) (6 * T24.prd (dgr (rel τ T) (τ a)) (dgr (rel τ T) (τ b)) + T24.prd (dgr (rel τ T) (τ c)) (dgr (rel τ T) (τ d))) ≠ 0 := by
    rw [ds, ds, ds, ds, pats_rel τ A.mesh.sym A.mesh.loop]; exact h
  rw [← ds a, ← ds b, ← ds c, ← ds d, ← rs1, ← rs2]
  generalize rel τ T = S at *
  clear ds rs1 rs2 D h two A B
  generalize τ a = a, τ b = b, τ c = c, τ d = d at *
  obtain ⟨-, -, -, -, -, cd⟩ := four_ne D'.hood_eq D'.four
  obtain ⟨σ, R, a', b', c', d', fR, v, ab, cd', com, ncd, e, σN, rfl, rfl, rfl, rfl⟩ := del_lift A'.mesh hN D' (merge_fam23 A' hN D' (lost_seven A' cd two' h')) ih
  have r := ins_step fR hN v ab cd' com e (adm_rel σ A') (below_rel σ B') ncd (by rw [num_rel]; exact two') (by
    rw [pats_rel σ A'.mesh.sym A'.mesh.loop, dgr_rel, dgr_rel, dgr_rel, dgr_rel]; exact h')
  rw [dgr_rel, dgr_rel, dgr_rel, dgr_rel, r1_rel, r2_rel, σN] at r
  exact r.rel A'.mesh
end
end P24.Walk
