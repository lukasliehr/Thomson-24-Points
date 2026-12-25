import P24.WalkState
import P24.Interface
/-! # Renaming the vertices -/
namespace P24.Walk
open Finset Hull24
/-- `G` with the new names `σ` -/
def rel (σ : Equiv.Perm Vertex) (G : AdjTable) : AdjTable := fun i j => G (σ i) (σ j)
theorem same_rel {G H : AdjTable} : Same G H ↔ ∃ σ, G = rel σ H :=
  ⟨fun ⟨σ, h⟩ => ⟨σ, funext fun i => funext fun j => h i j⟩, fun ⟨σ, h⟩ => ⟨σ, fun i j => by rw [h]; rfl⟩⟩
theorem rel_rel (σ τ : Equiv.Perm Vertex) (G : AdjTable) : rel σ (rel τ G) = rel (σ.trans τ) G := rfl
theorem rel_symm (σ : Equiv.Perm Vertex) (G : AdjTable) : rel σ.symm (rel σ G) = G := by
  funext i j; simp [rel]
theorem Same.symm {G H : AdjTable} (h : Same G H) : Same H G := by
  obtain ⟨σ, rfl⟩ := same_rel.mp h; exact same_rel.mpr ⟨σ.symm, (rel_symm σ H).symm⟩
theorem Same.trans {G H K : AdjTable} (h : Same G H) (k : Same H K) : Same G K := by
  obtain ⟨σ, rfl⟩ := same_rel.mp h; obtain ⟨τ, rfl⟩ := same_rel.mp k; exact same_rel.mpr ⟨σ.trans τ, rfl⟩
theorem Same.refl (G : AdjTable) : Same G G := ⟨Equiv.refl _, fun _ _ => rfl⟩
/-- a property that survives renaming holds for equivalent tables together -/
theorem inv_iff {P : AdjTable → Prop} (h : ∀ σ G, P G → P (rel σ G)) {G H : AdjTable} (s : Same G H) : P G ↔ P H := by
  obtain ⟨σ, rfl⟩ := same_rel.mp s
  exact ⟨fun p => by have := h σ.symm _ p; rwa [rel_symm] at this, h σ H⟩

section
variable (σ : Equiv.Perm Vertex) (G : AdjTable)
theorem mem_hood_rel (i j : Vertex) : j ∈ hood (rel σ G) i ↔ σ j ∈ hood G (σ i) := by simp [rel]
theorem hood_rel (i : Vertex) : hood (rel σ G) i = (hood G (σ i)).map σ.symm.toEmbedding := by
  ext j; rw [mem_hood_rel, mem_map]
  exact ⟨fun h => ⟨σ j, h, by simp⟩, by rintro ⟨x, h, rfl⟩; simpa using h⟩
theorem dgr_rel (i : Vertex) : dgr (rel σ G) i = dgr G (σ i) := by unfold dgr; rw [hood_rel, card_map]
theorem sum_hood_rel {f g : Vertex → ℕ} (h : ∀ i, f i = g (σ i)) (i : Vertex) : ∑ u ∈ hood (rel σ G) i, f u = ∑ u ∈ hood G (σ i), g u := by
  rw [hood_rel, sum_map]; exact sum_congr rfl fun u _ => by rw [h]; simp
theorem tt_rel (i : Vertex) : tt (rel σ G) i = tt G (σ i) := by
  have e (r : ℕ) : ((hood (rel σ G) i).filter fun j => (dgr (rel σ G) j).testBit r = true).card = ((hood G (σ i)).filter fun j => (dgr G j).testBit r = true).card := by
    rw [card_filter, card_filter]
    exact sum_hood_rel σ G (fun j => by rw [dgr_rel]) i
  unfold tt; rw [dgr_rel, e, e]
theorem r1_rel (i : Vertex) : r1 (rel σ G) i = r1 G (σ i) := sum_hood_rel σ G (dgr_rel σ G) i
theorem r2_rel (i : Vertex) : r2 (rel σ G) i = r2 G (σ i) := sum_hood_rel σ G (fun j => by rw [tt_rel]) i
theorem r3_rel (i : Vertex) : r3 (rel σ G) i = r3 G (σ i) := sum_hood_rel σ G (fun j => by rw [r2_rel]) i
theorem com_rel (i j : Vertex) : hood (rel σ G) i ∩ hood (rel σ G) j = (hood G (σ i) ∩ hood G (σ j)).map σ.symm.toEmbedding := by
  rw [hood_rel, hood_rel, map_inter]
theorem dset_rel (k : ℕ) : dset (rel σ G) k = (dset G k).map σ.symm.toEmbedding := by
  ext i; rw [mem_dset, dgr_rel, mem_map]
  exact ⟨fun h => ⟨σ i, mem_dset.mpr h, by simp⟩, by rintro ⟨x, h, rfl⟩; simpa using h⟩
theorem support_rel : support (rel σ G) = (support G).map σ.symm.toEmbedding := by
  ext i; rw [mem_support, mem_map]
  constructor
  · rintro ⟨j, h⟩; exact ⟨σ i, mem_support.mpr ⟨σ j, h⟩, by simp⟩
  · rintro ⟨x, h, rfl⟩
    obtain ⟨j, h⟩ := mem_support.mp h
    exact ⟨σ.symm j, by simpa [rel] using h⟩
theorem num_rel (d : ℕ) : num (rel σ G) d = num G d := by
  change (dset (rel σ G) d).card = (dset G d).card
  rw [dset_rel, card_map]
end

/-- ordered pairs of adjacent vertices of degree 7 -/
def p77 (G : AdjTable) : Finset VV := univ.filter fun p => G p.1 p.2 = true ∧ dgr G p.1 = 7 ∧ dgr G p.2 = 7
theorem e77_two {G : AdjTable} (sym : ∀ i j, G i j = G j i) (loop : ∀ i, G i i = false) : (p77 G).card = 2 * e77 G := by
  let A : Finset VV := univ.filter fun p => p.1 < p.2 ∧ G p.1 p.2 = true ∧ dgr G p.1 = 7 ∧ dgr G p.2 = 7
  let B : Finset VV := univ.filter fun p => p.2 < p.1 ∧ G p.1 p.2 = true ∧ dgr G p.1 = 7 ∧ dgr G p.2 = 7
  have e : p77 G = A ∪ B := by
    ext p; simp only [p77, A, B, mem_filter, mem_univ, true_and, mem_union]
    rcases lt_trichotomy p.1 p.2 with h|h|h
    · simp [h, h.not_gt]
    · rw [h]; simp [loop]
    · simp [h, h.not_gt]
  have d : Disjoint A B := by
    rw [disjoint_left]; intro p h k
    exact lt_asymm (mem_filter.mp h).2.1 (mem_filter.mp k).2.1
  have ab : B.card = A.card := by
    refine card_bij (fun p _ => (p.2, p.1)) (fun p h => ?_) (fun p _ q _ h => ?_) (fun p h => ⟨(p.2, p.1), ?_, rfl⟩)
    · obtain ⟨_, h1, h2, h3, h4⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _, h1, (sym _ _).trans h2, h4, h3⟩
    · exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · obtain ⟨_, h1, h2, h3, h4⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_univ _, h1, (sym _ _).trans h2, h4, h3⟩
  rw [e, card_union_of_disjoint d, ab, two_mul]; rfl
theorem p77_rel (σ : Equiv.Perm Vertex) (G : AdjTable) : (p77 (rel σ G)).card = (p77 G).card := by
  refine card_bij (fun p _ => (σ p.1, σ p.2)) (fun p h => ?_) (fun p _ q _ h => ?_) (fun p h => ⟨(σ.symm p.1, σ.symm p.2), ?_, by simp⟩)
  · simp only [p77, mem_filter, mem_univ, true_and, dgr_rel] at h ⊢; exact h
  · exact Prod.ext (σ.injective (congrArg Prod.fst h)) (σ.injective (congrArg Prod.snd h))
  · simp only [p77, mem_filter, mem_univ, true_and, dgr_rel, rel] at h ⊢; simpa using h
theorem e77_rel (σ : Equiv.Perm Vertex) {G : AdjTable} (sym : ∀ i j, G i j = G j i) (loop : ∀ i, G i i = false) : e77 (rel σ G) = e77 G := by
  have a := e77_two sym loop
  have b := e77_two (G := rel σ G) (fun i j => sym _ _) (fun i => loop _)
  rw [p77_rel, a] at b; omega
theorem pats_rel (σ : Equiv.Perm Vertex) {G : AdjTable} (sym : ∀ i j, G i j = G j i) (loop : ∀ i, G i i = false) : pats (rel σ G) = pats G := by
  unfold pats; rw [num_rel, num_rel, e77_rel σ sym loop]

/-! ### Triangulations -/
section
variable (σ : Equiv.Perm Vertex) {G : AdjTable}
theorem linked_rel {S : Finset Vertex} (h : Linked G S) : Linked (rel σ G) (S.map σ.symm.toEmbedding) := by
  have := h.map (H := rel σ G) (f := σ.symm) fun i j _ _ e => .inr (by simpa [rel] using e)
  rwa [map_eq_image]
theorem ring_rel {S : Finset Vertex} (h : RingSet (rel σ G) S) : RingSet G (S.map σ.toEmbedding) := by
  refine ⟨h.1.map, fun i hi => ?_, fun i hi j hj k hk => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
    symm
    rw [← h.2.1 x hx, hood_rel, ← card_map σ.toEmbedding, map_inter, map_map,
      show σ.symm.toEmbedding.trans σ.toEmbedding = Function.Embedding.refl _ from by ext; simp, map_refl]
    rfl
  · obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hj
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hk
    exact h.2.2 x hx y hy z hz
theorem mesh_rel (m : Mesh G) : Mesh (rel σ G) := by
  refine ⟨fun i j => m.sym _ _, fun i => m.loop _, fun i hi => ?_, fun i j e => ?_, fun i => ?_⟩
  · rw [show (hood (rel σ G) i).card = (hood G (σ i)).card from dgr_rel σ G i]
    obtain ⟨j, h⟩ := mem_support.mp hi
    exact m.min _ (mem_support.mpr ⟨_, h⟩)
  · rw [com_rel, card_map]; exact m.adj _ _ e
  · rw [hood_rel]; exact linked_rel σ (m.link _)
theorem sep_rel (h : Separates G) : Separates (rel σ G) := by
  intro S hS hl
  apply h _ (ring_rel σ hS)
  have := linked_rel σ.symm hl
  rw [show rel σ.symm (rel σ G) = G from rel_symm σ G] at this
  convert this using 1
  ext x; simp only [mem_sdiff, mem_map, support_rel, Equiv.symm_symm]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨σ.symm x, ⟨⟨x, h1, rfl⟩, fun h3 => h2 ⟨σ.symm x, h3, by simp⟩⟩, by simp⟩
  · rintro ⟨y, ⟨⟨z, h1, h2⟩, h3⟩, rfl⟩
    have : z = σ y := by rw [← h2]; simp
    subst this
    refine ⟨h1, ?_⟩
    rintro ⟨w, h4, h5⟩
    exact h3 (by rwa [σ.injective h5] at h4)
theorem adm_rel (h : Adm G) : Adm (rel σ G) := by
  refine ⟨mesh_rel σ h.mesh, ?_, sep_rel σ h.sep, fun i => ?_, fun i => ?_, ?_, fun i j e hi => ?_, fun i p j q ij pq a b c d e f => ?_⟩
  · have := linked_rel σ h.linked; rwa [map_univ_equiv] at this
  · exact (h.low (σ i)).trans_eq (dgr_rel σ G i).symm
  · exact (dgr_rel σ G i).trans_le (h.high (σ i))
  · rw [← h.sum]; exact (sum_congr rfl fun i _ => dgr_rel σ G i).trans (Equiv.sum_comp σ _)
  · rw [show deg (rel σ G) j = deg G (σ j) from dgr_rel σ G j]
    exact h.four _ _ e ((dgr_rel σ G i).symm.trans hi)
  · obtain ⟨v, hv⟩ := h.square (σ i) (σ p) (σ j) (σ q) (fun k => ij (σ.injective k)) (fun k => pq (σ.injective k)) a b c d e f
    refine ⟨σ.symm v, ?_⟩
    rw [hood_rel, σ.apply_symm_apply, hv]; simp
theorem val_rel (S : Score) (a : Label → ℕ) : S.val (rel σ G) (a ∘ σ) = S.val G a := by
  symm
  unfold Score.val
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ]
  refine sum_congr rfl fun j _ => ?_
  simp only [σ.injective.eq_iff, Function.comp]
  have e : com (rel σ G) i j = (com G (σ i) (σ j)).map σ.symm.toEmbedding := com_rel σ G i j
  rw [e, card_map, sum_map]; simp [rel]
theorem fits_rel (S : Score) {a : Label → ℕ} (h : S.Fits (rel σ G) a) : S.Fits G (a ∘ σ.symm) := fun i => by
  have := h (σ.symm i)
  rw [show deg (rel σ G) (σ.symm i) = deg G (σ (σ.symm i)) from dgr_rel σ G _, σ.apply_symm_apply] at this
  exact this
theorem below_rel (h : BelowABC G) : BelowABC (rel σ G) := by
  intro S hS a ha
  have := h S hS _ (fits_rel σ S ha)
  rw [← val_rel σ S (a ∘ σ.symm)] at this
  convert this using 2; ext i; simp
end
end P24.Walk
