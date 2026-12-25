import P24.PlanCycle
import P24.Interface

/-! S11, S16 and S12 (A11, A16, A12). -/

namespace P24.Plan
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

theorem hood_card {Y : Config} (A : Faceted Y) (i : Label) : deg A.tab i = (A.neighbors i).card :=
  congrArg card (by ext j; rw [A.neighbor_iff]; exact ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _, h⟩⟩)

theorem s11 (h09 : S09) (h10 : S10) : S11 := fun Y low A =>
  ⟨fun _ _ e => edge_low A low.1 (h10 Y low) e,
   fun i => (hood_card A i).symm ▸ four_neighbors A low.1 (h10 Y low) (h09 Y low) i⟩

theorem s16 (h09 : S09) (h10 : S10) : S16 := fun Y low A => facial A low.1 (h10 Y low) (h09 Y low)

theorem tri_iff {Y : Config} (A : Faceted Y) (f : faces A.mask ⊆ A.tiles) (i j k : Label) :
    Tri A i j k ↔ triangle A.mask i j k :=
  ⟨fun t => A.tile_triangle t.1 t.2.2.1.symm t.2.1 t.2.2.2,
   fun t => ⟨t.1, t.2.1, t.2.2.1, f (triangle_in_faces A.mask_sym t)⟩⟩

section
variable {Y : Config} (A : Faceted Y) (hy : admissible Y) (cap : Cap Y 0.84)
include hy cap

theorem gram_pos {i j k : Label} (t : Tri A i j k) : 0 < gram3 (prod Y j k) (prod Y i k) (prod Y i j) := by
  have nz : PhysicalFace.oriented (Y i) (Y j) (Y k) ≠ 0 :=
    A.side_nonzero hy (by norm_num : (0:ℝ) ≤ 0.84) cap t.2.2.2 t.1 t.2.2.1.symm t.2.1
  have e := PhysicalFace.oriented_sq (Y i) (Y j) (Y k) (hy.2 i) (hy.2 j) (hy.2 k)
  have : 0 < PhysicalFace.oriented (Y i) (Y j) (Y k) ^ 2 := by positivity
  rw [e] at this
  unfold gram3 prod
  linarith

theorem supported {i j k : Label} (t : Tri A i j k) : Supported (prod Y j k) (prod Y i k) (prod Y i j) := by
  have g := gram_pos A hy cap t
  refine ⟨g, ?_⟩
  obtain ⟨n, s, hn, hs, on, -⟩ := A.tile_plane cap t.2.2.2
  have e := PhysicalFace.plane_identity n (Y i) (Y j) (Y k) hn (hy.2 i) (hy.2 j) (hy.2 k) (on i (by simp)) (on j (by simp))
    (on k (by simp))
  have e' : (1 - s ^ 2) * gram3 (prod Y j k) (prod Y i k) (prod Y i j) =
      2 * s ^ 2 * ((1 - prod Y j k) * (1 - prod Y i k) * (1 - prod Y i j)) := by
    unfold gram3 prod; dsimp only at e; linear_combination e
  set G := gram3 (prod Y j k) (prod Y i k) (prod Y i j)
  set Q := (1 - prod Y j k) * (1 - prod Y i k) * (1 - prod Y i j)
  have h : (0.84:ℝ) ^ 2 < s ^ 2 := by nlinarith
  have k1 : s ^ 2 * (2 * 0.84 ^ 2 * Q) ≤ s ^ 2 * ((1 - 0.84 ^ 2) * G) := by nlinarith
  exact le_of_mul_le_mul_left k1 (by nlinarith)

theorem hinges {i j k l : Label} (kl : k ≠ l) (t : Tri A i j k) (t' : Tri A i j l) :
    0 ≤ hinge (prod Y i j) (prod Y i k) (prod Y j k) + hinge (prod Y i j) (prod Y i l) (prod Y j l) := by
  have hh : (0:ℝ) ≤ 0.84 := by norm_num
  obtain ⟨n, s, hn, hs, on, up⟩ := A.tile_plane cap t.2.2.2
  have opp := A.opposite_sides hy hh cap t.2.2.2 t'.2.2.2 t.1 t.2.2.1.symm t.2.1 t'.2.2.1.symm t'.2.1 kl
  have low := edge_low A hy cap (A.tile_triangle t.1 t.2.2.1.symm t.2.1 t.2.2.2).2.2.2.1
  have h := PhysicalFace.normal_comparison (Y i) (Y j) (Y k) (Y l) n (hy.2 i) (hy.2 j) (by linarith) (on i (by simp))
    (on j (by simp)) (on k (by simp)) (up l) (by linarith) opp
  have r (c : Label) : PhysicalFace.chordNumerator (Y i) (Y j) (Y c) / |PhysicalFace.oriented (Y i) (Y j) (Y c)| =
      hinge (prod Y i j) (prod Y i c) (prod Y j c) := by
    unfold hinge
    rw [← Real.sqrt_sq_eq_abs, PhysicalFace.oriented_sq _ _ _ (hy.2 i) (hy.2 j) (hy.2 c)]
    congr 2
    unfold gram3 prod; ring
  rwa [r, r] at h

end

theorem s12 (h10 : S10) (h16 : S16) : S12 := fun Y low A => by
  have f := h16 Y low A
  refine ⟨fun i j k t => supported A low.1 (h10 Y low) t, fun i => ?_,
    fun i j k l kl t t' => hinges A low.1 (h10 Y low) kl t t'⟩
  rw [← A.angle_sum low.1 (by norm_num : (0:ℝ) ≤ 0.84) (h10 Y low) f i]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  have : (j < k ∧ {i, j, k} ∈ A.tiles ∧ i ≠ j ∧ i ≠ k) ↔ (j < k ∧ triangle A.mask i j k) := by
    rw [← tri_iff A f]
    exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, c, a.ne, d.symm, b⟩, fun ⟨a, b, _, d, e⟩ => ⟨a, e, b, d.symm⟩⟩
  exact if_congr this rfl rfl

/-! ## A17: counting -/

def T3 {Y : Config} (A : Faceted Y) (i j k : Label) : ℕ := if triangle A.mask i j k then 1 else 0
def st (Y : Config) (i j : Label) : ℕ := if 0.54 ≤ prod Y i j then 1 else 0

theorem st_comm (Y : Config) (i j : Label) : st Y i j = st Y j i := by
  unfold st prod; rw [real_inner_comm]

theorem T3_rot {Y : Config} (A : Faceted Y) (i j k : Label) : T3 A i j k = T3 A j k i := by
  unfold T3 triangle; congr 1; apply propext; tauto

theorem sum_rot (f : Label → Label → Label → ℕ) : (∑ i, ∑ j, ∑ k, f j k i) = ∑ i, ∑ j, ∑ k, f i j k := by
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]

theorem strong_pairs_le (Y : Config) : 2 * (strongPairs Y).card ≤ ∑ i, ∑ j, if i = j then 0 else st Y i j := by
  have h1 : (strongPairs Y).card = ∑ i, ∑ j, if i < j then st Y i j else 0 := by
    rw [strongPairs, card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold st; split_ifs <;> simp_all
  have h2 : (∑ i, ∑ j, if i < j then st Y i j else 0) = ∑ i, ∑ j, if j < i then st Y i j else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [st_comm]
  rw [two_mul]; nth_rw 2 [h1]; rw [h2, h1, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rcases lt_trichotomy i j with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]

end
end P24.Plan

