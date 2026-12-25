import P24.HullTileCones
import P24.HullRadialProjection

/-! Every vector lies in the cone of a face of the hull triangulation. -/

namespace P24.Pair
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

theorem cell_comb (Y : Config) (i j k : Label) :
    geomCell Y {i, j, k} ⊆ {x | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ x = a • Y i + b • Y j + c • Y k} := by
  apply convexHull_min
  · rintro _ ⟨l, hl, rfl⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hl
    rcases hl with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by simp⟩
    · exact ⟨0, 1, 0, le_rfl, by norm_num, le_rfl, by simp⟩
    · exact ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by simp⟩
  · rintro _ ⟨a, b, c, ha, hb, hc, rfl⟩ _ ⟨a', b', c', ha', hb', hc', rfl⟩ s t hs ht -
    refine ⟨s * a + t * a', s * b + t * b', s * c + t * c', by positivity, by positivity, by positivity, ?_⟩
    module

theorem cone_tile {Y : Config} (A : Faceted Y) (hy : admissible Y) {h : ℝ} (hh : 0 ≤ h)
    (cap : ∀ n : V, ‖n‖ = 1 → ∃ i, h < ⟪n, Y i⟫) {W : V} (hW : W ≠ 0) :
    ∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ {i, j, k} ∈ A.tiles ∧
      ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ W = a • Y i + b • Y j + c • Y k := by
  obtain ⟨x, ⟨hx, e⟩, -⟩ := radial_unique hy hh cap (norm_smul_inv_norm (𝕜 := ℝ) hW)
  rw [A.boundary_tiles hy hh cap] at hx
  simp only [Set.mem_iUnion, exists_prop] at hx
  obtain ⟨t, ht, hx⟩ := hx
  obtain ⟨i, j, k, ij, ik, jk, rfl⟩ := card_eq_three.mp (A.tile_card ht)
  obtain ⟨a, b, c, ha, hb, hc, q⟩ := cell_comb Y i j k hx
  have e' : ‖x‖⁻¹ • x = ‖W‖⁻¹ • W := e
  have w : W = (‖W‖ * ‖x‖⁻¹) • x := by
    rw [mul_smul, e', smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hW), one_smul]
  have p : 0 ≤ ‖W‖ * ‖x‖⁻¹ := by positivity
  generalize ‖W‖ * ‖x‖⁻¹ = t at w p
  refine ⟨i, j, k, ij, ik, jk, ht, t * a, t * b, t * c, mul_nonneg p ha, mul_nonneg p hb, mul_nonneg p hc, ?_⟩
  rw [w, q]; module

end
end P24.Pair
