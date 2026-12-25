import P24.PlanFaces
import P24.Interface

/-! The simple properties of an admissible triangulation (S22). -/

namespace P24.Plan
open Finset CaseGeometry Hull24
noncomputable section

theorem tab_rel {Y : Config} (A : Faceted Y) : relation A.atlas = A.tab := funext fun i => funext (A.atlas_edges i)

theorem mesh_part {Y : Config} (A : Faceted Y) (hy : admissible Y) (cap : Cap Y 0.84) (f : faces A.mask ⊆ A.tiles)
    (four : ∀ i, 4 ≤ deg A.tab i) :
    Mesh A.tab ∧ Linked A.tab univ ∧ Separates A.tab ∧ ∑ i, deg A.tab i = 132 := by
  have hh : (0:ℝ) ≤ 0.84 := by norm_num
  have deg4 (i : Label) : 4 ≤ (A.atlas.nbr i).card := by rw [A.nbr_eq, ← hood_card]; exact four i
  have pure := A.pure_atlas hy hh cap f
  have reg := A.regular hy hh cap f deg4
  obtain ⟨sph, sum⟩ := A.sphere_counts hy hh cap f deg4
  have conn := A.connected_graph hy hh cap
  have supp := relation_support reg
  rw [tab_rel] at supp
  refine ⟨tab_rel A ▸ relation_mesh reg pure, ?_, tab_rel A ▸ sphere_separation sph pure, ?_⟩
  · rw [← supp]; exact conn
  · rw [← sum]; exact sum_congr rfl fun i _ => by rw [A.nbr_eq, hood_card]
end
end P24.Plan
