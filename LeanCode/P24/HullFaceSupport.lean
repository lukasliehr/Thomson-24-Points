import P24.PhysicalFace
namespace P24.CaseGeometry
open Finset
open scoped RealInnerProductSpace
noncomputable section

theorem triangle_in_faces {m : ℕ} (symm : ∀ i j, adjacent m i j = adjacent m j i)
    {i j k : Label} (h : triangle m i j k) : {i,j,k} ∈ faces m := by
  classical
  obtain ⟨ij,jk,ki,eij,ejk,eki⟩ := h
  apply mem_filter.mpr
  constructor
  · apply mem_powersetCard.mpr
    refine ⟨subset_univ _,?_⟩
    simp [card_insert_of_notMem,ij,jk,ki.symm]
  · intro a ha b hb ab
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl|rfl <;> rcases hb with rfl|rfl|rfl <;>
      first | contradiction | exact eij | exact ejk | exact eki |
        exact (symm _ _).trans eij | exact (symm _ _).trans ejk | exact (symm _ _).trans eki

theorem support_from_facets {m : ℕ} {Y : Config} (hy : admissible Y)
    (symm : ∀ i j, adjacent m i j = adjacent m j i)
    (planes : ∀ f ∈ faces m, ∃ (n : V) (s : ℝ), ‖n‖=1 ∧ 0.805<s ∧ ∀ l ∈ f, ⟪n,Y l⟫=s)
    {i j k : Label} (h : triangle m i j k) :
    0 ≤ supportPoly (product Y j k) (product Y i k) (product Y i j) 0.805 := by
  obtain ⟨n,s,hn,hs,plane⟩ := planes _ (triangle_in_faces symm h)
  exact PhysicalFace.support_from_plane n (Y i) (Y j) (Y k) hn (hy.2 _) (hy.2 _) (hy.2 _)
    (hy.1.ne h.1) (plane i (by simp)) (plane j (by simp)) (plane k (by simp)) (by norm_num) hs.le (by norm_num)

end
end P24.CaseGeometry
