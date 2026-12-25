import P24.PlanSquare2

/-! A22: hull triangulations are admissible. -/

namespace P24.Plan
open Finset CaseGeometry

theorem known (h09 : S09) (h10 : S10) (h11 : S11) (h12 : S12) (h15 : S15) (h16 : S16) (h17 : S17) (h21 : S21) {Y : Config}
    (low : Low Y) (A : Faceted Y) : Known A where
  hy := low.1
  cap := h10 Y low
  sep := h09 Y low
  fac := h16 Y low A
  low := (h11 Y low A).1
  strong := h15 Y low A
  weak := h17 Y low A
  sup := (h12 Y low A).1
  four := (h11 Y low A).2
  twin := h21 Y low A

theorem s22 (h09 : S09) (h10 : S10) (h11 : S11) (h12 : S12) (h15 : S15) (h16 : S16) (h17 : S17) (h20 : S20) (h21 : S21) :
    S22 := fun Y low A => by
  have K := known h09 h10 h11 h12 h15 h16 h17 h21 low A
  obtain ⟨m, l, s, d⟩ := mesh_part A K.hy K.cap K.fac K.four
  exact { mesh := m, linked := l, sep := s, low := K.four, high := h20 Y low A, sum := d, four := K.twin,
          square := fun i p j q ij pq ip pj jq qi nij npq => Sq.centre K m ⟨ip, pj, jq, qi, ij, pq, nij, npq⟩ }

end P24.Plan
