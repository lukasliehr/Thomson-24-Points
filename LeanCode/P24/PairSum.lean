import P24.PairThree
import P24.PairZero

/-! A24 (b), (c) from the bounds for the four numbers of common neighbours. -/

namespace P24.Pair
open Finset CaseGeometry Hull24 Plan
noncomputable section

/-- The case of exactly one common neighbour. -/
def One : Prop := ∀ Y, Low Y → ∀ A : Faceted Y, ∀ i j, i ≠ j → A.tab i j = false → (com A.tab i j).card = 1 →
  -0.662 ≤ prod Y i j ∧ prod Y i j < 0.486

theorem s24_of (h09 : S09) (h10 : S10) (h11 : S11) (h12 : S12) (h15 : S15) (h16 : S16) (h17 : S17) (h21 : S21) (h22 : S22)
    (one : One) : S24 := fun Y low A => by
  have K := known h09 h10 h11 h12 h15 h16 h17 h21 low A
  have m := h22 Y low A
  refine ⟨fun i j ij no => ⟨zero_high K ij no, one Y low A i j ij no, fun h => ⟨two_low K m ij no h.ge, ?_⟩,
    fun h => ⟨two_low K m ij no (by omega), three_high K m ij no h⟩⟩, fun i j k l _ _ _ e ik jk il jl => outer_low low.1 e ik jk il jl⟩
  by_contra! x
  rw [K.strong i j ij x] at no; cases no

end
end P24.Pair
