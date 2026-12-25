import P24.PairSum
import P24.PlanOne

/-! A24 (b), (c). -/

namespace P24.Pair

theorem s24 (h09 : S09) (h10 : S10) (h11 : S11) (h12 : S12) (h15 : S15) (h16 : S16) (h17 : S17) (h21 : S21) (h22 : S22) : S24 :=
  s24_of h09 h10 h11 h12 h15 h16 h17 h21 h22 (Plan.s24_one h09 h10 h11 h12 h15 h16 h17 h21)

end P24.Pair
