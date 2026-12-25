import P24.TermMain
import P24.AreaAll
import P24.AreaPairs
import P24.PlanAdm
import P24.TermArea

/-! # The area and angle inequalities `Extra` for the spherical area `Om` -/
noncomputable section
namespace P24.Term
open Finset P24.Plan P24.Good P24.Area
open scoped RealInnerProductSpace

/-- all coefficients twice -/
def dbl (l : List (ℤ × ℕ × ℕ × ℕ)) := l.map fun q => (2 * q.1, q.2)
theorem polR_area (l : List (ℤ × ℕ × ℕ × ℕ)) (u v w : ℝ) : Ex.polR l u v w = P24.Area.polR l u v w := rfl
theorem polR_dbl (u v w : ℝ) : ∀ l : List (ℤ × ℕ × ℕ × ℕ), Ex.polR (dbl l) u v w = 2 * Ex.polR l u v w
  | [] => by simp [dbl, Ex.polR]
  | q :: l => by
    have ih := polR_dbl u v w l
    unfold dbl Ex.polR at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast; ring

/-- symmetry of the area -/
theorem om_sw1 (u v w : ℝ) : P24.Area.Om v u w = P24.Area.Om u v w := by
  unfold P24.Area.Om
  rw [show 1 + 2 * v * u * w - v ^ 2 - u ^ 2 - w ^ 2 = 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2 by ring, show 1 + v + u + w = 1 + u + v + w by ring]
theorem om_sw2 (u v w : ℝ) : P24.Area.Om u w v = P24.Area.Om u v w := by
  unfold P24.Area.Om
  rw [show 1 + 2 * u * w * v - u ^ 2 - w ^ 2 - v ^ 2 = 1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2 by ring, show 1 + u + w + v = 1 + u + v + w by ring]

section
variable {Y : Config} {A : P24.CaseGeometry.Faceted Y} {σ : Equiv.Perm Label}
/-- both diagonals of a quadrilateral give the same area -/
theorem quad_eq (K : Known A) (L : Labelled A σ) (G : Good fun i => Y (σ i)) (g : Label) :
    P24.Area.tr Y σ 4 5 g + P24.Area.tr Y σ 4 5 (mu g 1) = P24.Area.tr Y σ 4 5 (mu g 4) + P24.Area.tr Y σ 4 5 (mu g 5) := by
  by_cases o : P24.Good.on A σ g = true
  · obtain ⟨-, h2, h3⟩ := P24.Area.quad_on K L G g o; linarith
  · have o4 : P24.Good.on A σ (mu g 4) = true := by rw [P24.Good.on_four L.assigned, Bool.eq_false_iff.mpr o]; rfl
    obtain ⟨-, h2, h3⟩ := P24.Area.quad_on K L G _ o4
    rw [four_one, m44, m45] at h2 h3; linarith
end

/-- `Extra` for the area `Om`, from the three polynomial bounds -/
theorem extra_of (C : Cert) (a0 : C.D.aL 0 = []) (a1 : C.D.aL 1 = P24.Area.triL) (a2 : C.D.aL 2 = dbl P24.Area.rowB) (a3 : C.D.aL 3 = dbl P24.Area.rowC) (au : C.ua = 2 ^ 40)
    (tri_le : ∀ u v w : ℝ, 0.57 ≤ u → u ≤ 0.811 → 0.57 ≤ v → v ≤ 0.811 → 0.57 ≤ w → w ≤ 0.811 → P24.Area.polR P24.Area.triL u v w ≤ 2 ^ 40 * P24.Area.Om u v w)
    (rowB_le : ∀ u v d : ℝ, 0.6 ≤ u → u ≤ 0.811 → 0.6 ≤ v → v ≤ 0.811 → 0.54 ≤ d → d ≤ 0.811 → P24.Area.polR P24.Area.rowB u v d ≤ 2 ^ 40 * (P24.Area.Om u v d / 2))
    (rowC_le : ∀ u v d : ℝ, 0.6 ≤ u → u ≤ 0.811 → 0.6 ≤ v → v ≤ 0.811 → 0.4112 ≤ d → d ≤ 0.542 → P24.Area.polR P24.Area.rowC u v d ≤ 2 ^ 40 * (P24.Area.Om u v d / 2))
    (h09 : S09) (h10 : S10) (h11 : S11) (h12 : S12) (h15 : S15) (h16 : S16) (h17 : S17) (h21 : S21)
    {Y : Config} (low : Low Y) {A : P24.CaseGeometry.Faceted Y} {σ : Equiv.Perm Label} (L : Labelled A σ) (hZ : Good fun i => Y (σ i)) :
    Extra P24.Area.Om C (fun i => Y (σ i)) := by
  have K := known h09 h10 h11 h12 h15 h16 h17 h21 low A
  have c := P24.Area.claim_b h09 h10 h11 h12 h15 h16 h17 h21 low L
  have ua : (C.ua : ℝ) = 2 ^ 40 := by rw [au]; norm_num
  exact {
    spoke := c.1
    ray := c.2
    sw1 := om_sw1
    sw2 := om_sw2
    area := P24.Area.area_sum K L hZ
    quad := quad_eq K L hZ
    low0 := a0
    low1 := fun u v w u1 u2 v1 v2 w1 w2 => by
      rw [a1, ua]; exact tri_le u v w u1 u2 v1 v2 w1 w2
    low2 := fun ar h u v d u1 u2 v1 v2 d1 d2 => by
      rcases h with rfl | rfl
      · have d1 : 0.54 ≤ d := le_trans (by norm_num [dlo]) d1
        have d2 : d ≤ 0.811 := d2.trans (by norm_num [dhi])
        have h := rowB_le u v d u1 u2 v1 v2 d1 d2
        rw [a2, ua, polR_dbl, polR_area]; linarith
      · have d1 : 0.4112 ≤ d := le_trans (by norm_num [dlo]) d1
        have d2 : d ≤ 0.542 := d2.trans (by norm_num [dhi])
        have h := rowC_le u v d u1 u2 v1 v2 d1 d2
        rw [a3, ua, polR_dbl, polR_area]; linarith }
/-- **`Extra` for the area `Om`** -/
theorem extra_ok (C : Cert) (a0 : C.D.aL 0 = []) (a1 : C.D.aL 1 = P24.Area.triL) (a2 : C.D.aL 2 = dbl P24.Area.rowB) (a3 : C.D.aL 3 = dbl P24.Area.rowC) (au : C.ua = 2 ^ 40)
    (h09 : S09) (h10 : S10) (h11 : S11) (h12 : S12) (h15 : S15) (h16 : S16) (h17 : S17) (h21 : S21)
    {Y : Config} (low : Low Y) {A : P24.CaseGeometry.Faceted Y} {σ : Equiv.Perm Label} (L : Labelled A σ) (hZ : Good fun i => Y (σ i)) :
    Extra P24.Area.Om C (fun i => Y (σ i)) :=
  extra_of C a0 a1 a2 a3 au (fun _ _ _ => P24.Area.tri_le) (fun _ _ _ => P24.Area.rowB_le) (fun _ _ _ => P24.Area.rowC_le) h09 h10 h11 h12 h15 h16 h17 h21 low L hZ
end P24.Term
