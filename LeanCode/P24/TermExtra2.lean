import P24.TermExtra
import P24.TermTab
import P24.PlanRowA

/-! # The area inequalities with both diagonals of the quadrilaterals

The certificate uses the area of a quadrilateral with the weight `mL / (mL + mS)` cut along the diagonal with the larger product and
with the weight `mS / (mL + mS)` cut along the other one.  The unit of the areas is `(mL + mS) * 2 ^ 40`. -/
noncomputable section
namespace P24.Term
open Finset P24.Plan P24.Area
open scoped RealInnerProductSpace

theorem polR_scl (m : ℕ) (u v w : ℝ) : ∀ l : List (ℤ × ℕ × ℕ × ℕ), Ex.polR (scl m l) u v w = m * P24.Area.polR l u v w
  | [] => by simp [scl, Ex.polR, P24.Area.polR]
  | q :: l => by
    have ih := polR_scl m u v w l
    unfold scl Ex.polR P24.Area.polR at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih]
    push_cast; ring

/-- a triangle of three sides -/
theorem low_tri (m : ℕ) {u v w : ℝ} (u1 : 0.57 ≤ u) (u2 : u ≤ 0.811) (v1 : 0.57 ≤ v) (v2 : v ≤ 0.811) (w1 : 0.57 ≤ w) (w2 : w ≤ 0.811) :
    Ex.polR (scl m triL) u v w ≤ (m * 2 ^ 40 : ℕ) * Om u v w := by
  have h := mul_le_mul_of_nonneg_left (tri_le u1 u2 v1 v2 w1 w2) (Nat.cast_nonneg (α := ℝ) m)
  rw [polR_scl]; push_cast; linarith
/-- twice a bound for half of the area -/
theorem low_half (m : ℕ) {l : List (ℤ × ℕ × ℕ × ℕ)} {u v d : ℝ} (h : P24.Area.polR l u v d ≤ 2 ^ 40 * (Om u v d / 2)) :
    Ex.polR (scl (2 * m) l) u v d ≤ (m * 2 ^ 40 : ℕ) * Om u v d := by
  have h := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) m)
  rw [polR_scl]; push_cast; linarith

/-- the bound for the diagonal with the smaller product -/
def RowA (rowA : List (ℤ × ℕ × ℕ × ℕ)) : Prop := ∀ u v d : ℝ, 0.6 ≤ u → u ≤ 0.811 → 0.6 ≤ v → v ≤ 0.811 → -0.2049 ≤ d → d ≤ 0.521 →
  u * v - d ≤ 0.905 / 2 * (2 - u ^ 2 - v ^ 2) → P24.Area.polR rowA u v d ≤ 2 ^ 40 * (Om u v d / 2)

/-- `Extra2` for the area `Om`, from the bound for the diagonal with the smaller product -/
theorem extra_of2 {rowA : List (ℤ × ℕ × ℕ × ℕ)} (hA : RowA rowA) (C : Cert) (mL mS : ℕ) (a0 : C.D.aL 0 = []) (a1 : C.D.aL 1 = scl (mL + mS) triL)
    (a2 : C.D.aL 2 = scl (2 * mL) rowB) (a3 : C.D.aL 3 = scl (2 * mL) rowC) (a4 : C.D.aL 4 = scl (2 * mS) rowA)
    (au : C.ua = (mL + mS) * 2 ^ 40) (aL : C.uL = mL * 2 ^ 40) (aS : C.uS = mS * 2 ^ 40)
    (h09 : S09) (h10 : S10) (h11 : S11) (h12 : S12) (h15 : S15) (h16 : S16) (h17 : S17) (h21 : S21)
    {Y : Config} (low : Low Y) {A : P24.CaseGeometry.Faceted Y} {σ : Equiv.Perm Label} (L : Labelled A σ) (hZ : Good fun i => Y (σ i)) :
    Extra2 Om C (fun i => Y (σ i)) := by
  have K := known h09 h10 h11 h12 h15 h16 h17 h21 low A
  have c := claim_b h09 h10 h11 h12 h15 h16 h17 h21 low L
  exact {
    spoke := c.1
    ray := c.2
    sw1 := om_sw1
    sw2 := om_sw2
    area := area_sum K L hZ
    quad := quad_eq K L hZ
    split := by rw [au, aL, aS, add_mul]
    low0 := a0
    low1 := fun u v w u1 u2 v1 v2 w1 w2 => by rw [a1, au]; exact low_tri _ u1 u2 v1 v2 w1 w2
    low2 := fun ar h u v d u1 u2 v1 v2 d1 d2 => by
      rcases h with rfl | rfl
      · rw [a2, aL]
        exact low_half _ (rowB_le u1 u2 v1 v2 (le_trans (by norm_num [dlo]) d1) (d2.trans (by norm_num [dhi])))
      · rw [a3, aL]
        exact low_half _ (rowC_le u1 u2 v1 v2 (le_trans (by norm_num [dlo]) d1) (d2.trans (by norm_num [dhi])))
    lowS := fun u v d u1 u2 v1 v2 d1 d2 r => by rw [a4, aS]; exact low_half _ (hA u v d u1 u2 v1 v2 d1 d2 r) }

/-- **`Extra2` for the area `Om`** -/
theorem extra_ok2 (C : Cert) (mL mS : ℕ) (a0 : C.D.aL 0 = []) (a1 : C.D.aL 1 = scl (mL + mS) triL)
    (a2 : C.D.aL 2 = scl (2 * mL) rowB) (a3 : C.D.aL 3 = scl (2 * mL) rowC) (a4 : C.D.aL 4 = scl (2 * mS) rowA)
    (au : C.ua = (mL + mS) * 2 ^ 40) (aL : C.uL = mL * 2 ^ 40) (aS : C.uS = mS * 2 ^ 40)
    (h09 : S09) (h10 : S10) (h11 : S11) (h12 : S12) (h15 : S15) (h16 : S16) (h17 : S17) (h21 : S21)
    {Y : Config} (low : Low Y) {A : P24.CaseGeometry.Faceted Y} {σ : Equiv.Perm Label} (L : Labelled A σ) (hZ : Good fun i => Y (σ i)) :
    Extra2 Om C (fun i => Y (σ i)) :=
  extra_of2 (fun _ _ _ => rowA_le) C mL mS a0 a1 a2 a3 a4 au aL aS h09 h10 h11 h12 h15 h16 h17 h21 low L hZ
end P24.Term
