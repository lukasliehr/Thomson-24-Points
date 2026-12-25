import P24.PriceLeafS
import P24.PriceCheck
/-!
# Soundness of trees of boxes
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset P24.PC P24.Curv P24.CaseGeometry
theorem r_orb {a b : Bool} : orb a b = true ↔ a = true ∨ b = true := by cases a <;> cases b <;> simp [orb, r_cnd]
/-- range of a coordinate; the left end is excluded in the sorted case -/
def Rgn (su : Bool) (a b : ℕ) (u : ℝ) : Prop := (a:ℝ) ≤ 40000 * u ∧ (su = true → (a:ℝ) < 40000 * u) ∧ 40000 * u ≤ b
theorem Rgn.spl {su : Bool} {a b : ℕ} {u : ℝ} (h : Rgn su a b u) (p : ℕ) : Rgn su a p u ∨ Rgn su p b u := by
  rcases le_or_gt (40000 * u) p with g | g
  · exact Or.inl ⟨h.1, h.2.1, g⟩
  · exact Or.inr ⟨g.le, fun _ => g, h.2.2⟩
/-- the additional condition of the area certificate -/
def Srt (u v w : ℝ) : Prop := 882 * ((1 - u) * (1 - v) * (1 - w)) ≤ 184 * Dl u v w ∧ u ≤ v ∧ v ≤ w
theorem uns_sound {a1 b1 a2 b2 a3 b3 : ℕ} (h : unsB a1 b1 a2 b2 a3 b3 = true) {u v w : ℝ} (hu : Rgn true a1 b1 u) (hv : Rgn true a2 b2 v) (hw : Rgn true a3 b3 w)
    (hs : Srt u v w) : False := by
  rw [unsB] at h; simp only [r_bt, r_ble, r_blt, QQ_eq, r_mul, r_add, r_sub, sqr] at h
  obtain ⟨h1, h2, h3, h⟩ := h
  zify [h1, h2, h3] at h
  have h' : (184 * (64000000000000 + 2 * (b1 * (b2 * b3))) : ℝ) < 882 * ((40000 - b1) * ((40000 - b2) * (40000 - b3))) + 184 * (40000 * (a1 * a1 + (a2 * a2 + a3 * a3))) := by exact_mod_cast h
  obtain ⟨s, -, -⟩ := hs
  have d1 : (b1:ℝ) ≤ 40000 := by exact_mod_cast h1
  have d2 : (b2:ℝ) ≤ 40000 := by exact_mod_cast h2
  have d3 : (b3:ℝ) ≤ 40000 := by exact_mod_cast h3
  have a10 : (0:ℝ) ≤ a1 := Nat.cast_nonneg _
  have a20 : (0:ℝ) ≤ a2 := Nat.cast_nonneg _
  have a30 : (0:ℝ) ≤ a3 := Nat.cast_nonneg _
  obtain ⟨u1, -, u2⟩ := hu; obtain ⟨v1, -, v2⟩ := hv; obtain ⟨w1, -, w2⟩ := hw
  unfold Dl at s
  have e : 882 * ((40000 - 40000*u) * ((40000 - 40000*v) * (40000 - 40000*w))) ≤ 184 * (64000000000000 + 2 * (40000*u * (40000*v * (40000*w))) - 40000 * (40000*u * (40000*u) + (40000*v * (40000*v) + 40000*w * (40000*w)))) := by
    have := mul_le_mul_of_nonneg_left s (show (0:ℝ) ≤ 64000000000000 by norm_num)
    linarith
  generalize 40000 * u = U at *
  generalize 40000 * v = V at *
  generalize 40000 * w = W at *
  have U0 : 0 ≤ U := by linarith
  have V0 : 0 ≤ V := by linarith
  have W0 : 0 ≤ W := by linarith
  have m1 : (40000 - (b1:ℝ)) * ((40000 - b2) * (40000 - b3)) ≤ (40000 - U) * ((40000 - V) * (40000 - W)) :=
    mul_le_mul (by linarith) (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have m2 : U * (V * W) ≤ b1 * (b2 * b3) := mul_le_mul u2 (mul_le_mul v2 w2 W0 (by linarith)) (mul_nonneg V0 W0) (by linarith)
  have m3 : (a1:ℝ) * a1 ≤ U * U := mul_le_mul u1 u1 a10 U0
  have m4 : (a2:ℝ) * a2 ≤ V * V := mul_le_mul v1 v1 a20 V0
  have m5 : (a3:ℝ) * a3 ≤ W * W := mul_le_mul w1 w1 a30 W0
  linarith
theorem tree_sound {F : Fn} {co1 co2 co3 : ℕ → ℤ} (hF : FnOk F co1 co2 co3) {su : Bool} {u v w : ℝ} (hs : su = true → Srt u v w) (t : BT) :
    ∀ {a1 b1 a2 b2 a3 b3 : ℕ}, t.ok F su a1 b1 a2 b2 a3 b3 = true → Rgn su a1 b1 u → Rgn su a2 b2 v → Rgn su a3 b3 w → 0 < Dl u v w ∧ 0 < Fv F co1 co2 co3 u v w := by
  induction t with
  | leaf c1 c2 c3 s1 s2 s3 f1 f2 f3 hT hq =>
    intro a1 b1 a2 b2 a3 b3 h hu hv hw
    exact leaf_sound hF h hu.1 hu.2.2 hv.1 hv.2.2 hw.1 hw.2.2
  | uns =>
    intro a1 b1 a2 b2 a3 b3 h hu hv hw
    obtain ⟨rfl, h⟩ := r_bt.mp (show P24.PC.bt su (unsB a1 b1 a2 b2 a3 b3) = true from h)
    exact (uns_sound h hu hv hw (hs rfl)).elim
  | ord =>
    intro a1 b1 a2 b2 a3 b3 h hu hv hw
    obtain ⟨rfl, h⟩ := r_bt.mp (show P24.PC.bt su (orb (Nat.ble b2 a1) (Nat.ble b3 a2)) = true from h)
    obtain ⟨-, s1, s2⟩ := hs rfl
    exfalso
    rcases r_orb.mp h with h | h
    · have := Nat.cast_le (α := ℝ).mpr (r_ble.mp h); linarith [hu.2.1 rfl, hv.2.2]
    · have := Nat.cast_le (α := ℝ).mpr (r_ble.mp h); linarith [hv.2.1 rfl, hw.2.2]
  | spl a p l r il ir =>
    intro a1 b1 a2 b2 a3 b3 h hu hv hw
    match a, h with
    | 0, h =>
      obtain ⟨h1, h2⟩ := r_bt.mp (show P24.PC.bt (l.ok F su a1 p a2 b2 a3 b3) (r.ok F su p b1 a2 b2 a3 b3) = true from h)
      rcases hu.spl p with g | g
      · exact il h1 g hv hw
      · exact ir h2 g hv hw
    | 1, h =>
      obtain ⟨h1, h2⟩ := r_bt.mp (show P24.PC.bt (l.ok F su a1 b1 a2 p a3 b3) (r.ok F su a1 b1 p b2 a3 b3) = true from h)
      rcases hv.spl p with g | g
      · exact il h1 hu g hw
      · exact ir h2 hu g hw
    | (a+2), h =>
      obtain ⟨h1, h2⟩ := r_bt.mp (show P24.PC.bt (l.ok F su a1 b1 a2 b2 a3 p) (r.ok F su a1 b1 a2 b2 p b3) = true from h)
      rcases hw.spl p with g | g
      · exact il h1 hu hv g
      · exact ir h2 hu hv g
end P24.PriceCalc
