import P24.Interface

/-! # The theorem from the statements of `P24/Interface.lean` -/

namespace P24
open Finset CaseGeometry Hull24
open scoped RealInnerProductSpace
noncomputable section

/-- A36: from the graph part, the prices and the individual certificates. -/
theorem s36 (h22 : S22) (h26 : S26) (h31 : S31) (h34 : S34) (h35 : S35) : S36 := by
  intro Y hY A
  have ha := h22 Y hY A
  have hs := h26 Y hY A
  have hl : num A.tab 7 ≤ 1 ∨ Listed A.tab := by
    by_cases h : num A.tab 7 ≤ 1
    · exact .inl h
    · exact .inr (h34 _ ha hs.2 (by omega))
  obtain ⟨i, hi, hsame⟩ := h31 _ ha hs.1 hl
  by_cases hm : i ∈ T24.angular
  · exact ⟨i, hm, hsame⟩
  · exact absurd hsame (h35 Y hY A i hi hm)

theorem gram2_triangle {s t u : Label → Label → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : gram2 s t ≤ a ^ 2) (h2 : gram2 t u ≤ b ^ 2) : gram2 s u ≤ (a + b) ^ 2 := by
  let P : Finset (Label × Label) := univ.filter fun p => p.1 < p.2
  have e (x y : Label → Label → ℝ) : gram2 x y = ∑ p ∈ P, (x p.1 p.2 - y p.1 p.2) ^ 2 := by
    rw [gram2, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
  rw [e] at h1 h2 ⊢
  have cs := Finset.sum_mul_sq_le_sq_mul_sq P (fun p => s p.1 p.2 - t p.1 p.2) (fun p => t p.1 p.2 - u p.1 p.2)
  have hx : 0 ≤ ∑ p ∈ P, (s p.1 p.2 - t p.1 p.2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy : 0 ≤ ∑ p ∈ P, (t p.1 p.2 - u p.1 p.2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h3 : (∑ p ∈ P, (s p.1 p.2 - t p.1 p.2) * (t p.1 p.2 - u p.1 p.2)) ≤ a * b := by
    apply le_of_sq_le_sq _ (mul_nonneg ha hb)
    calc _ ≤ _ := cs
      _ ≤ a ^ 2 * b ^ 2 := mul_le_mul h1 h2 hy (sq_nonneg a)
      _ = (a * b) ^ 2 := by ring
  have h4 : ∑ p ∈ P, (s p.1 p.2 - u p.1 p.2) ^ 2 = ∑ p ∈ P, (s p.1 p.2 - t p.1 p.2) ^ 2 +
      2 * ∑ p ∈ P, (s p.1 p.2 - t p.1 p.2) * (t p.1 p.2 - u p.1 p.2) + ∑ p ∈ P, (t p.1 p.2 - u p.1 p.2) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h4]; nlinarith

theorem gram2_comm (s t : Label → Label → ℝ) : gram2 s t = gram2 t s := by
  unfold gram2; congr 1; ext i; congr 1; ext j; split_ifs <;> ring

/-- A50 in the form that the certificate proves: the products are within `1.0399` of the rounded reference family. -/
def S50r : Prop := ∀ b c, Critical b c → ∃ τ : Label → Label → ℝ, gram2 τ (prod (conf b c)) ≤ (1 / 10 ^ 9) ^ 2 ∧
  ∀ Y, Low Y → ∀ (A : Faceted Y) σ, Labelled A σ → gram2 (fun i j => prod Y (σ i) (σ j)) τ ≤ 1.0399 ^ 2

/-- A51: every minimizer is congruent to the reference configuration. -/
theorem minimizer_congruent (h08 : S08) (h09 : S09) (h10 : S10) (h36 : S36) (h42 : S42) (h50 : S50r)
    {b c : ℝ} (hc : Critical b c) (hF : F b c < U) (hadm : admissible (conf b c)) {Y : Config} (hY : minimizes Y) :
    Congruent Y (conf b c) := by
  have hE : energy Y ≤ F b c := hY.2 _ hadm
  have hL : Low Y := ⟨hY.1, stationary_of_minimizes hY, hE.trans_lt hF⟩
  let A : Faceted Y := chooseFacets hY.1 (h := 0.84) (by norm_num) (h10 Y hL)
  obtain ⟨σ, hσ⟩ := h42 Y hL A (h36 Y hL A)
  obtain ⟨τ, hτ, hb⟩ := h50 b c hc
  have h2 := hb Y hL A σ hσ
  have h3 := gram2_triangle (by norm_num) (by norm_num) h2 hτ
  let Z : Config := fun i => Y (σ i)
  have eZ : Congruent Z Y := ⟨LinearIsometryEquiv.refl ℝ V, σ, fun i => rfl⟩
  have hZa : admissible Z := ⟨hY.1.1.comp σ.injective, fun i => hY.1.2 _⟩
  have hZm : minimizes Z := ⟨hZa, fun W hW => (energy_congruent eZ).trans_le (hY.2 W hW)⟩
  obtain ⟨R, hR⟩ := h08 b c hc Z hZa (stationary_of_minimizes hZm)
    (fun i j hij => (h09 Y hL _ _ (σ.injective.ne hij)).le)
    (h3.trans (by norm_num)) ((energy_congruent eZ).trans_le hE)
  refine ⟨R, σ.symm, fun i => ?_⟩
  have := hR (σ.symm i)
  simpa [Z] using this

theorem main (h02 : S02) (h08 : S08) (h09 : S09) (h10 : S10) (h36 : S36) (h42 : S42) (h50 : S50r) : Statement := by
  obtain ⟨b, c, hc, hu, h1, h2, h3, h4, h5, h6, h7⟩ := h02
  have hF : F b c < U := h6.trans (by simp only [e0, U]; norm_num)
  refine ⟨b, c, hc, hu, h1, h2, h3, h4, h5, h6, h7, ?_⟩
  obtain ⟨Z, hZ⟩ := exists_minimizer _ h7
  have key : ∀ {W : Config}, minimizes W → Congruent W (conf b c) := fun hW =>
    minimizer_congruent h08 h09 h10 h36 h42 h50 hc hF h7 hW
  have eZ : energy Z = F b c := energy_congruent (key hZ)
  intro X hX
  have hle : F b c ≤ energy X := eZ ▸ hZ.2 X hX
  refine ⟨hle, fun h => key ⟨hX, fun W hW => ?_⟩, fun h => energy_congruent h⟩
  exact h.trans_le (eZ ▸ hZ.2 W hW)

end
end P24
