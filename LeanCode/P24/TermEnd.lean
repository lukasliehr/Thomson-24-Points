import P24.Main
import P24.TermFin
import P24.TermRef
import P24.GoodFin
import P24.TermExtra2

/-! # The labelled minimizers are close to the reference configuration -/

noncomputable section
namespace P24.Term
open Finset CaseGeometry Hull24
open scoped RealInnerProductSpace

theorem energy_perm (Y : Config) (σ : Equiv.Perm Label) : energy (fun i => Y (σ i)) = energy Y :=
  energy_congruent ⟨LinearIsometryEquiv.refl ℝ V, σ, fun _ => rfl⟩

theorem cert_ref : cert.ref = fun i j => (tauN (rel i j) : ℝ) / 2 ^ 45 := by
  have h : ∀ a : Label, cert.g.τ a.val = tauN a := by decide +kernel
  funext i j
  unfold Cert.ref
  rw [h]
  rfl

/-- the constants: a configuration with energy below `U` lies in the ball of radius `1.0399` -/
theorem final_ok : 0 < cert.g.kp ∧ 223347074052 * cert.g.κ * 10 ^ 8 ≤ final * 10 ^ 17 + 108139201 * 10 ^ 9 * cert.g.kp := by
  constructor <;> decide +kernel

theorem radius {N : ℤ} {k p : ℕ} {g e : ℝ} (h : (N : ℝ) + p * g ≤ k * e) (he : e < U)
    (h0 : 0 < p ∧ 223347074052 * (k : ℤ) * 10 ^ 8 ≤ N * 10 ^ 17 + 108139201 * 10 ^ 9 * p) : g ≤ 1.0399 ^ 2 := by
  obtain ⟨hp, hf⟩ := h0
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hf' : 223347074052 * (k : ℝ) * 10 ^ 8 ≤ N * 10 ^ 17 + 108139201 * 10 ^ 9 * p := by exact_mod_cast hf
  have hk : (k : ℝ) * e ≤ k * U := mul_le_mul_of_nonneg_left he.le (Nat.cast_nonneg k)
  simp only [U] at hk
  by_contra hg
  have h2 := mul_lt_mul_of_pos_left (not_le.mp hg) hp'
  norm_num at h2 hk
  linarith

theorem s50 : S09 → S10 → S11 → S12 → S14 → S15 → S16 → S17 → S21 → S24 → P24.S50r := by
  intro h09 h10 h11 h12 h14 h15 h16 h17 h21 h24 b c hc
  refine ⟨cert.ref, by rw [cert_ref]; exact ref_near hc, fun Y hY A σ hσ => ?_⟩
  have hg := P24.Good.good h09 h10 h11 h14 h24 Y hY A σ hσ
  have h := cert.bound valid hg (extra_ok2 cert mL mS rfl rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) h09 h10 h11 h12 h15 h16 h17 h21 hY hσ hg)
  rw [energy_perm] at h
  exact radius h hY.2.2 final_ok

end P24.Term
end
