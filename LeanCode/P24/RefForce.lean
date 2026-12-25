import P24.RefAlign

/-! Energy and force together: the exact pairwise identity of A41. -/

namespace P24.Ref
open Finset
open scoped RealInnerProductSpace
noncomputable section

/-- A sum over the 276 pairs. -/
def pairSum (f : Fin 24 → Fin 24 → ℝ) : ℝ := ∑ i, ∑ j, if i < j then f i j else 0

theorem pairSum_add (f g : Fin 24 → Fin 24 → ℝ) : pairSum (fun i j => f i j + g i j) = pairSum f + pairSum g := by
  simp only [pairSum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> simp

theorem pairSum_mul (c : ℝ) (f : Fin 24 → Fin 24 → ℝ) : pairSum (fun i j => c * f i j) = c * pairSum f := by
  simp only [pairSum, mul_sum, mul_ite, mul_zero]

theorem pairSum_congr {f g : Fin 24 → Fin 24 → ℝ} (h : ∀ i j, i < j → f i j = g i j) : pairSum f = pairSum g :=
  sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split <;> [exact h _ _ ‹_›; rfl]

theorem pairSum_le {f g : Fin 24 → Fin 24 → ℝ} (h : ∀ i j, i < j → f i j ≤ g i j) : pairSum f ≤ pairSum g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => by split <;> [exact h _ _ ‹_›; exact le_rfl]

theorem energy_pairSum (Y : Config) : energy Y = pairSum fun i j => ‖Y i - Y j‖⁻¹ := rfl

/-- The force equations against a field `d` with `⟪zᵢ, dᵢ⟫ = c |dᵢ|²`, pair by pair. -/
theorem force_pairs {Z d : Config} (hz : ∀ i, ‖Z i‖ = 1) (st : stationary Z) {c : ℝ}
    (hd : ∀ i, ⟪Z i, d i⟫ = c * ‖d i‖ ^ 2) :
    pairSum (fun i j => (‖Z i - Z j‖⁻¹) ^ 3 *
      (c * ‖Z i - Z j‖ ^ 2 / 2 * (‖d i‖ ^ 2 + ‖d j‖ ^ 2) - ⟪Z i - Z j, d i - d j⟫)) = 0 := by
  let f := fun i j => (‖Z i - Z j‖⁻¹) ^ 3 * (⟪Z j, d i⟫ - ⟪Z i, Z j⟫ * ⟪Z i, d i⟫)
  have row (i) : ∑ j, f i j = 0 := by
    have h := congrArg (fun v : V => ⟪v, d i⟫) (st i)
    simpa only [sum_inner, real_inner_smul_left, inner_sub_left, inner_zero_left, f] using h
  have tot : ∑ i, ∑ j, f i j = 0 := sum_eq_zero fun i _ => row i
  rw [sum_diag_cross univ f] at tot
  have diag (i) : f i i = 0 := by simp [f]
  simp only [diag, sum_const_zero, zero_add] at tot
  rw [← tot]
  refine pairSum_congr fun i j _ => ?_
  have s2 : ‖Z i - Z j‖ ^ 2 = 2 - 2 * ⟪Z i, Z j⟫ := by rw [norm_sub_sq_real, hz, hz]; ring
  have c1 : ⟪Z j, Z i⟫ = ⟪Z i, Z j⟫ := real_inner_comm _ _
  simp only [f, norm_sub_rev (Z j) (Z i), c1, hd, s2, inner_sub_left, inner_sub_right]
  ring

theorem radial_left {X Y : Config} (hx : ∀ i, ‖X i‖ = 1) (hy : ∀ i, ‖Y i‖ = 1) (i : Fin 24) :
    ⟪X i, (Y - X) i⟫ = -(1 / 2) * ‖(Y - X) i‖ ^ 2 := by
  rw [Pi.sub_apply, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hx, hy, real_inner_comm]; ring

theorem radial_right {X Y : Config} (hx : ∀ i, ‖X i‖ = 1) (hy : ∀ i, ‖Y i‖ = 1) (i : Fin 24) :
    ⟪Y i, (Y - X) i⟫ = 1 / 2 * ‖(Y - X) i‖ ^ 2 := by
  rw [Pi.sub_apply, norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, hx, hy]; ring

/-- The exact identity (force) of the paper, pair by pair. -/
theorem force_identity {X Y : Config} (hx : ∀ i, ‖X i‖ = 1) (hy : ∀ i, ‖Y i‖ = 1) (sx : stationary X)
    (sy : stationary Y) (γ : ℝ) :
    (1 + 2 * γ) * (energy Y - energy X) = pairSum fun i j =>
      (1 + 2 * γ) * (‖Y i - Y j‖⁻¹ - ‖X i - X j‖⁻¹) +
      (1 + γ) * ((‖X i - X j‖⁻¹) ^ 3 * (‖X i - X j‖ ^ 2 / 4 * (‖(Y - X) i‖ ^ 2 + ‖(Y - X) j‖ ^ 2) +
        ⟪X i - X j, (Y - X) i - (Y - X) j⟫)) -
      γ * ((‖Y i - Y j‖⁻¹) ^ 3 * (‖Y i - Y j‖ ^ 2 / 4 * (‖(Y - X) i‖ ^ 2 + ‖(Y - X) j‖ ^ 2) -
        ⟪Y i - Y j, (Y - X) i - (Y - X) j⟫)) := by
  have jx := force_pairs hx sx (radial_left hx hy)
  have jy := force_pairs hy sy (radial_right hx hy)
  symm
  refine (pairSum_congr fun i j _ => ?_).trans
    (((pairSum_add _ _).trans (congrArg₂ (· + ·) ((pairSum_add _ _).trans (congrArg₂ (· + ·)
      ((pairSum_add _ _).trans (congrArg₂ (· + ·) (pairSum_mul (1 + 2 * γ) fun i j => ‖Y i - Y j‖⁻¹)
        (pairSum_mul (-(1 + 2 * γ)) fun i j => ‖X i - X j‖⁻¹)))
      ((pairSum_mul (-(1 + γ)) _).trans (congrArg _ jx))))
      ((pairSum_mul (-γ) _).trans (congrArg _ jy)))).trans ?_)
  · ring
  · rw [← energy_pairSum, ← energy_pairSum]; ring

end
end P24.Ref
