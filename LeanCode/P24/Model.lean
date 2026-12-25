import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Definitions of the statement of `Showcase.lean`: configurations of 24 unit vectors, the energy
and the reference family. -/

open scoped BigOperators

namespace P24

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Label := Fin 24
abbrev Config := Fin 24 → V

noncomputable def energy (X : Fin 24 → V) : ℝ :=
  ∑ i : Fin 24, ∑ j : Fin 24, if i < j then (‖X i - X j‖)⁻¹ else (0 : ℝ)

def admissible (X : Fin 24 → V) : Prop := Function.Injective X ∧ ∀ i, ‖X i‖ = 1

/-- The 24 rotations of the cube applied to the unit vector in the direction `(1, b, c)`. -/
noncomputable def conf (b c : ℝ) : Fin 24 → V :=
  let u := (Real.sqrt (1 + b^2 + c^2))⁻¹
  let v := b * u
  let w := c * u
  ![!₂[u, v, w], !₂[u, -v, -w], !₂[-u, v, -w],
    !₂[-u, -v, w], !₂[u, -w, v], !₂[u, w, -v],
    !₂[-u, w, v], !₂[-u, -w, -v], !₂[v, u, -w],
    !₂[-v, u, w], !₂[v, -u, w], !₂[-v, -u, -w],
    !₂[v, w, u], !₂[-v, -w, u], !₂[v, -w, -u],
    !₂[-v, w, -u], !₂[w, u, v], !₂[-w, u, -v],
    !₂[-w, -u, v], !₂[w, -u, -v], !₂[-w, v, u],
    !₂[w, -v, u], !₂[w, v, -u], !₂[-w, -v, -u]]

/-- The energy of the reference family. -/
noncomputable def F (b c : ℝ) : ℝ := energy (conf b c)

/-- The critical pairs of the reference family in `𝒬`. -/
def Critical (b c : ℝ) : Prop :=
  b ∈ Set.Icc (512 / 1000 : ℝ) (513 / 1000) ∧ c ∈ Set.Icc (290 / 1000 : ℝ) (291 / 1000) ∧
    HasDerivAt (fun t => F t c) 0 b ∧ HasDerivAt (fun t => F b t) 0 c

noncomputable def b0 : ℝ := 512488305191310234004645741210 / 10^30
noncomputable def c0 : ℝ := 290468124012041467714135265812 / 10^30
noncomputable def e0 : ℝ := 223347074051805105217600082055860 / 10^30

def Congruent (Y X : Config) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 24)), ∀ i, Y i = R (X (σ i))

/-- The proposition of `Showcase.lean`. -/
def Statement : Prop :=
  ∃ b c : ℝ, Critical b c ∧ (∀ s t : ℝ, Critical s t → s = b ∧ t = c) ∧
    b0 < b ∧ b < b0 + 1 / 10^30 ∧ c0 < c ∧ c < c0 + 1 / 10^30 ∧
    e0 < F b c ∧ F b c < e0 + 1 / 10^30 ∧ admissible (conf b c) ∧
    ∀ X : Config, admissible X →
      F b c ≤ energy X ∧ (energy X = F b c ↔ Congruent X (conf b c))

end P24
