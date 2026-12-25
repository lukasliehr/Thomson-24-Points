import P24.PriceBern
import P24.PriceStmt
/-!
# What the certificates of the cells say (statement only)

The entry `(i_1, i_2, i_3)` of the tables `tX`, `tY` has 27 blocks of three fields with 24 bits: Bernstein coefficients of lower bounds of the three angles
(unit `2^-22`) and of minus the three hinge terms (unit `2^-22`, offset `2^23`) on the cell.
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset P24.PC P24.CaseGeometry
/-- field `k` of the block `b` -/
def e24 (N b k : ℕ) : ℕ := N / 2^(72 * b + 24 * k) % 2^24
/-- the point `x` of the interval `i` -/
def un (i : ℕ) (x : ℝ) : ℝ := (cen i + hal i * x) / 40000
/-- value of the 27 Bernstein coefficients in the fields `k` of `N` -/
def bern (N k : ℕ) (x : Fin 3 → ℝ) : ℝ := ∑ b ∈ range 27, wB x (jt 0 b) * (e24 N b k : ℕ)
structure CellsAt (i : Fin 3 → ℕ) (x : Fin 3 → ℝ) (u v w : ℝ) : Prop where
  gram : 0 < gram3 u v w
  a0 : bern (ent tX (i 0) (i 1) (i 2)) 0 x ≤ 2^22 * angle u v w
  a1 : bern (ent tX (i 0) (i 1) (i 2)) 1 x ≤ 2^22 * angle v w u
  a2 : bern (ent tX (i 0) (i 1) (i 2)) 2 x ≤ 2^22 * angle w u v
  h0 : bern (ent tY (i 0) (i 1) (i 2)) 0 x ≤ 2^23 - 2^22 * (polyH u * hinge u v w)
  h1 : bern (ent tY (i 0) (i 1) (i 2)) 1 x ≤ 2^23 - 2^22 * (polyH v * hinge v w u)
  h2 : bern (ent tY (i 0) (i 1) (i 2)) 2 x ≤ 2^23 - 2^22 * (polyH w * hinge w u v)
/-- soundness of the cells -/
def Cells : Prop := ∀ i : Fin 3 → ℕ, (∀ a, i a < 15) → exm (i 0) (i 1) (i 2) = false → ∀ x : Fin 3 → ℝ, (∀ a, |x a| ≤ 1) →
  CellsAt i x (un (i 0) (x 0)) (un (i 1) (x 1)) (un (i 2) (x 2))
end P24.PriceCalc
