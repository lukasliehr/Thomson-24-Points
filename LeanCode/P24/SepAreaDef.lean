import P24.SepFace
import P24.AreaTri
import P24.Interface

/-! What the global count uses about the areas of the faces. -/
namespace P24.Sep

/-- `gram3 * L(x, y, z) / 2^60 ≤ la / 2^60 * Om` on the supported part of a box; `x, y, z` are the local coordinates. -/
def AreaLe (h1 h2 h3 : Half) (o1 o2 : Prop) (la : ℕ) (L : List (List (List ℤ))) : Prop := ∀ u v w : ℝ,
  InBand h1 u → InBand h2 v → InBand h3 w → (o1 → u ≤ v) → (o2 → v ≤ w) → Supported u v w →
    gram3 u v w * hor3 oR (loc h1 u) (loc h2 v) (loc h3 w) L / 2^60 ≤ (la:ℝ) / 2^60 * Area.Om u v w

end P24.Sep
