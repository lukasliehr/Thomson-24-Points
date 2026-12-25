import P24.PlanDegData

/-! The three polynomial inequalities on the faces at a vertex (A18, C10). -/

namespace P24.Plan.Deg

/-- `2^72 (1 - u²)(1 - v²)` times (pair terms + angle term - `A`), minus the error `err`. -/
def secT (a1 a2 g r1 r2 : Poly) (A F t0 t1 t2 err : Int) : Terms :=
  [(mul (smul (2 ^ 46) a1) [1, 0, -1], [1, 0, -1], [1]), ([1, 0, -1], mul (smul (2 ^ 46) a2) [1, 0, -1], [1]),
   ([1, 0, -1], [1, 0, -1], add (smul (2 ^ 46) g) [F * t0 * 2 ^ 40 - A * 2 ^ 52]), (r1, r2, [0, F * t1]),
   (0 :: r1, 0 :: r2, [-(F * t1)]), ([1], [1], [0, 0, F * t2 * 2 ^ 40]), ([0, 1], [0, 1], [0, -(2 * F * t2 * 2 ^ 40)]),
   ([0, 0, 1], [0, 0, 1], [F * t2 * 2 ^ 40]), ([1], [1], [-err])]
/-- The charge of a weak spoke. -/
def chgT (m p : Poly) : Terms :=
  [(mul m [1, 0, -1], mul p [1, 0, -1], smul (2 ^ 17) (0 :: p)), (mul m [1, 0, -1], 0 :: mul p [1, 0, -1], smul (2 ^ 17) p),
   (mul (mul m [1, 0, -1]) [1, 1], mul p [1, 0, -1], smul (-2 ^ 17) p)]

def sssS : Terms := secT aS aS gS rS rS Ai Fi (nth Q 0) (nth Q 1) (nth Q 2) sssE
def sswS : Terms := secT aS aS gW rS rS Ai Fi (nth Q 0) (nth Q 1) (nth Q 2) sswE
def wssS : Terms := secT aW aS gS rW rS Ai Fi (nth Q 0) (nth Q 1) (nth Q 2) wssE ++ chgT ch ph

def sssD : Nat := lit% pack sssP.n sssP.V sssP.aH sssS
def sswD : Nat := lit% pack sswP.n sswP.V sswP.aH sswS
def wssD : Nat := lit% pack wssP.n wssP.V wssP.aH wssS

set_option Elab.async false

theorem sssA : agree sssP sssD sssS = true := by decide +kernel
theorem sswA : agree sswP sswD sswS = true := by decide +kernel
theorem wssA : agree wssP wssD wssS = true := by decide +kernel
theorem sssC : CAP.Bernstein.check sssP sssD sssT = true := by decide +kernel
theorem sswC : CAP.Bernstein.check sswP sswD sswT = true := by decide +kernel
theorem wssC : CAP.Bernstein.check wssP wssD wssT = true := by decide +kernel
end P24.Plan.Deg
