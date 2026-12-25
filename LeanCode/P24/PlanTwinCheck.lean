import P24.PlanTwinData

/-! The polynomial inequalities for the six faces at two adjacent vertices of degree 4 (A19, C11). -/

namespace P24.Plan.Twin

/-- A face with both vertices: `u`, `v` spokes, `w` the edge of the two vertices. -/
def t0T (a1 a2 g r1 r2 r3 : Poly) (C F q0 q1 q2 err : Int) : Terms :=
  [(mul (smul (2 ^ 46) a1) [1, 0, -1], [1, 0, -1], [1, 0, -1]), ([1, 0, -1], mul (smul (2 ^ 46) a2) [1, 0, -1], [1, 0, -1]),
   ([1, 0, -1], [1, 0, -1], mul (add (smul (2 ^ 46) g) [2 * F * q0 * 2 ^ 40 - C * 2 ^ 52]) [1, 0, -1]),
   (r1, [0, 1, 0, -1], smul (F * q1) r3), (0 :: r1, [1, 0, -1], smul (-(F * q1)) (0 :: r3)),
   ([0, 1, 0, -1], r2, smul (F * q1) r3), ([1, 0, -1], 0 :: r2, smul (-(F * q1)) (0 :: r3)),
   ([1], [0, 0, 1, 0, -1], [F * q2 * 2 ^ 40]), ([0, 1], [0, 1, 0, -1], [0, -(2 * F * q2 * 2 ^ 40)]),
   ([0, 0, 1], [1, 0, -1], [0, 0, F * q2 * 2 ^ 40]), ([0, 0, 1, 0, -1], [1], [F * q2 * 2 ^ 40]),
   ([0, 1, 0, -1], [0, 1], [0, -(2 * F * q2 * 2 ^ 40)]), ([1, 0, -1], [0, 0, 1], [0, 0, F * q2 * 2 ^ 40]), ([1], [1], [-err])]
/-- minus `a(u) b(v)` times the support form -/
def supT (a b : Poly) : Terms :=
  [(a, b, smul (-2 ^ 46 * 2944) [1, 0, -1]), (0 :: a, 0 :: b, [0, -2 ^ 46 * 5888]), (0 :: 0 :: a, b, [2 ^ 46 * 2944]),
   (a, 0 :: 0 :: b, [2 ^ 46 * 2944]), (mul a [1, -1], mul b [1, -1], [2 ^ 46 * 14112, -2 ^ 46 * 14112])]
/-- A face with one of the vertices: `u`, `v` spokes, `w` opposite. -/
def t1T (a1 a2 g r1 r2 : Poly) (C F q0 q1 q2 err m0 m1 m2 : Int) : Terms :=
  [(mul (smul (2 ^ 46) a1) [1, 0, -1], [1, 0, -1], [1]), ([1, 0, -1], mul (smul (2 ^ 46) a2) [1, 0, -1], [1]),
   ([1, 0, -1], [1, 0, -1], add (smul (2 ^ 46) g) [F * q0 * 2 ^ 40 - C * 2 ^ 52]), (r1, r2, [0, F * q1]),
   (0 :: r1, 0 :: r2, [-(F * q1)]), ([1], [1], [0, 0, F * q2 * 2 ^ 40]), ([0, 1], [0, 1], [0, -(2 * F * q2 * 2 ^ 40)]),
   ([0, 0, 1], [0, 0, 1], [F * q2 * 2 ^ 40]), ([1], [1], [-err])] ++
  (supT (mul [m0, m1] [1, 0, -1]) [1, 0, -1] ++ supT [1, 0, -1] (smul m2 [0, 1, 0, -1]))

def t0 (a1 a2 g r1 r2 r3 : Poly) (err : Int) : Terms := t0T a1 a2 g r1 r2 r3 C0 Fi (nth Q 0) (nth Q 1) (nth Q 2) err
def t1 (a1 a2 g r1 r2 : Poly) (err : Int) : Terms := t1T a1 a2 g r1 r2 C1 Fi (nth R 0) (nth R 1) (nth R 2) err m0 m1 m2

set_option Elab.async false
def t0sssS : Terms := t0 paS paS ppS rS rS rS t0sssE
def t0sssD : Nat := lit% pack t0sssP.n t0sssP.V t0sssP.aH t0sssS
theorem t0sssA : agree t0sssP t0sssD t0sssS = true := by decide +kernel
theorem t0sssC : CAP.Bernstein.check t0sssP t0sssD t0sssT = true := by decide +kernel
def t0wssS : Terms := t0 paW paS ppS rW rS rS t0wssE
def t0wssD : Nat := lit% pack t0wssP.n t0wssP.V t0wssP.aH t0wssS
theorem t0wssA : agree t0wssP t0wssD t0wssS = true := by decide +kernel
theorem t0wssC : CAP.Bernstein.check t0wssP t0wssD t0wssT = true := by decide +kernel
def t0sswS : Terms := t0 paS paS ppW rS rS rW t0sswE
def t0sswD : Nat := lit% pack t0sswP.n t0sswP.V t0sswP.aH t0sswS
theorem t0sswA : agree t0sswP t0sswD t0sswS = true := by decide +kernel
theorem t0sswC : CAP.Bernstein.check t0sswP t0sswD t0sswT = true := by decide +kernel
def t1sssS : Terms := t1 pnS pbS abS rS rS t1sssE
def t1sssD : Nat := lit% pack t1sssP.n t1sssP.V t1sssP.aH t1sssS
theorem t1sssA : agree t1sssP t1sssD t1sssS = true := by decide +kernel
theorem t1sssC : CAP.Bernstein.check t1sssP t1sssD t1sssT = true := by decide +kernel
def t1wssS : Terms := t1 pnW pbS abS rW rS t1wssE
def t1wssD : Nat := lit% pack t1wssP.n t1wssP.V t1wssP.aH t1wssS
theorem t1wssA : agree t1wssP t1wssD t1wssS = true := by decide +kernel
theorem t1wssC : CAP.Bernstein.check t1wssP t1wssD t1wssT = true := by decide +kernel
def t1swsS : Terms := t1 pnS pbW abS rS rW t1swsE
def t1swsD : Nat := lit% pack t1swsP.n t1swsP.V t1swsP.aH t1swsS
theorem t1swsA : agree t1swsP t1swsD t1swsS = true := by decide +kernel
theorem t1swsC : CAP.Bernstein.check t1swsP t1swsD t1swsT = true := by decide +kernel
def t1sswS : Terms := t1 pnS pbS abW rS rS t1sswE
def t1sswD : Nat := lit% pack t1sswP.n t1sswP.V t1sswP.aH t1sswS
theorem t1sswA : agree t1sswP t1sswD t1sswS = true := by decide +kernel
theorem t1sswC : CAP.Bernstein.check t1sswP t1sswD t1sswT = true := by decide +kernel
end P24.Plan.Twin
