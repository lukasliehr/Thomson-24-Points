import P24.TermAreaPoly
import P24.TermAreaDat

/-! # The polynomial inequalities on the boxes

`C ^ 2 (qA + qb k + qc k ^ 2 - qM p ^ 2) > 0` for `k = D / C`, and `0.012 C < D < C / 2`. -/

namespace P24.Area
open P24.Plan

def cP : P3 := [[[1, 1], [1, 1]], [[1, 1], [1, 1]]]
def dP : P3 := [[[1, 0, -1], [], [-1]], [[], [0, 2]], [[-1]]]
/-- `s = 1` for the whole area, `s = 4` for the half -/
def kP (s : ℤ) (l : List (ℤ × ℕ × ℕ × ℕ)) : P3 :=
  let cp := mul3 cP (toP3 l)
  add3 (smul3 (2 ^ 80) (add3 (mul3 cP (add3 (smul3 qA cP) (smul3 qb dP))) (smul3 qc (mul3 dP dP)))) (smul3 (-(s * qM)) (mul3 cp cp))

set_option Elab.async false
set_option maxRecDepth 100000
noncomputable def DL : ℕ := lit% pack3 PL (add3 (smul3 500 dP) (smul3 (-6) cP))
theorem aL : agree3 PL DL (add3 (smul3 500 dP) (smul3 (-6) cP)) = true := by decide +kernel
theorem cL : CAP.Bernstein.check PL DL TL = true := by decide +kernel
noncomputable def DU : ℕ := lit% pack3 PU (add3 (smul3 1 cP) (smul3 (-2) dP))
theorem aU : agree3 PU DU (add3 (smul3 1 cP) (smul3 (-2) dP)) = true := by decide +kernel
theorem cU : CAP.Bernstein.check PU DU TU = true := by decide +kernel
noncomputable def DT : ℕ := lit% pack3 PT (kP 1 triL)
theorem aT : agree3 PT DT (kP 1 triL) = true := by decide +kernel
theorem cT : CAP.Bernstein.check PT DT TT = true := by decide +kernel
noncomputable def DB : ℕ := lit% pack3 PB (kP 4 rowB)
theorem aB : agree3 PB DB (kP 4 rowB) = true := by decide +kernel
theorem cB : CAP.Bernstein.check PB DB TB = true := by decide +kernel
noncomputable def DC : ℕ := lit% pack3 PC (kP 4 rowC)
theorem aC : agree3 PC DC (kP 4 rowC) = true := by decide +kernel
theorem cC : CAP.Bernstein.check PC DC TC = true := by decide +kernel
end P24.Area
