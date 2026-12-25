import P24.SepTyped

/-! Two marked points `0, 1`: types of pairs and kinds of triples. -/
namespace P24.Sep.Mark
open Finset

def ro (i : ℕ) : ℕ := bif Nat.blt i 2 then 0 else 1
/-- 0: both points marked, 1: one, 2: none. -/
def ty (i j : ℕ) : ℕ := Nat.add (ro i) (ro j)
/-- 0: two marked points, 1: one, 2: none. -/
def kd (i j k : ℕ) : ℕ := Nat.pred (Nat.add (ty i j) (ro k))
def mul (t c : ℕ) : ℕ := ([[22,0,0],[1,21,0],[0,2,20]].getD t []).getD c 0
def N (t : ℕ) : ℕ := [2,88,462].getD t 0

set_option maxRecDepth 100000 in
theorem typing : Typing ty ro kd 3 3 mul N := typing_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

end P24.Sep.Mark
