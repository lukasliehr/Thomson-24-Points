import P24.SepTyped
import P24.SepArc

/-! Four marked points `0, 1, 2, 3` with the crossing arcs `01` and `23`: types of pairs and kinds of triples. -/
namespace P24.Sep.Cross
open Finset

/-- 0: ends of different arcs, 1: ends of an arc, 2: a marked and another point, 3: two other points. -/
def ty (i j : ℕ) : ℕ :=
  bif Nat.blt i 4 then bif Nat.blt j 4 then bif Nat.beq (Nat.div i 2) (Nat.div j 2) then 1 else 0 else 2
  else bif Nat.blt j 4 then 2 else 3
def ro (i : ℕ) : ℕ := bif Nat.blt i 4 then 0 else 1
def kd (i j k : ℕ) : ℕ :=
  bif Nat.blt i 4 then
    bif Nat.blt j 4 then bif Nat.blt k 4 then 0 else Nat.succ (ty i j)
    else bif Nat.blt k 4 then Nat.succ (ty i k) else 3
  else bif Nat.blt j 4 then bif Nat.blt k 4 then Nat.succ (ty j k) else 3
    else bif Nat.blt k 4 then 3 else 4
def mul (t c : ℕ) : ℕ := ([[2,20,0,0,0],[2,0,20,0,0],[0,2,1,19,0],[0,0,0,4,18]].getD t []).getD c 0
def N (t : ℕ) : ℕ := [8,4,160,380].getD t 0

set_option maxRecDepth 100000 in
theorem typing : Typing ty ro kd 4 5 mul N := typing_of (by decide +kernel) (by decide +kernel) (by decide +kernel)

end P24.Sep.Cross
