import P24.TermPair
import P24.TermEnv
import P24.TermAreaDat

/-! # Reading packed numbers: slots, columns, scaled lists (used by the generated files) -/

noncomputable section
namespace P24.Term
open Finset Ex CAP

/-- slot `i` of width `w` -/
def tab (w N i : ℕ) : ℕ := Nat.land (Nat.shiftRight N (Nat.mul w i)) (mask w)
/-- column `i` of an upper triangular matrix whose columns are stored one after the other; the entries below the
diagonal are the offsets `Bn` -/
def tcol (w0 Bn N i : ℕ) : ℕ :=
  Nat.add (Nat.land (Nat.shiftRight N (Nat.mul w0 (Nat.shiftRight (Nat.mul i (Nat.succ i)) 1))) (mask (Nat.mul w0 (Nat.succ i))))
    (Nat.shiftLeft (Nat.shiftRight Bn (Nat.mul w0 (Nat.succ i))) (Nat.mul w0 (Nat.succ i)))
/-- groups of neighbouring entries are moved to their places; `mu` spreads one group -/
def spr (mu : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → ℕ :=
  List.rec (fun _ U => U) (fun g _ ih x U => ih (Nat.shiftRight x g.1)
    (Nat.add U (Nat.shiftLeft (Nat.mul (Nat.land x (mask g.1)) mu) g.2)))
def scol (mu : ℕ) (gr : List (ℕ × ℕ)) (w0 Bn N i : ℕ) : ℕ := spr mu gr (tcol w0 Bn N i) 0

/-- all coefficients of a polynomial times `m` -/
def scl (m : ℕ) (l : List (ℤ × ℕ × ℕ × ℕ)) : List (ℤ × ℕ × ℕ × ℕ) := l.map fun q => ((m : ℤ) * q.1, q.2)

end P24.Term
end
