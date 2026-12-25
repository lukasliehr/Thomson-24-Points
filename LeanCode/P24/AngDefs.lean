import P24.Interface
import T24.Ang

/-! # Angular cases: what it means that a configuration lies in a stored case (D18) -/

namespace P24.Ang
open P24 CaseGeometry
open T24.Ang (Box Root Passed)
noncomputable section

/-- The 26 nodes of the grid in units of `10^-4`. The numbers 7 and 8 are both `.54`: 7 closes the weak range, 8 opens the strong one. -/
def grid : List ℕ := [4112, 4320, 4520, 4700, 4870, 5040, 5220, 5400, 5400, 5700, 6000, 6350, 6650, 6870, 6990, 7090, 7170, 7250,
  7320, 7390, 7460, 7540, 7630, 7740, 7910, 8110]
def node (i : ℕ) : ℝ := ((grid.getD i 0 : ℕ) : ℝ) / 10000
/-- the vertex with the number `n` -/
def vx (n : ℕ) : Label := Fin.ofNat 24 n
/-- the ends of the edge number `e`; `E` holds 10 bits per edge -/
def ea (E e : ℕ) : ℕ := Nat.mod (Nat.shiftRight E (Nat.add (Nat.mul 10 e) 5)) 32
def eb (E e : ℕ) : ℕ := Nat.mod (Nat.shiftRight E (Nat.mul 10 e)) 32
/-- the range fields: 8 bits per edge -/
def rg (R e : ℕ) : ℕ := Nat.mod (Nat.shiftRight R (Nat.mul 8 e)) 256
/-- The marked corners of the faces, as codes `1024 p + 32 x + y`, `p` the vertex, `x < y` the other vertices of the face.
A face word has 40 bits: three vertices (5 bits each), three edge numbers (7 bits each), an orientation bit, three marks. -/
def marksF (g : ℕ) : List ℕ :=
  (fun a b c => (if Nat.testBit g 37 then [Nat.add (Nat.add (Nat.mul 1024 a) (Nat.mul 32 b)) c] else []) ++
    ((if Nat.testBit g 38 then [Nat.add (Nat.add (Nat.mul 1024 b) (Nat.mul 32 a)) c] else []) ++
      (if Nat.testBit g 39 then [Nat.add (Nat.add (Nat.mul 1024 c) (Nat.mul 32 a)) b] else [])))
    (Nat.mod g 32) (Nat.mod (Nat.shiftRight g 5) 32) (Nat.mod (Nat.shiftRight g 10) 32)
def marks (F : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [] (fun f ih => marksF (Nat.shiftRight F (Nat.mul 40 f)) ++ ih) 44
/-- the angle at a corner -/
def ang (Z : Config) (m : ℕ) : ℝ :=
  angle (prod Z (vx (m / 32 % 32)) (vx (m % 32))) (prod Z (vx (m / 1024)) (vx (m / 32 % 32))) (prod Z (vx (m / 1024)) (vx (m % 32)))
/-- the product of an edge, and of a pair with the code `32 p + q` -/
def ed (E : ℕ) (Z : Config) (e : ℕ) : ℝ := prod Z (vx (ea E e)) (vx (eb E e))
def pr (Z : Config) (p : ℕ) : ℝ := prod Z (vx (p / 32)) (vx (p % 32))

end
end P24.Ang
