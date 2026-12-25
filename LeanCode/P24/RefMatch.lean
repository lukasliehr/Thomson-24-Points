module

public import P24.RefTab

/-! Comparison of the Gram matrix with the tables of the star tensors, in integers (`Init` only). All numbers are natural
numbers with offsets: an entry of the Gram matrix has the offset `2 ^ 22`, an entry of a table `2 ^ 55`. -/

@[expose] public section
namespace P24.Ref
open CAP

/-- Row `i` of the upper triangle: `288 - i` slots of 57 bits. -/
def rowG (R i : Nat) : Nat :=
  Nat.land (Nat.shiftRight R (Nat.mul 57 (Nat.div (Nat.mul i (Nat.sub 577 i)) 2))) (mask (Nat.mul 57 (Nat.sub 288 i)))
def sl57 (T i : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 57 i)) 144115188075855871
/-- The entry `(i, j)`, `i ≤ j`, plus `2 ^ 22`. -/
def upG (R i j : Nat) : Nat :=
  cond (Nat.beq i j) (Nat.mul 2 (sl57 (rowG R i) 0)) (Nat.add (sl57 (rowG R i) (Nat.sub j i)) 2097152)
def entG (R i j : Nat) : Nat := cond (Nat.ble i j) (upG R i j) (upG R j i)

/-- `|x - y| ≤ d` for natural numbers. -/
def nearN (x y d : Nat) : Bool := Nat.ble x (Nat.add y d) && Nat.ble y (Nat.add x d)
noncomputable def sumN (n : Nat) (f : Nat → Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k ih => frcN ih fun s => Nat.add s (f k)) n

section
variable (R : Nat) (D : Tabs)
/-- The variable `c_(g,b)`. -/
def vr (g b : Nat) : Nat := Nat.add (Nat.mul 3 g) b
/-- The index of the product of `c_(0,a)` and variable `v`. -/
def qr (a v : Nat) : Nat := Nat.add (Nat.add 72 (Nat.mul 72 a)) v

/-- Quadratic part. -/
noncomputable def okTwo (d2 : Nat) : Bool :=
  allB 24 fun k => allB 3 fun a => allB 3 fun b =>
    nearN (Nat.add (Nat.add (Nat.mul (sumN 24 fun g => entG R (vr g a) (vr (mulN g k) b)) 1048576)
        (cond (Nat.beq k 0 && Nat.beq a b) 8589934592 0)) 72057594037927936)
      (Nat.add (Nat.add (sl56 D.t2 (Nat.add (Nat.mul 9 k) (Nat.add (Nat.mul 3 a) b)))
        (sl56 D.t2 (Nat.add (Nat.mul 9 (invN k)) (Nat.add (Nat.mul 3 b) a)))) 105553116266496) d2

/-- The two parts of the difference of the cubic coefficients at `(a; (g, b), (h, c))`. -/
def g3N (a g b h c : Nat) : Nat := entG R (vr g b) (qr a (vr h c))
def t3N (a g b h c : Nat) : Nat :=
  cond (Nat.beq g 0) (sl56 D.t3 (Nat.add (Nat.mul 27 h) (Nat.add (Nat.mul 9 a) (Nat.add (Nat.mul 3 b) c)))) 36028797018963968
/-- The sum over the six images of `f`. -/
noncomputable def six (f : Nat → Nat → Nat → Nat → Nat → Nat) (a g b h c : Nat) : Nat :=
  frcN (invN g) fun g' => frcN (mulN g' h) fun u => frcN (invN h) fun h' => frcN (mulN h' g) fun u' =>
    Nat.add (Nat.add (f a g b h c) (f a h c g b)) (Nat.add (Nat.add (f b u c g' a) (f b g' a u c))
      (Nat.add (f c h' a u' b) (f c u' b h' a)))
noncomputable def okThree (d3 a : Nat) : Bool :=
  allB 24 fun g => allB 3 fun b => allB 24 fun h => allB 3 fun c =>
    nearN (Nat.add (Nat.mul (six (g3N R) a g b h c) 4194304) 216172782113783808)
      (Nat.add (six (t3N D) a g b h c) 105553116266496) d3

/-- The two parts of the difference of the quartic coefficients at `(a, p; (g, b), (h, c))`. -/
def g4N (a p g b h c : Nat) : Nat := entG R (qr a (vr g b)) (qr p (vr h c))
noncomputable def t4N (a p g b h c : Nat) : Nat :=
  Nat.add (Nat.mul 32 (cond (Nat.beq g 0) (sl56 D.t4 (Nat.add (Nat.mul 81 h) (Nat.add (Nat.mul 27 a) (Nat.add (Nat.mul 9 p) (Nat.add (Nat.mul 3 b) c)))))
      (cond (Nat.beq g h) (sl56 D.t5 (Nat.add (Nat.mul 81 h) (Nat.add (Nat.mul 27 a) (Nat.add (Nat.mul 9 p) (Nat.add (Nat.mul 3 b) c)))))
        36028797018963968)))
    (Nat.mul 117 (cond (Nat.beq a p)
      (frcN (mulN (invN g) h) fun u => sl56 D.t2 (Nat.add (Nat.mul 9 u) (Nat.add (Nat.mul 3 b) c))) 36028797018963968))
def four (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (a p g b h c : Nat) : Nat :=
  Nat.add (Nat.add (f a p g b h c) (f a p h c g b)) (Nat.add (f p a g b h c) (f p a h c g b))
noncomputable def eight (f : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (a p g b h c : Nat) : Nat :=
  cond (Nat.beq g h) (frcN (invN g) fun g' => Nat.add (four f a p g b h c) (four f b c g' a g' p))
    (Nat.mul 2 (four f a p g b h c))
noncomputable def okFour (d4 a p : Nat) : Bool :=
  allB 24 fun g => allB 3 fun b => allB 24 fun h => allB 3 fun c =>
    nearN (Nat.add (Nat.mul (eight (g4N R) a p g b h c) 536870912) 42946326046605049856)
      (Nat.add (eight (t4N D) a p g b h c) 18014398509481984) d4
end

end P24.Ref
