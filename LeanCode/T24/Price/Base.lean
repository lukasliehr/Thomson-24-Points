set_option Elab.async false
/-!
Long numbers as balanced binary trees of short literals (the reader of Lean needs quadratic time for a long literal).
-/
namespace T24.Price
noncomputable section
/-- binary tree of numbers -/
inductive Tr where
  | l (x : Nat)
  | n (a b : Tr)
/-- the number with the lower half `a` and the upper half `b`, the lower half having `w` bits at the root -/
def ct (w : Nat) (t : Tr) : Nat :=
  Tr.rec (motive := fun _ => Nat → Nat) (fun x _ => x)
    (fun _ _ fa fb w => Nat.add (fa (Nat.shiftRight w 1)) (Nat.shiftLeft (fb (Nat.shiftRight w 1)) w)) t w
end
end T24.Price
