import T24.Core
import T24.Data.Roots
import T24.Data.Keys
/-! The traversal applied to the registered graphs -/
namespace T24
noncomputable section
def at1 (l : List Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih i => Nat.rec (motive := fun _ => Nat) a (fun j _ => ih j) i) l i
def at2 (l : List (List Nat)) (i j : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih i => Nat.rec (motive := fun _ => Nat) (at1 a j) (fun k _ => ih k) i) l i
def at3 (l : List (List (List Nat))) (i j k : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih i => Nat.rec (motive := fun _ => Nat) (at2 a j k) (fun m _ => ih m) i) l i
def pickAt (l : List (List (List Nat))) (i : Nat) : Nat := at3 l (Nat.shiftRight i 10) (Nat.land (Nat.shiftRight i 5) 31) (Nat.land i 31)
def rootAt (i : Nat) : Nat := pickAt roots i
def keyAt (i : Nat) : Nat := pickAt keys i
/-- a stream given in pieces of 2048 bits -/
def join (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun h _ ih => Nat.add h (Nat.shiftLeft ih 2048)) l
def ordOf (A : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih A => ifz A 0 (Nat.succ (ih (Nat.shiftRight A 32)))) 25 A
def rootGood (A : Nat) (h : List Nat) : Nat := rootOK rootAt keyAt (ordOf A) A (join h)
/-- the roots `i, i+1, ...` are traversed successfully with the given streams -/
def rootsGood (i : Nat) (hs : List (List Nat)) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
   (fun h _ ih i => Nat.rec (motive := fun _ => Bool) (ih (Nat.succ i)) (fun _ _ => false) (Nat.xor (rootGood (rootAt i) h) 1)) hs i
end
end T24
