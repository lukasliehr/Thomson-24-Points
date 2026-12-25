import T24.Ang

/-! # An extra test of the stored certificates: the diagonal entries of the Gram matrices

`T24.Ang.leafOK` bounds the entries off the diagonal only.  Here every diagonal entry is shown to be at most `1` (unit `2^-34`), so no
lane of the packed Gram matrices overflows.  The largest value in the data is about `.38`. -/
namespace P24.Ang
open T24.Ang (Box Tree rootOK both both_intro go)
noncomputable section

/-- square of the distance from `h` to the field `f` -/
def sqd (h f : Nat) : Nat := (fun d => Nat.mul d d) (Nat.add (Nat.sub f h) (Nat.sub h f))
/-- `Σ (entry)^2` over the rows with the offsets `l`; the fields are those of `C`, the entries are the fields minus `h` -/
def colS (C h m : Nat) (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun o _ ih => Nat.add ih (sqd h (Nat.land (Nat.shiftRight C o) m))) l
/-- the same for the last column, where the entry is the field plus one -/
def colL (C m : Nat) (l : List Nat) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun o _ ih => Nat.add ih ((fun d => Nat.mul d d) (Nat.succ (Nat.land (Nat.shiftRight C o) m)))) l
def colOK (B : Nat) (r s : List Nat) (i : Nat) : Bool :=
  (fun C => Nat.ble (Nat.add (colS C 131072 262143 r) (Nat.mul 16 (colS C 2048 4095 s))) 17179869184) (Nat.shiftRight B (Nat.mul 36 i))
def lastColOK (B : Nat) (r s : List Nat) : Bool :=
  (fun C => Nat.ble (Nat.add (colL C 262143 r) (Nat.mul 16 (colL C 4095 s))) 17179869184) (Nat.shiftRight B 828)
def matOK (B : Nat) (r s : List Nat) : Bool :=
  both (lastColOK B r s) (Nat.rec (motive := fun _ => Bool) true (fun i ih => both (colOK B r s i) ih) 23)

def r1 : List Nat := [0, 18, 864, 882, 1728, 1746, 2592, 2610, 3456, 3474, 4320, 4338, 5184, 5202, 6048, 6066]
def r2 : List Nat := [6912, 6930, 7776, 7794, 8640, 8658]
def r3 : List Nat := [9504, 9522, 10368, 10386, 11232, 11250]
def r4 : List Nat := [12096, 12114, 12960, 12978, 13824, 13842, 14688]
def r5 : List Nat := [14706, 15552, 15570, 16416, 16434, 17280]
def r6 : List Nat := [17298]
def s1 : List Nat := [18144, 18156, 18168, 19008, 19020]
def s2 : List Nat := [19032, 19872, 19884, 19896, 20736, 20748, 20760, 21600, 21612, 21624]
def s3 : List Nat := [22464, 22476, 22488, 23328, 23340, 23352]
def s4 : List Nat := [24192, 24204, 24216, 25056, 25068]
def s5 : List Nat := [25080, 25920, 25932, 25944]
def s6 : List Nat := [26784, 26796, 26808, 27648, 27660, 27672]

def fitB (B : Nat) : Bool :=
  both (matOK B r1 s1) (both (matOK B r2 s2) (both (matOK B r3 s3) (both (matOK B r4 s4) (both (matOK B r5 s5) (matOK B r6 s6)))))
/-- the test for all certificates of a tree -/
def fit (t : Tree) : Bool :=
  Tree.rec (motive := fun _ => Bool) (fun _ B _ => fitB B) (fun _ _ _ _ il ir => both il ir) (fun _ _ _ il ir => both il ir) (fun _ _ ih => ih) t

/-- the case is closed by a tree of certificates that also passes the extra test -/
def Closed (b : Box) : Prop := ∃ t, rootOK b t = true ∧ fit t = true
theorem closed_of {b : Box} {t : Tree}
    (h : both (T24.Ang.edgesOK (Box.E b)) (T24.Ang.facesOK (T24.Ang.Root.F (Box.R b)) (Box.E b) (T24.Ang.Root.A (Box.R b))) = true)
    (k : go (Box.R b) t (Box.LO b) (Box.HI b) = true) (f : fit t = true) : Closed b := ⟨t, both_intro h k, f⟩
end
end P24.Ang
