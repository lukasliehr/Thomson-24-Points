import T24.Rows

/-! # Finite checks of the two tables: ranges of the numbers, and every coefficient of every piece is a row -/
set_option maxRecDepth 100000
set_option Elab.async false
namespace P24.Ind
open T24.Rows
/-- multipliers within `2^25`, constants nonnegative, and the value of a row below `2^62` if all entries are below `2^28` -/
def rowOK (g : Nat) (r : Row) : Bool :=
  r.q.length == 6 && r.q.all (fun x => decide (-2^25 ≤ x)) && decide (g < 4 ∨ 0 ≤ r.f + 2^50) &&
  decide (0 ≤ r.c + 2^56 - 2^27 * s r.q + (if g = 6 then r.f + 2^50 else 0)) &&
  decide (cI g r + (if g = 4 ∨ g = 5 then (r.f + 2^50).toNat else 0) + 2^28 * (r.q.foldr (fun x a => z x + a) 0) < 2^62)
def rowsOK (ps : List Piece) : Bool := (List.range 7).all fun g => (rows g ps).all (rowOK g)
theorem rowsOK1 : rowsOK pieces1 = true := by decide +kernel
theorem rowsOK2 : rowsOK pieces2 = true := by decide +kernel

def isRow (r : Row) (p : Piece) (h : Nat) : Bool :=
  decide (r.c ≤ (nth 0 p.c h : Nat)) && decide (r.f = fr h p.a p.b) && decide (r.q = [qr 1 h p.a p.b, qr 2 h p.a p.b, qr 3 h p.a p.b, qr 4 h p.a p.b, qr 5 h p.a p.b, qr 6 h p.a p.b])
/-- the rows are the coefficients of consecutive pieces; neighbouring pieces share a row -/
def fitRows : List Row → List Piece → Bool
  | _, [] => true
  | r0 :: r1 :: r2 :: r3 :: r4 :: r5 :: r6 :: l, p :: ps =>
    isRow r0 p 0 && isRow r1 p 1 && isRow r2 p 2 && isRow r3 p 3 && isRow r4 p 4 && isRow r5 p 5 && isRow r6 p 6 && fitRows (r6 :: l) ps
  | _, _ => false
def tabFits (ps : List Piece) : Bool := (List.range 7).all fun g => fitRows (rows g ps) (ps.filter fun p => p.g == g)
theorem tabFits1 : tabFits pieces1 = true := by decide +kernel
theorem tabFits2 : tabFits pieces2 = true := by decide +kernel
end P24.Ind
namespace P24.Ind
open T24.Rows
def someRows (ps : List Piece) : Bool := (List.range 7).all (fun g => !(rows g ps).isEmpty) && ps.all fun p => Nat.blt p.g 7
theorem someRows1 : someRows pieces1 = true := by decide +kernel
theorem someRows2 : someRows pieces2 = true := by decide +kernel
/-- what is checked for a table -/
structure Tab (ps : List Piece) : Prop where
  ok : rowsOK ps = true
  fits : tabFits ps = true
  ne : someRows ps = true
  below : ps.all below = true
  cover : covers [-10000, -6620, -5010, 2510, 4112, 4866, 5400, 8110] ps = true
theorem tab1 : Tab pieces1 := ⟨rowsOK1, tabFits1, someRows1, pieces1_below, pieces1_cover⟩
theorem tab2 : Tab pieces2 := ⟨rowsOK2, tabFits2, someRows2, pieces2_below, pieces2_cover⟩
end P24.Ind
