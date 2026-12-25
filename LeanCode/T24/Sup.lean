/-
# The constants of the corner test

`T24/Curv.lean` uses upper bounds for second derivatives of a few fixed polynomials in `x = u_k`, `y = u_j`, `z`, valid for all products between `.41` and `.82` of which
at most one is below `.54`.  Here `a_x = y z - x`, `a_y = x z - y`, `a_z = x y - z`, `s_y = 1 - y²`, `n = 1 + x - y - z`.  They are read off from Bernstein coefficients.
A polynomial is the list of its coefficients: powers of `x`, then `y`, then `z`.

Where the bounds enter: `N2 ≥ -5` and `(3/2) 3.6 + (9/32) 2 ≤ 6` in `tOff`, `Q3 ≤ 9` in `eOff`, `2 |H''| + 5.6 |H'| + 5 H` in `eOwn` (`F4`, `G4` twice, `H4`),
`N5 ≤ 5` and `8 · 6.5 + (9/2) 15 ≤ 120` in `aOwn`.
-/
set_option Elab.async false
set_option maxRecDepth 100000
namespace T24.Curv.Sup
def ch : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => ch n k + ch n (k+1)
/-- common multiple of the binomials of `n` -/
def lc (n : Nat) : Nat := (List.range (n+1)).foldl (fun l a => Nat.lcm l (ch n a)) 1
/-- `lc n · 100^n` times the contribution of `x^a` to the Bernstein coefficient `j` on `[X/100, Y/100]` -/
def ent (n X Y j a : Nat) : Nat :=
  (lc n / ch n a) * 100^(n-a) * ((List.range (a+1)).foldl (fun s i => s + ch (n-j) (a-i) * ch j i * X^(a-i) * Y^i) 0)
def mat (n X Y : Nat) : List (List Nat) := (List.range (n+1)).map fun j => (List.range (n+1)).map fun a => ent n X Y j a
def dot : List Nat → List Int → Int
  | r :: rs, v :: vs => (r : Int) * v + dot rs vs
  | _, _ => 0
def lin : List Nat → List (List Int) → List Int
  | [r], [v] => v.map ((r : Int) * ·)
  | r :: rs, v :: vs => List.zipWith (fun a b => (r : Int) * a + b) v (lin rs vs)
  | _, _ => []
/-- all Bernstein coefficients on a box, times `scale` -/
def bern (p : List (List (List Int))) (X Y Z : Nat × Nat) : List Int :=
  let n1 := p.length - 1; let n2 := (p.headD []).length - 1; let n3 := ((p.headD []).headD []).length - 1
  let M3 := mat n3 Z.1 Z.2; let M2 := mat n2 Y.1 Y.2
  let q := p.map fun r => let r' := r.map fun v => M3.map fun m => dot m v
    (M2.map fun m => lin m r').flatten
  ((mat n1 X.1 X.2).map fun m => lin m q).flatten
def scale (p : List (List (List Int))) : Nat :=
  let n1 := p.length - 1; let n2 := (p.headD []).length - 1; let n3 := ((p.headD []).headD []).length - 1
  lc n1 * 100^n1 * (lc n2 * 100^n2) * (lc n3 * 100^n3)
/-- second derivatives -/
def d2 {α : Type} (mul : Int → α → α) (l : List α) : List α := List.zipWith (fun (k : Nat) v => mul (((k:Int)+2)*((k:Int)+1)) v) (List.range l.length) (l.drop 2)
def m1 (k : Int) (l : List Int) : List Int := l.map (k * ·)
def m2 (k : Int) (l : List (List Int)) : List (List Int) := l.map (m1 k)
def dx (p : List (List (List Int))) : List (List (List Int)) := d2 m2 p
def dy (p : List (List (List Int))) : List (List (List Int)) := p.map (d2 m1)
def dz (p : List (List (List Int))) : List (List (List Int)) := p.map (·.map (d2 (· * ·)))
def boxes : List ((Nat × Nat) × (Nat × Nat) × (Nat × Nat)) := [((54,82),(54,82),(54,82)), ((41,57),(54,82),(54,82)), ((54,82),(41,57),(54,82)), ((54,82),(54,82),(41,57))]
/-- `p ≤ b/10` resp. `-p ≤ b/10` on the four boxes -/
def le (p : List (List (List Int))) (b : Nat) : Bool := let s := scale p; boxes.all fun B => (bern p B.1 B.2.1 B.2.2).all fun c => decide (10 * c ≤ (b * s : Nat))
def ge (p : List (List (List Int))) (b : Nat) : Bool := let s := scale p; boxes.all fun B => (bern p B.1 B.2.1 B.2.2).all fun c => decide (-(10 * c) ≤ (b * s : Nat))
/-- `a_z a_y s_y - (2 y a_z + x s_y) Δ` -/
def N2 : List (List (List Int)) := [[[0, 0, 0, 0], [0, 3, 0, -2], [0, 0, 0, 0], [0, -3, 0, 0], [0, 0, 0, 0]], [[-1, 0, 0, 0], [0, 0, 0, 0], [-1, 0, 6, 0], [0, 0, 0, 0], [2, 0, 0, 0]], [[0, 0, 0, 0], [0, -3, 0, 0], [0, 0, 0, 0], [0, -3, 0, 0], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- `Δ s_y²` -/
def DS : List (List (List Int)) := [[[1, 0, -1], [0, 0, 0], [-3, 0, 2], [0, 0, 0], [3, 0, -1], [0, 0, 0], [-1, 0, 0]], [[0, 0, 0], [0, 2, 0], [0, 0, 0], [0, -4, 0], [0, 0, 0], [0, 2, 0], [0, 0, 0]], [[-1, 0, 0], [0, 0, 0], [2, 0, 0], [0, 0, 0], [-1, 0, 0], [0, 0, 0], [0, 0, 0]]]
/-- `s_y²` -/
def SS : List (List (List Int)) := [[[1], [0], [-2], [0], [1]]]
/-- `(2 a_y + n) Δ + 3 n a_y²` -/
def Q3 : List (List (List Int)) := [[[1, -1, -1, 1], [-3, 0, 3, 0], [2, -2, 0, 0]], [[1, 2, -1, -2], [0, -4, 4, 0], [2, -2, 0, 0]], [[-1, 1, 3, -3], [3, -4, 1, 0], [0, 0, 0, 0]], [[-1, -2, 3, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- `n Δ²` -/
def F4 : List (List (List Int)) := [[[1, -1, -2, 2, 1, -1], [-1, 0, 2, 0, -1, 0], [-2, 2, 2, -2, 0, 0], [2, 0, -2, 0, 0, 0], [1, -1, 0, 0, 0, 0], [-1, 0, 0, 0, 0, 0]], [[1, 0, -2, 0, 1, 0], [0, 4, -4, -4, 4, 0], [-2, -4, 2, 4, 0, 0], [0, -4, 4, 0, 0, 0], [1, 4, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [[-2, 2, 2, -2, 0, 0], [2, 4, -2, -4, 0, 0], [2, -2, 4, -4, 0, 0], [-2, -4, -4, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [[-2, 0, 2, 0, 0, 0], [0, -4, 4, 0, 0, 0], [2, 4, 4, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [[1, -1, 0, 0, 0, 0], [-1, -4, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]], [[1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0]]]
/-- `Δ² - n a_x Δ` -/
def G4 : List (List (List Int)) := [[[1, 0, -2, 0, 1], [0, -1, 1, 1, -1], [-2, 1, 2, -1, 0], [0, 1, -1, 0, 0], [1, -1, 0, 0, 0]], [[1, -1, -1, 1, 0], [-1, 3, 1, -3, 0], [-1, 1, -2, 2, 0], [1, -3, 2, 0, 0], [0, 0, 0, 0, 0]], [[-1, 0, 1, 0, 0], [0, 3, -3, 0, 0], [1, -3, 2, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]], [[-1, 1, 0, 0, 0], [1, -1, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]]
/-- `(n - 2 a_x) Δ + 3 n a_x²` -/
def H4 : List (List (List Int)) := [[[1, -1, -1, 1], [-1, -2, 1, 2], [-1, 1, 3, -3], [1, 2, -3, 0]], [[3, 0, -3, 0], [0, -4, 4, 0], [-3, 4, -1, 0], [0, 0, 0, 0]], [[2, -2, 0, 0], [-2, 2, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- `(y + z) Δ - n a_x (1 + x)` -/
def N5 : List (List (List Int)) := [[[0, 1, 0, -1], [1, -1, 0, 0], [0, 0, 0, 0], [-1, 0, 0, 0]], [[1, -1, 0, 0], [-1, -2, 3, 0], [0, 3, 0, 0], [0, 0, 0, 0]], [[2, -2, 0, 0], [-2, -1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]], [[1, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]]
/-- `(1 + x)² Δ²` -/
def U5 : List (List (List Int)) := [[[1, 0, -2, 0, 1], [0, 0, 0, 0, 0], [-2, 0, 2, 0, 0], [0, 0, 0, 0, 0], [1, 0, 0, 0, 0]], [[2, 0, -4, 0, 2], [0, 4, 0, -4, 0], [-4, 0, 4, 0, 0], [0, -4, 0, 0, 0], [2, 0, 0, 0, 0]], [[-1, 0, 0, 0, 1], [0, 8, 0, -8, 0], [0, 0, 6, 0, 0], [0, -8, 0, 0, 0], [1, 0, 0, 0, 0]], [[-4, 0, 4, 0, 0], [0, 0, 0, -4, 0], [4, 0, 8, 0, 0], [0, -4, 0, 0, 0], [0, 0, 0, 0, 0]], [[-1, 0, 2, 0, 0], [0, -8, 0, 0, 0], [2, 0, 4, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]], [[2, 0, 0, 0, 0], [0, -4, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]], [[1, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]]
/-- `(1 + x)² Δ` -/
def V5 : List (List (List Int)) := [[[1, 0, -1], [0, 0, 0], [-1, 0, 0]], [[2, 0, -2], [0, 2, 0], [-2, 0, 0]], [[0, 0, -1], [0, 4, 0], [-1, 0, 0]], [[-2, 0, 0], [0, 2, 0], [0, 0, 0]], [[-1, 0, 0], [0, 0, 0], [0, 0, 0]]]
theorem N2_bd : (ge (dx N2) 50 && ge (dy N2) 50 && ge (dz N2) 50) = true := by decide +kernel
theorem DS_bd : (le (dx DS) 0 && le (dy DS) 36 && le (dz DS) 0) = true := by decide +kernel
theorem SS_bd : (ge (dy SS) 20) = true := by decide +kernel
theorem Q3_bd : (le (dx Q3) 90 && le (dy Q3) 90 && le (dz Q3) 90) = true := by decide +kernel
theorem F4_bd : (le (dx F4) 20 && ge (dx F4) 20 && le (dy F4) 20 && ge (dy F4) 20 && le (dz F4) 20 && ge (dz F4) 20) = true := by decide +kernel
theorem G4_bd : (le (dx G4) 28 && ge (dx G4) 28 && le (dy G4) 28 && ge (dy G4) 28 && le (dz G4) 28 && ge (dz G4) 28) = true := by decide +kernel
theorem H4_bd : (le (dx H4) 50 && ge (dx H4) 50 && le (dy H4) 50 && ge (dy H4) 50 && le (dz H4) 50 && ge (dz H4) 50) = true := by decide +kernel
theorem N5_bd : (le (dx N5) 50 && le (dy N5) 50 && le (dz N5) 50) = true := by decide +kernel
theorem U5_bd : (ge (dx U5) 65 && ge (dy U5) 65 && ge (dz U5) 65) = true := by decide +kernel
theorem V5_bd : (ge (dx V5) 150 && ge (dy V5) 150 && ge (dz V5) 150) = true := by decide +kernel
end T24.Curv.Sup
