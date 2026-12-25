module

public import Init

/-! Integer polynomials in one and two variables as coefficient lists, and a test of nonnegativity on a box by
Bernstein coefficients with a subdivision tree (`Init` only). -/

@[expose] public section
namespace P24.Ref.Pol

abbrev Poly := List Int

def add : Poly → Poly → Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

def smul (c : Int) : Poly → Poly
  | [] => []
  | a :: p => c * a :: smul c p

def mul : Poly → Poly → Poly
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

/-- `(∑ p_k A^k B^(L-k), B^L)` for a list of length `L`. -/
def hom (A B : Poly) : Poly → Poly × Poly
  | [] => ([], [1])
  | c :: l =>
    match hom A B l with
    | (h, w) =>
      match mul B w with
      | w' => (add (smul c w') (mul A h), w')

/-! Polynomials in two variables: the list index belongs to the first variable. -/

def add2 : List Poly → List Poly → List Poly
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => add a b :: add2 p q

def smul2 (c : Int) : List Poly → List Poly
  | [] => []
  | a :: p => smul c a :: smul2 c p

/-- `w * c` for a polynomial `w` in the first and `c` in the second variable. -/
def out (c : Poly) : Poly → List Poly
  | [] => []
  | x :: w => smul x c :: out c w

/-- The substitution `x = (a + b s) / (q + q s)`, multiplied by a power of the denominator. -/
def hom2 (a b q : Int) : List Poly → List Poly × Poly
  | [] => ([], [1])
  | c :: l =>
    match hom2 a b q l with
    | (h, w) =>
      match mul [q, q] w with
      | w' => (add2 (out c w') (add2 (smul2 a h) ([] :: smul2 b h)), w')

def nn (p : Poly) : Bool := p.all fun c => decide (0 ≤ c)

/-- Nonnegativity on the box `[a, b] × [c, d]`, in units of `1 / q`. -/
def cell (P : List Poly) (q a b c d : Int) : Bool :=
  (hom2 a b q P).1.all fun r => nn (hom [c, d] [q, q] r).1

inductive Tr where
  | l
  | x (m : Int) (s t : Tr)
  | y (m : Int) (s t : Tr)

def cover (P : List Poly) (q : Int) : Tr → Int → Int → Int → Int → Bool
  | .l, a, b, c, d => cell P q a b c d
  | .x m s t, a, b, c, d => cover P q s a m c d && cover P q t m b c d
  | .y m s t, a, b, c, d => cover P q s a b c m && cover P q t a b m d

end P24.Ref.Pol
