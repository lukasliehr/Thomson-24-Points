import P24.AngDefs

/-! # Checker for C21: every marked case is carried by an automorphism to a stored case

Sets of edges are 66-bit masks. An automorphism is stored with the inverse images of the sides and of the boundary sides of both assignments,
so that one case is compared with a few operations on masks. -/

namespace P24.Ang
open T24.Ang (Box Root Passed)
noncomputable section
local infixl:65 " +' " => Nat.add
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
local infixl:68 " &' " => Nat.land
local infixl:66 " |' " => Nat.lor

/-- one assignment: the permutation and its inverse (5 bits per label), masks of all sides, boundary sides, diagonals; the edge numbers of
`sideB`, `sideO`, `quads`; which diagonal; the opposite pairs; the diagonals that are sides of the other assignment; the four corners at the
12 ends of the diagonals; the numbers of the covering cases -/
structure Asg where
  (p q s bd rs : Nat)
  (eB eO eR dg ops ex : List Nat)
  (mks : List (List Nat))
  (h3 : List Nat)
  (h4 h5 h6 h7 : Nat)
/-- an automorphism: action on vertices (5 bits) and edges (8 bits), inverse images of `a.s, a.bd, b.s, b.bd` -/
structure Au where
  (h he sa ba sb bb : Nat)
/-- a stored case: edges with lower end at least `.54, .57, .60` and upper end at most `.54, .57, .60`, extra conditions, marked corners -/
structure Bm where
  (a b c x y z : Nat)
  (hi lo ex crn : List Nat)
structure Gr where
  (key A E ext : Nat)
  (aut : List Au)
  (bms : List Bm)
  (a b : Asg)
  (single : Bool)
  (h1 h2 : Nat)

/-- `p 0 && ... && p (n-1)` -/
def allB (n : Nat) (p : Nat → Bool) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i ih => p i && ih) n
theorem allB_spec {n : Nat} {p : Nat → Bool} (h : allB n p = true) : ∀ i < n, p i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    have h' : (p n && allB n p) = true := h
    rw [Bool.and_eq_true] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · exact ih h'.2 i h1
    · exact h1 ▸ h'.1

def bt (m e : Nat) : Bool := Nat.beq (Nat.mod (m >>' e) 2) 1
def f5 (h i : Nat) : Nat := Nat.mod (h >>' (5 *' i)) 32
/-- code of an unordered pair -/
def cp (a b : Nat) : Nat := bif Nat.blt a b then (32 *' a) +' b else (32 *' b) +' a
def adj (A i j : Nat) : Bool := bt A ((32 *' i) +' j)
def ecode (E e : Nat) : Nat := (32 *' ea E e) +' eb E e
def mv (h p : Nat) : Nat := cp (f5 h (Nat.div p 32)) (f5 h (Nat.mod p 32))
def mvc (h m : Nat) : Nat := (1024 *' f5 h (Nat.div m 1024)) +' cp (f5 h (Nat.mod (Nat.div m 32) 32)) (f5 h (Nat.mod m 32))
/-- `h` is injective on the 24 numbers -/
def injOK (h : Nat) : Bool := allB 24 fun i => Nat.blt (f5 h i) 24 && allB i fun j => !Nat.beq (f5 h i) (f5 h j)
/-- the graph as the union of its edges -/
def edgA (E : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0
  (fun e ih => (ih |' (1 <<' ((32 *' ea E e) +' eb E e))) |' (1 <<' ((32 *' eb E e) +' ea E e))) 66
/-- the numbers of the edges: ends below 24, increasing; they are all adjacent pairs -/
def edgOK (A E : Nat) : Bool := Nat.beq A (edgA E) && allB 66 fun e => Nat.blt (ea E e) (eb E e) && Nat.blt (eb E e) 24
def auOK (E : Nat) (a b : Asg) (x : Au) : Bool :=
  injOK x.h && allB 66 fun e => (Nat.blt (rg x.he e) 66 && Nat.beq (ecode E (rg x.he e)) (cp (f5 x.h (ea E e)) (f5 x.h (eb E e)))) &&
    ((bt x.sa e == bt a.s (rg x.he e) && bt x.ba e == bt a.bd (rg x.he e)) &&
     (bt x.sb e == bt b.s (rg x.he e) && bt x.bb e == bt b.bd (rg x.he e)))
/-- the four neighbouring edges of an edge: 8 bits each, 32 bits per edge -/
def nb (X e k : Nat) : Nat := Nat.mod (X >>' ((32 *' e) +' (8 *' k))) 256
def ext (X e : Nat) : Nat := ((1 <<' nb X e 0) |' (1 <<' nb X e 1)) |' ((1 <<' nb X e 2) |' (1 <<' nb X e 3))
def extOK (A E X : Nat) : Bool :=
  allB 66 fun e => allB 4 fun k => (fun f => Nat.blt f 66 &&
    ((Nat.beq (ea E e) (ea E f) && adj A (eb E e) (eb E f)) || ((Nat.beq (ea E e) (eb E f) && adj A (eb E e) (ea E f)) ||
      ((Nat.beq (eb E e) (ea E f) && adj A (ea E e) (eb E f)) || (Nat.beq (eb E e) (eb E f) && adj A (ea E e) (ea E f)))))) (nb X e k)

/-! ### Stored cases as masks -/
def lon (m : Bm) (e : Nat) : Nat := bif bt m.c e then 10 else bif bt m.b e then 9 else bif bt m.a e then 8 else 0
def hin (m : Bm) (e : Nat) : Nat := bif bt m.x e then 7 else bif bt m.y e then 9 else bif bt m.z e then 10 else 25
def bmOK (E : Nat) (b : Box) (m : Bm) : Bool :=
  (Nat.beq (Box.E b) E && allB 66 fun e => Nat.ble (rg (Box.LO b) e) (lon m e) && (Nat.ble (hin m e) (rg (Box.HI b) e) && Nat.ble (rg (Box.HI b) e) 25)) &&
  (((Root.hi10 (Box.R b) == m.hi) && (Root.lo10 (Box.R b) == m.lo)) &&
   ((Root.ex (Box.R b) == m.ex) && ((marks (Root.F (Box.R b)) == m.crn) && (!m.crn.isEmpty || Nat.beq (Root.fix (Box.R b)) 0))))
/-- the vertices in the codes of the extra conditions are below 24 -/
def codOK (m : Bm) : Bool := ((m.hi.all fun p => Nat.blt (Nat.div p 32) 24 && Nat.blt (Nat.mod p 32) 24) && (m.lo.all fun p => Nat.blt (Nat.div p 32) 24 && Nat.blt (Nat.mod p 32) 24)) &&
  m.crn.all fun c => Nat.blt (Nat.div c 1024) 24 && (Nat.blt (Nat.mod (Nat.div c 32) 32) 24 && Nat.blt (Nat.mod c 32) 24)
def zipAll {α β : Type} (p : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: l, y :: m => p x y && zipAll p l m
  | _, _ => false
def sub (a b : Nat) : Bool := Nat.beq (a &' b) a
/-- the ranges of `m` contain the ranges given by the six masks -/
def fitM (m : Bm) (a b c x y z : Nat) : Bool :=
  (sub m.a ((a |' b) |' c) && (sub m.b (b |' c) && sub m.c c)) && (sub m.x x && (sub m.y (x |' y) && sub m.z ((x |' y) |' z)))
def bare (m : Bm) : Bool := (m.hi.isEmpty && m.lo.isEmpty) && (m.ex.isEmpty && m.crn.isEmpty)
/-- hints: automorphism, case, one or two edges, 8 bits each, 32 bits per entry -/
def hn (H e : Nat) : Nat := Nat.mod (H >>' (32 *' e)) 4294967296
def by8 (t k : Nat) : Nat := Nat.mod (t >>' (8 *' k)) 256
def look (G : Gr) (t : Nat) (f : Au → Bm → Bool) : Bool :=
  match G.aut[by8 t 0]?, G.bms[by8 t 1]? with
  | some u, some m => f u m
  | _, _ => false

/-! ### The marked cases, D19 -/
variable (G : Gr)
/-- the common sides -/
def Gr.C : Nat := G.a.s &' G.b.s
def chk1 (e t : Nat) : Bool := look G t fun u m => Nat.beq (rg u.he (by8 t 2)) e && (fitM m (ext G.ext (by8 t 2)) 0 0 (1 <<' by8 t 2) 0 0 && (bare m && Nat.blt (by8 t 2) 66))
def chk2 (e f t : Nat) : Bool := bt (ext G.ext e) f || look G t fun u m =>
  (Nat.beq (rg u.he (by8 t 2)) e && Nat.beq (rg u.he (by8 t 3)) f) && ((Nat.blt (by8 t 2) 66 && Nat.blt (by8 t 3) 66) &&
    (fitM m (((u.sa &' u.sb) |' ext G.ext (by8 t 2)) |' ext G.ext (by8 t 3)) 0 0 ((1 <<' by8 t 2) |' (1 <<' by8 t 3)) 0 0 && bare m))
/-- `w` selects the first or the second assignment -/
def Gr.as (w : Bool) : Asg := bif w then G.a else G.b
def Au.s (u : Au) (w : Bool) : Nat := bif w then u.sa else u.sb
def Au.bd (u : Au) (w : Bool) : Nat := bif w then u.ba else u.bb
def chk3 (w : Bool) (mk : List Nat) (t : Nat) : Bool := look G t fun u m =>
  fitM m (u.s w) 0 0 0 0 0 && ((m.hi.isEmpty && (m.lo.isEmpty && m.ex.isEmpty)) && (!m.crn.isEmpty && (m.crn.map (mvc u.h)).isPerm mk))
def chk4 (w : Bool) (e t : Nat) : Bool := look G t fun u m =>
  (Nat.beq (rg u.he (by8 t 2)) e && Nat.blt (by8 t 2) 66) && (fitM m (u.s w) 0 0 0 0 (1 <<' by8 t 2) && bare m)
def chk5 (w : Bool) (o t : Nat) : Bool := look G t fun u m =>
  fitM m (u.s w) 0 (u.bd w) 0 0 0 && ((m.hi.isEmpty && (m.ex.isEmpty && m.crn.isEmpty)) && m.lo.all fun p => Nat.beq (mv u.h p) o)
def chk6 (w : Bool) (e t : Nat) : Bool := look G t fun u m =>
  (Nat.beq (rg u.he (by8 t 2)) e && Nat.blt (by8 t 2) 66) && (fitM m (u.s w) 0 (u.bd w) 0 (1 <<' by8 t 2) 0 && bare m)
def chk7 (w : Bool) (e t : Nat) : Bool := look G t fun u m =>
  (Nat.beq (rg u.he (by8 t 2)) e && Nat.blt (by8 t 2) 66) && (fitM m (u.s w) (u.sa &' u.sb) (u.bd w) 0 (1 <<' by8 t 2) 0 &&
    ((m.lo.isEmpty && m.crn.isEmpty) && (m.hi.all (fun p => (G.as w).ops.elem (mv u.h p)) &&
      (m.ex.isEmpty || (G.as w).ex.all fun g => m.ex.any fun g' => Nat.blt g' 66 && Nat.beq (rg u.he g') g))))

def ok1 : Bool := allB 66 fun e => !bt G.C e || chk1 G e (hn G.h1 e)
def ok2 : Bool := G.a.ex.all fun e => G.b.ex.all fun f => chk2 G e f (hn G.h2 ((66 *' e) +' f))
/-- cases for one assignment -/
def okA (w : Bool) : Bool :=
  (zipAll (chk3 G w) (G.as w).mks (G.as w).h3 && allB 66 fun e => !bt (G.as w).bd e || chk4 G w e (hn (G.as w).h4 e)) &&
  ((allB 66 fun e => !bt G.C e || (bt (G.as w).bd e || chk6 G w e (hn (G.as w).h6 e))) &&
   (G.single || (zipAll (fun e o => chk5 G w o (hn (G.as w).h5 e)) (G.as w).eR (G.as w).ops &&
    allB 66 fun e => !bt (G.as w).s e || (bt G.C e || (bt (G.as w).bd e || chk7 G w e (hn (G.as w).h7 e))))))

/-! ### Assignments, D17 -/
/-- codes of the sides and diagonals of the reference graph -/
def sB : List Nat := [4, 5, 36, 37, 70, 71, 102, 103, 272, 273, 304, 305, 338, 339, 370, 371, 404, 405, 436, 437, 470, 471, 502, 503]
def sO : List Nat := [8, 12, 16, 42, 46, 51, 73, 79, 81, 107, 109, 114, 138, 140, 149, 168, 174, 182, 201, 205, 212, 235, 239, 247, 278,
  308, 341, 375, 400, 434, 467, 497, 532, 566, 597, 631]
def dgs : List (Nat × Nat) := [(1, 133), (67, 199), (265, 529), (331, 595), (397, 661), (463, 727)]
/-- the set of these codes -/
def KP : Nat := nat_lit 0x80000000000000002000000080000000280000004000000012000000c2000000c880000034000000312000008c0000002c0800001300000043020000808800001022800040410000201420000428c0000282c80008443000011132
/-- corners of the 3-cycles at the vertex `u` -/
def cornersAt (A u : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) [] (fun y ih => bif adj A u y then
    Nat.rec (motive := fun _ => List Nat) ih (fun x jh =>
      bif adj A u x && adj A x y then (((1024 *' u) +' (32 *' x)) +' y) :: jh else jh) y else ih) 24
/-- the corners at `u` are the four marked ones and the two at the diagonal `u v`, whose third vertices are `p` and `q` -/
def cornOK (A u v p q : Nat) (m : List Nat) : Bool :=
  (cornersAt A u).isPerm (((1024 *' u) +' cp p v) :: ((1024 *' u) +' cp q v) :: m)
def quadOK (A E : Nat) (a : Asg) (k : Nat) : Bool :=
  match dgs[k]?, a.eR[k]?, a.dg[k]?, a.ops[k]?, a.mks[2 * k]?, a.mks[2 * k + 1]? with
  | some d, some e, some g, some o, some m1, some m2 =>
    (fun i p j q => Nat.blt e 66 && bif Nat.beq g 0 then
        Nat.beq (ecode E e) (cp i j) && (!adj A p q && (Nat.beq o (cp p q) && (cornOK A i j p q m1 && cornOK A j i p q m2)))
      else Nat.beq (ecode E e) (cp p q) && (!adj A i j && (Nat.beq o (cp i j) && (cornOK A p q i j m1 && cornOK A q p i j m2))))
      (f5 a.p (Nat.div d.1 32)) (f5 a.p (Nat.div d.2 32)) (f5 a.p (Nat.mod d.1 32)) (f5 a.p (Nat.mod d.2 32))
  | _, _, _, _, _, _ => false
def asgOK (A E : Nat) (a : Asg) : Bool :=
  ((allB 24 fun i => Nat.blt (f5 a.p i) 24 && Nat.beq (f5 a.q (f5 a.p i)) i) && allB 66 fun e => bt KP (cp (f5 a.q (ea E e)) (f5 a.q (eb E e)))) &&
  ((zipAll (fun c e => Nat.blt e 66 && (bt a.bd e && (bt a.s e && Nat.beq (ecode E e) (mv a.p c)))) sB a.eB &&
    zipAll (fun c e => Nat.blt e 66 && (bt a.s e && Nat.beq (ecode E e) (mv a.p c))) sO a.eO) && allB 6 (quadOK A E a))
/-- the list `ex` contains the edges which are not a side of `a` but a side of the other assignment -/
def exOK (a b : Asg) : Bool := allB 66 fun e => bt a.s e || (!bt b.s e || a.ex.elem e)
def grOK (bs : List Box) : Bool :=
  (((edgOK G.A G.E && extOK G.A G.E G.ext) && (G.aut.all (auOK G.E G.a G.b) && (asgOK G.A G.E G.a && asgOK G.A G.E G.b))) &&
   ((zipAll (bmOK G.E) bs G.bms && G.bms.all codOK) && ((exOK G.a G.b && exOK G.b G.a) && (!G.single || Nat.beq G.a.s G.b.s)))) &&
  ((ok1 G && ok2 G) && (okA G true && okA G false))
end
end P24.Ang
