import T24.Core
/-!
Lower bounds for whole classes of graphs of order 24 (weak duality over the vertex neighbourhoods).

A class is given by the numbers `n4`, `n7` of vertices of degree 4 and 7 and, for the open classes, the number `e` of adjacent
pairs of degree 7.  Labels refine the degree: flag 1 means "no neighbour of degree 7", flag 2 "some neighbour of degree 7".
For a vertex with label `a` and cyclic neighbour labels `t`, `Σ_i g a (t (i-1)) (t i) (t (i+1))` plus the terms of link distance 3
is its share of the score, corrected by edge potentials that cancel over the graph.
-/
set_option linter.unusedVariables false
namespace T24
noncomputable section

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:68 " &' " => Nat.land
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft

/-- certificate of one class -/
structure Cls where
  /-- numbers of vertices of degree 4 and 7, adjacent pairs of degree 7 -/
  n4 : Nat
  n7 : Nat
  e : Nat
  /-- forbidden reduction patterns: the graphs that have one are covered by the traversal -/
  M : Nat
  /-- number of labels, their degrees and flags (4 bits each) -/
  n : Nat
  dgs : Nat
  fls : Nat
  /-- price blocks: nonadjacent pairs with 0..3 common neighbours, then faces by the label of one vertex; `n * n` entries of 40 bits -/
  B : List Nat
  th : Nat
  /-- potentials (offset `2^38`, 40 bits) by the label pair of the edge, then by the labels of its two common neighbours -/
  pot : List Nat
  /-- label slopes, degree constants (48 bits) -/
  sl : Nat
  dl : Nat
  /-- multiplier of the number of adjacent pairs of degree 7: positive and negative part -/
  ep : Nat
  em : Nat

def sumN (n : Nat) (f : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i ih => ih +' f i) n
def nth (l : List Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih i => Nat.rec (motive := fun _ => Nat) a (fun j _ => ih j) i) l i
def l40 (x i : Nat) : Nat := (x >>' (i *' 40)) &' 1099511627775
def l48 (x i : Nat) : Nat := (x >>' (i *' 48)) &' 281474976710655
def nib4 (x i : Nat) : Nat := (x >>' (i <<' 2)) &' 15
/-- number of vertices of degree `d` in a graph of order 24 -/
def nd (n4 n7 d : Nat) : Nat := ifz (d -' 4) n4 (ifz (d -' 5) ((12 +' n7) -' (n4 *' 2)) (ifz (d -' 6) ((12 +' n4) -' (n7 *' 2)) n7))
/-- number of the pair of degrees, as in `pr` -/
def prd (d e : Nat) : Nat := (PT >>' ((((d &' 3) <<' 2) +' (e &' 3)) <<' 3)) &' 255
/-- 1 if `x = y` -/
def eqn (x y : Nat) : Nat := ifz (Nat.xor x y) 1 0

/-- the window `p b q` around a vertex with label `a` cannot occur, or shows a forbidden pattern; degrees `da dp db dq`, flags `fa fb` -/
def bad1 (M na da dp db dq fa fb : Nat) : Nat :=
  ifz na 1 (((eqn db 4 *' (eqn da 4 +' (eqn dp 4 +' eqn dq 4))) +' (eqn fa 1 *' eqn db 7)) +'
   ((eqn fb 1 *' (eqn da 7 +' (eqn dp 7 +' eqn dq 7))) +'
    (((eqn da 5 *' eqn db 5) *' has M (36 +' prd dp dq)) +'
     (((eqn da 7 *' eqn db 7) *' ((dp -' 5) +' (dq -' 5) |> fun x => ifz x 1 0)) *' has M (42 +' (eqn dp 4 +' eqn dq 4))))))
def pidx (n p q : Nat) : Nat := ifz (p -' q) ((p *' n) +' q) ((q *' n) +' p)
/-- potential of the edge `a b` with common neighbours `p q`, seen from `a`: added part minus subtracted part -/
def potP (c : Cls) (a b p q : Nat) : Nat := ifz (b -' a) (ifz (a -' b) 0 (l40 (nth c.pot ((b *' c.n) +' a)) (pidx c.n p q))) 274877906944
def potM (c : Cls) (a b p q : Nat) : Nat := ifz (b -' a) (ifz (a -' b) 0 274877906944) (l40 (nth c.pot ((a *' c.n) +' b)) (pidx c.n p q))
def ent (c : Cls) (t x y : Nat) : Nat := l40 (nth c.B t) ((x *' c.n) +' y)
/-- value of the window `p b q` at `a`, shifted by `2^44`; `s7 = 1` when `a` and `b` have degree 7 -/
def win2 (c : Cls) (a p b q m2 m0 s7 : Nat) : Nat :=
  ((17592186044416 +' (ent c (4 +' a) p b +' ent c (4 +' a) b q)) +' ((ent c m2 p q +' potP c a b p q) +' (s7 *' c.em)))
   -' (((ent c m0 p q +' ent c 0 a b) +' potM c a b p q) +' (s7 *' c.ep))
def win1 (c : Cls) (a p b q da dp db dq : Nat) : Nat :=
  ifz (bad1 c.M (nd c.n4 c.n7 db) da dp db dq (nib4 c.fls a) (nib4 c.fls b))
   (win2 c a p b q (ifz (da -' 4) 3 2) (ifz (da -' 4) 2 0) (eqn da 7 *' eqn db 7)) 1152921504606846976
def win (c : Cls) (a p b q : Nat) : Nat := win1 c a p b q (nib4 c.dgs a) (nib4 c.dgs p) (nib4 c.dgs b) (nib4 c.dgs q)
/-- all windows at `a`, 64 bits each: index `(p n + b) n + q`, and index `(p n + q) n + b` -/
def winA (c : Cls) (a : Nat) : Nat := sumN c.n (fun p => sumN c.n (fun b => sumN c.n (fun q => win c a p b q <<' ((((p *' c.n) +' b) *' c.n +' q) <<' 6))))
def winB (c : Cls) (a : Nat) : Nat := sumN c.n (fun p => sumN c.n (fun b => sumN c.n (fun q => win c a p b q <<' ((((p *' c.n) +' q) *' c.n +' b) <<' 6))))
/-- pairs at link distance 3, shifted by `2^44`: index `p n + q` -/
def farA (c : Cls) : Nat := sumN c.n (fun p => sumN c.n (fun q => ((17592186044416 +' (ent c 1 p q <<' 1)) -' (ent c 0 p q <<' 1)) <<' (((p *' c.n) +' q) <<' 6)))

/-! Enumeration of the cyclic words, starting at a smallest letter `s` (or at a neighbour of degree 7 for the labels with flag 2;
`lo` is the least letter used).  The last letter is treated in parallel lanes of 64 bits. -/

def lane (x i : Nat) : Nat := (x >>' (i <<' 6)) &' 18446744073709551615
/-- 1 in each of `n` lanes -/
def ones (n : Nat) : Nat := Nat.div ((1 <<' (n <<' 6)) -' 1) 18446744073709551615
/-- `n` lanes from lane `i n` on -/
def rowL (n x i : Nat) : Nat := (x >>' ((i *' n) <<' 6)) &' ((1 <<' (n <<' 6)) -' 1)
/-- all lanes of `x + acc` reach `T` (all sums are below `2^62`) -/
def okL (o x acc T : Nat) : Nat := ifz (Nat.xor ((x +' (o *' ((acc +' 4611686018427387904) -' T))) &' (o <<' 62)) (o <<' 62)) 1 0
/-- conjunction over the letters `lo ≤ i < n` -/
def allN (n lo : Nat) (f : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) 1 (fun i ih => ifz ih 0 (ifz (lo -' i) (f i) 1)) n
/-- skip words that already contain an impossible window -/
def cut (acc : Nat) (k : Nat → Nat) : Nat := ifz (acc >>' 60) (k acc) 1
def word5 (n o A B T s lo : Nat) : Nat :=
  allN n lo (fun t1 => allN n lo (fun t2 => cut (lane A (((s *' n) +' t1) *' n +' t2)) (fun acc => allN n lo (fun t3 =>
   cut (acc +' lane A (((t1 *' n) +' t2) *' n +' t3)) (fun acc =>
    okL o (rowL n A ((t2 *' n) +' t3) +' (rowL n B ((t3 *' n) +' s) +' rowL n A ((t1 *' n) +' s))) acc T)))))
def word6 (n o A B F T s lo : Nat) : Nat :=
  allN n lo (fun t1 => allN n lo (fun t2 => cut (lane A (((s *' n) +' t1) *' n +' t2)) (fun acc => allN n lo (fun t3 =>
   cut (acc +' (lane A (((t1 *' n) +' t2) *' n +' t3) +' lane F ((s *' n) +' t3))) (fun acc => allN n lo (fun t4 =>
    cut (acc +' (lane A (((t2 *' n) +' t3) *' n +' t4) +' lane F ((t1 *' n) +' t4))) (fun acc =>
     okL o (rowL n A ((t3 *' n) +' t4) +' (rowL n B ((t4 *' n) +' s) +' (rowL n A ((t1 *' n) +' s) +' rowL n F t2))) acc T)))))))
def word7 (n o A B F T s lo : Nat) : Nat :=
  allN n lo (fun t1 => allN n lo (fun t2 => cut (lane A (((s *' n) +' t1) *' n +' t2)) (fun acc => allN n lo (fun t3 =>
   cut (acc +' (lane A (((t1 *' n) +' t2) *' n +' t3) +' lane F ((s *' n) +' t3))) (fun acc => allN n lo (fun t4 =>
    cut (acc +' (lane A (((t2 *' n) +' t3) *' n +' t4) +' (lane F ((t1 *' n) +' t4) +' lane F ((s *' n) +' t4)))) (fun acc => allN n lo (fun t5 =>
     cut (acc +' (lane A (((t3 *' n) +' t4) *' n +' t5) +' (lane F ((t2 *' n) +' t5) +' lane F ((t1 *' n) +' t5)))) (fun acc =>
      okL o (rowL n A ((t4 *' n) +' t5) +' (rowL n B ((t5 *' n) +' s) +' (rowL n A ((t1 *' n) +' s) +' (rowL n F t2 +' rowL n F t3)))) acc T)))))))))
/-- neighbours of a vertex of degree 4; a word showing a forbidden deletion pattern is skipped -/
def word4a (M A T n s t1 t2 t3 x y : Nat) : Nat :=
  ifz (has M ((x *' 6) +' y) +' has M ((y *' 6) +' x))
   (ifz (T -' ((lane A (((s *' n) +' t1) *' n +' t2) +' lane A (((t1 *' n) +' t2) *' n +' t3)) +' (lane A (((t2 *' n) +' t3) *' n +' s) +' lane A (((t3 *' n) +' s) *' n +' t1)))) 1 0) 1
def word4 (c : Cls) (A T s : Nat) : Nat :=
  allN c.n s (fun t1 => allN c.n s (fun t2 => allN c.n s (fun t3 =>
   word4a c.M A T c.n s t1 t2 t3 (prd (nib4 c.dgs s) (nib4 c.dgs t2)) (prd (nib4 c.dgs t1) (nib4 c.dgs t3)))))
/-- threshold of label `a`: degree constant minus slope, with the shifts `2^44` of `k` terms -/
def thr (c : Cls) (a d k : Nat) : Nat := ((k *' 17592186044416) +' l48 c.dl (d -' 4)) -' l48 c.sl a
def starts (c : Cls) (a : Nat) (f : Nat → Nat → Nat) : Nat :=
  ifz (Nat.xor (nib4 c.fls a) 2) (allN c.n 0 (fun s => ifz (eqn (nib4 c.dgs s) 7) 1 (f s 0))) (allN c.n 0 (fun s => f s s))
def vert2 (c : Cls) (a d A B F : Nat) : Nat :=
  ifz (d -' 4) (allN c.n 0 (fun s => word4 c A (thr c a d 4) s))
   (ifz (d -' 5) (starts c a (fun s lo => word5 c.n (ones c.n) A B (thr c a d 5) s lo))
    (ifz (d -' 6) (starts c a (fun s lo => word6 c.n (ones c.n) A B F (thr c a d 9) s lo)) (starts c a (fun s lo => word7 c.n (ones c.n) A B F (thr c a d 14) s lo))))
def vert1 (c : Cls) (a d : Nat) : Nat := ifz (nd c.n4 c.n7 d) 1 (vert2 c a d (winA c a) (winB c a) (farA c))
/-- every neighbourhood of a vertex with label `a` costs at least the constant of its degree -/
def vert (c : Cls) (a : Nat) : Nat := vert1 c a (nib4 c.dgs a)

/-- number of vertices with label `i` when `k` vertices of degree 5 and `l` of degree 6 have flag 1 -/
def num (c : Cls) (k l i : Nat) : Nat :=
  (fun d v => sw (nib4 c.fls i) (nd c.n4 c.n7 d) v (nd c.n4 c.n7 d -' v) 0 0 0 0 0) (nib4 c.dgs i) (ifz (nib4 c.dgs i -' 5) k l)
/-- the bound for one distribution of the labels -/
def value (c : Cls) (N : Nat → Nat) : Nat :=
  ifz ((((c.th +' ((2 *' c.e) *' c.em)) +' sumN c.n (fun a => N a *' (ent c 0 a a +' l48 c.sl a))))
    -' ((sumN c.n (fun a => N a *' sumN c.n (fun b => N b *' ent c 0 a b)) +' ((2 *' c.e) *' c.ep)) +' sumN 4 (fun i => l48 c.dl i *' nd c.n4 c.n7 (4 +' i)))) 1 0
/-- number of labels with degree `d` and flag 1 -/
def flg (c : Cls) (d : Nat) : Nat := sumN c.n (fun i => eqn (nib4 c.dgs i) d *' eqn (nib4 c.fls i) 1)
def values (c : Cls) : Nat :=
  allN (Nat.succ (flg c 5 *' nd c.n4 c.n7 5)) 0 (fun k => allN (Nat.succ (flg c 6 *' nd c.n4 c.n7 6)) 0 (fun l => value c (num c k l)))
/-- all price blocks are symmetric -/
def symm (c : Cls) : Nat := allN (4 +' c.n) 0 (fun t => allN c.n 0 (fun x => allN c.n 0 (fun y => eqn (ent c t x y) (ent c t y x))))
/-- the complete check of one class; a class with fewer than four vertices of degree 7 and at most four of degree 4, except (4,3), has
the pattern set used by the traversal -/
def isOpen (n4 n7 : Nat) : Nat := ifz ((n7 -' 3) +' (n4 -' (6 -' n7))) 1 0
def clsOK (c : Cls) : Nat :=
  ifz (eqn c.M (isOpen c.n4 c.n7 *' cls c.n4 c.n7 c.e)) 0 (ifz (symm c) 0 (ifz (values c) 0 (allN c.n 0 (fun a => vert c a))))
def allOK (l : List Cls) : Bool := List.rec (motive := fun _ => Bool) true (fun c _ ih => Nat.rec (motive := fun _ => Bool) false (fun _ _ => ih) (clsOK c)) l
/-- some certificate of the list is for the class `(n4, n7)`, and for `e` if the class is open -/
def covers (n4 n7 e : Nat) (l : List Cls) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun c _ ih => ifz ((eqn c.n4 n4 *' eqn c.n7 n7) *' ifz (isOpen n4 n7) (eqn c.ep 0 *' eqn c.em 0) (eqn c.e e)) ih 1) l
/-- every class with at least two vertices of degree 7 is covered (`12 - 2 n4 + n7` vertices of degree 5, `12 + n4 - 2 n7` of degree 6) -/
def complete (l : List Cls) : Nat :=
  allN 25 0 (fun n4 => allN 25 2 (fun n7 => ifz (((2 *' n4) -' (12 +' n7)) +' ((2 *' n7) -' (12 +' n4)))
    (allN (ifz (isOpen n4 n7) 1 (ifz (n7 -' 2) 2 4)) 0 (fun e => covers n4 n7 e l)) 1))
end
end T24
