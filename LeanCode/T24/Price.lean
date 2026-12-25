import T24.Price.Grid
import T24.Price.Cells
import T24.Price.Facts
set_option Elab.async false
/-!
# The price tables of the 24-point proof are lower bounds

Every price table comes from positive semidefinite weights.  A table has labels `a` with degrees `d_a`, factors `k = 1..K` with rows
`(p_a, q_a)` and rows `z_a` (integers over `2^27`), angle weights `λ_a` and hinge weights `h_ab` (integers over `2^40`).  With
`DEN = 24 * 2^54`, `s_a = p_a + d_a q_a`, sums over the rows of the factor `k`,

* nonadjacent pair with `m` common neighbours: `Z^m_k(a,b) = Σ 24 z_a z_b + Σ (24 m q_a q_b - s_a s_b)`,
* adjacent pair: `Z^e_k(a,b) = Σ 24 z_a z_b + Σ (24 (p_a q_b + q_a p_b + 2 q_a q_b) - s_a s_b)`,
* vertex: `Z^d_k(a) = Σ 24 z_a^2 + Σ (24 (p_a^2 + d_a q_a^2) - s_a^2)`.

Prices are integers in units of `10^-9`.  With `f(t) = (2-2t)^(-1/2)` and Legendre polynomials `P_k` the claims are

* vertex: `V_a ≤ - Σ_k Z^d_k(a)/DEN - 2 π λ_a`,
* nonadjacent pair: `P_m(a,b) ≤ f(t) - 2 Σ_k Z^m_k(a,b)/DEN P_k(t)` for `t` in the interval `I_m`,
* face: `W(a_1,a_2,a_3) ≤ F(u)` on the domain `D`, where `u_i` is the product of the edge opposite to vertex `i`,
  `F(u) = Σ_i (f(u_i)/2 - Σ_k Z^e_k(a_j,a_k)/DEN P_k(u_i) + λ_{a_i} θ_i(u) - h_{a_j a_k} E_i(u))`,
  `θ_i = atan2(√Δ, u_i - u_j u_k)`, `E_i = H(u_i) (1 + u_i - u_j - u_k)/√Δ`, `Δ = 1 + 2 u_1 u_2 u_3 - u_1² - u_2² - u_3²`,
  and `D` = at most one product in `[.4112, .54)`, the others in `[.54, .811]`.

The checks use natural numbers only.  Signed numbers are residues modulo `MM = 2^2048`.
What is used from outside is listed in `PARTS.md`, facts P1 to P9.
-/
set_option linter.unusedVariables false
namespace T24.Price
noncomputable section

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:70 " %' " => Nat.mod
local infixl:70 " /' " => Nat.div
local infixl:68 " &' " => Nat.land
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft

/-! ### Basic operations -/

/-- `a` if `x = 0`, else `b` -/
def ifz {α : Type} (x : Nat) (a b : α) : α := Nat.rec (motive := fun _ => α) a (fun _ _ => b) x
/-- conjunction of 0/1 values -/
def an (a b : Nat) : Nat := ifz a 0 b
/-- 1 if `a ≤ b` -/
def le (a b : Nat) : Nat := ifz (a -' b) 1 0
/-- 1 if `a = b` -/
def eq (a b : Nat) : Nat := ifz (Nat.xor a b) 1 0
def nth (l : List Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih i => Nat.rec (motive := fun _ => Nat) a (fun j _ => ih j) i) l i
/-- `Σ f m * l_m` -/
def dotp (l : List Nat) (f : Nat → Nat) (m : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih m => (f m *' a) +' ih (Nat.succ m)) l m
def suml (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => a +' ih) l
/-- `n` copies of `x` at distance `w` bits (`n < 2^17`) -/
def rep (n x w : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
   (fun _ ih n => ifz n 0 ((fun h => (fun d => ifz (n &' 1) d ((d <<' w) +' x)) (h +' (h <<' (w *' (n >>' 1))))) (ih (n >>' 1)))) 17 n
/-- the `2^d` lanes of `y` (52 bits each) times `x`, at distance `w` bits -/
def spr (x w d y : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun y => y *' x)
   (fun d ih y => ifz y 0 (ih (y %' (1 <<' (52 <<' d))) +' (ih (y >>' (52 <<' d)) <<' (w <<' d)))) d y
/-- all bits of `t` are set in `x` -/
def has (x t : Nat) : Nat := eq (x &' t) t

/-! ### Signed numbers modulo `2^2048` -/

def MM : Nat := 1 <<' 2048
def M1 : Nat := MM -' 1
def mo (a : Nat) : Nat := a %' MM
def sb (a b : Nat) : Nat := (a +' (b *' M1)) %' MM
def mu (a b : Nat) : Nat := (a *' b) %' MM
/-- 1 if the residue stands for a number `≥ 0` -/
def ps (a : Nat) : Nat := ifz ((a %' MM) >>' 2047) 1 0

/-! ### Tables -/

/-- one factor: rows `(p_a.., q_a..)` and rows `z_a..`, 32 bits with offset `2^31` -/
structure Fa where
  pq : List Nat
  z : List Nat
/-- one face: labels `a ≤ b ≤ c`, price plus `16 * 10^9`, boxes of the four blocks -/
structure Fc where
  a : Nat
  b : Nat
  c : Nat
  w : Nat
  l0 : List Nat
  l1 : List Nat
  l2 : List Nat
  l3 : List Nat
/-- nonadjacent pair: labels, prices for `m = 0..3`, touching cells -/
structure Ne where
  a : Nat
  b : Nat
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  u0 : List Nat
  u1 : List Nat
  u2 : List Nat
  u3 : List Nat
/-- a price table: number of labels, degrees (4 bits), smallest angle weight, angle weights, hinge weights (48 bits at `a n + b`), factors,
one-variable bounds of the pairs, vertex prices (negated), nonadjacent pairs, faces -/
structure Tb where
  n : Nat
  deg : Nat
  lb : Nat
  lam : List Nat
  hin : Nat
  fac : List Fa
  y : List Nat
  v : List Nat
  non : List Ne
  fcs : List Fc

def dg (T : Tb) (a : Nat) : Nat := (T.deg >>' (a <<' 2)) &' 15
def hw (T : Tb) (a b : Nat) : Nat := (T.hin >>' (48 *' ((a *' T.n) +' b))) &' 281474976710655
/-- weights with 22 bits: angle rounded down, hinge rounded up -/
def lt (T : Tb) (a : Nat) : Nat := nth T.lam a >>' 18
def lbt (T : Tb) : Nat := T.lb >>' 18
def ht (T : Tb) (a b : Nat) : Nat := (hw T a b +' 262143) >>' 18
/-- `k` applied to the ordered pair -/
def ord (a b : Nat) (k : Nat → Nat → Nat) : Nat := ifz (a -' b) (k a b) (k b a)

/-! ### Gram numbers and polynomials -/

/-- entry of a row as a residue -/
def sg (r i : Nat) : Nat := ((r >>' (i <<' 5)) &' 4294967295) +' (MM -' 2147483648)
def rows (l : List Nat) (f : Nat → Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => (f a +' ih) %' MM) l
def zz (x : Fa) (a b : Nat) : Nat := rows x.z (fun r => sg r a *' sg r b)
def qq (n : Nat) (x : Fa) (a b : Nat) : Nat := rows x.pq (fun r => sg r (n +' a) *' sg r (n +' b))
def ss (n da db : Nat) (x : Fa) (a b : Nat) : Nat :=
  rows x.pq (fun r => mo (sg r a +' (da *' sg r (n +' a))) *' mo (sg r b +' (db *' sg r (n +' b))))
def pq2 (n : Nat) (x : Fa) (a b : Nat) : Nat := rows x.pq (fun r => mo (sg r a *' sg r (n +' b)) +' mo (sg r (n +' a) *' sg r b))
def pp (n da : Nat) (x : Fa) (a : Nat) : Nat := rows x.pq (fun r => mo (sg r a *' sg r a) +' (da *' mo (sg r (n +' a) *' sg r (n +' a))))
/-- `Z^m`, `Z^e`, `Z^d` of one factor -/
def zn (T : Tb) (m a b : Nat) (x : Fa) : Nat := sb (24 *' (zz x a b +' (m *' qq T.n x a b))) (ss T.n (dg T a) (dg T b) x a b)
def ze (T : Tb) (a b : Nat) (x : Fa) : Nat := sb (24 *' ((zz x a b +' pq2 T.n x a b) +' (2 *' qq T.n x a b))) (ss T.n (dg T a) (dg T b) x a b)
def zd (T : Tb) (a : Nat) (x : Fa) : Nat := sb (24 *' (zz x a a +' pp T.n (dg T a) x a)) (ss T.n (dg T a) (dg T a) x a a)
/-- `Σ_k f(factor k) * l_k` modulo `2^2048` -/
def fsum (fs : List Fa) (l : List Nat) (f : Fa → Nat) : Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
   (fun x _ ih l => List.rec (motive := fun _ => Nat) 0 (fun p l' _ => ((f x *' p) +' ih l') %' MM) l) fs l
/-- coefficients `C_m` of `- 2^14 Σ_k Z_k P_k(t)`, 104 bits with offset `2^95`, `m = 0..14` -/
def OFC : Nat := rep 15 (1 <<' 95) 104
def polE (T : Tb) (a b : Nat) : Nat := (OFC +' fsum T.fac PBN (ze T a b)) %' MM
def polN (T : Tb) (m a b : Nat) : Nat := (OFC +' fsum T.fac PBN (zn T m a b)) %' MM
def dig (C m : Nat) : Nat := (C >>' (104 *' m)) &' 20282409603651670423947251286015

/-! ### Taylor expansion of a polynomial

`tay C X fb bb kd` contains the numbers `Σ_k C_k binom(k,j) X^(k-j) 2^(fb (14-k))` for `j < kd`, each with offset `2^(bb-1)`, in lanes of `bb`
bits: this is the Horner scheme at the point `X + 2^bb`. -/
def tay (C X fb bb kd : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat) 0
    (fun i ih => ((ih *' ((X +' (1 <<' bb)) %' (1 <<' (bb *' kd)))) +'
       ((dig C (14 -' i) <<' (fb *' i)) +' ((1 <<' (bb *' kd)) -' (1 <<' (95 +' (fb *' i)))))) %' (1 <<' (bb *' kd))) 15 +'
   rep kd (1 <<' (bb -' 1)) bb) %' (1 <<' (bb *' kd))
/-- lane `j`, shifted down by `s` bits, offset `2^(bb-1-s)` -/
def tl (R bb j s : Nat) : Nat := ((R >>' (bb *' j)) &' ((1 <<' bb) -' 1)) >>' s
/-- the same as a residue -/
def tr (R bb j s : Nat) : Nat := tl R bb j s +' (MM -' (1 <<' ((bb -' 1) -' s)))
/-- absolute value -/
def ta (R bb j s : Nat) : Nat := (fun x o => (x -' o) +' (o -' x)) (tl R bb j s) (1 <<' ((bb -' 1) -' s))

/-! ### One-variable bounds of the adjacent pairs

`Y` has 59 lanes (nodes) of 52 bits: `Y_n + 2^46`.  For the polynomial part `y(t) = f(t)/2 - Σ Z^e_k/DEN P_k(t)` the check says: on every
interval between neighbouring nodes `s, s+1`, for `n = s` and `n = s + 1`,
`y(t_n) - Y_n/2^44 + λ ν_s h_s²/8 - (h_s²/8) sup y'' ≥ 0`, the supremum being bounded by the Bernstein coefficients. Everything is
multiplied by 3 and by `2^151`. -/
def SP : Nat := 2496
def JN : Nat := rep 59 1 SP
def PSUM : Nat := suml POWL
def VBSUM : Nat := suml VBL
def KY (c : Nat) : Nat :=
  ((rep (c *' 13) 1 192 <<' 191) +' (VBSUM <<' 95)) -' ((rep c BIN SP <<' 170) +' (rep (c *' 13) 1 192 <<' 99))
def yG (C Y : Nat) : Nat :=
  ((FV +' dotp POWL (dig C) 0) +' (JN *' ((3 <<' 153) +' (1 <<' 170)))) -'
   ((PSUM <<' 95) +' ((JN <<' 99) +' (spr 1 SP 6 Y *' (3 <<' 107))))
def yC2 (l G B : Nat) : Nat :=
  an (has G (JN <<' 170))
   (an (has ((((G +' (l *' NUH)) -' FC) *' BIN +' KY 59) -' B) (rep 767 1 192 <<' 191))
     (has (((((G >>' SP) +' (l *' NUH)) -' FC) *' BIN +' KY 58) -' B) (rep 754 1 192 <<' 191)))
def yC1 (l C Y : Nat) : Nat := yC2 l (yG C Y) (dotp VBL (fun m => dig C (m +' 2)) 0)
/-- index of the pair `a ≤ b` -/
def pix (n a b : Nat) : Nat := ((a *' (((2 *' n) -' a) -' 1)) >>' 1) +' b
def yv (T : Tb) (a b : Nat) : Nat := nth T.y (pix T.n a b)
def yOK (T : Tb) (a b : Nat) : Nat := yC1 (lbt T) (polE T a b) (yv T a b)

/-! ### Faces: the node grid

Block 0 has 35 × 35 × 35 nodes in `[.57, .811]`, block 1 has 22 × 37 × 37 nodes, the first coordinate in `[.4112, .57]`, the others in
`[.54, .811]`.  Lanes have 52 bits; the first coordinate is the most significant one. -/
def n1 (b : Nat) : Nat := ifz b 35 22
def n2 (b : Nat) : Nat := ifz b 35 37
def w3 (b : Nat) : Nat := 52 *' n2 b
def w23 (b : Nat) : Nat := w3 b *' n2 b
def J3 (b : Nat) : Nat := rep (n2 b) 1 52
def J23 (b : Nat) : Nat := rep (n2 b *' n2 b) 1 52
def JJ (b : Nat) : Nat := rep (n1 b *' (n2 b *' n2 b)) 1 52
def TP (b : Nat) : Nat := JJ b <<' 51
/-- node tables: area sum (axis 0), angles (axis 1..3), hinge terms (axis 1..3) -/
def TH (b ax : Nat) : Nat := ifz b (nth [G0A, G01, G02, G03] ax) (nth [G1A, G11, G12, G13] ax)
def TE (b ax : Nat) : Nat := ifz b (nth [0, H01, H02, H03] ax) (nth [0, H11, H12, H13] ax)
/-- strong nodes and weak nodes of a one-variable vector -/
def yS (b y : Nat) : Nat := (fun s => ifz b (s >>' 104) s) (y %' (1 <<' 1924))
def yW (b y : Nat) : Nat := ifz b (yS 0 y) (y >>' 1924)
def yax (b ax y : Nat) : Nat :=
  ifz (ax -' 1) (spr (J23 b) (w23 b) 6 (yW b y))
   (ifz (ax -' 2) (rep (n1 b) (spr (J3 b) (w3 b) 6 (yS b y)) (w23 b)) (rep (n1 b *' n2 b) (yS b y) (w3 b)))
/-- contribution of the pair `a ≤ b` opposite to vertex `ax`, offset `2^47` -/
def pax (T : Tb) (b ax p q : Nat) : Nat := (yax b ax (yv T p q) +' (JJ b <<' 46)) -' (ht T p q *' TE b ax)
/-- contribution of the label at vertex `ax` -/
def lax (T : Tb) (b ax a : Nat) : Nat := (lt T a -' lbt T) *' TH b ax
def cst (T : Tb) (a1 a2 a3 w : Nat) : Nat :=
  (2533274790395904 +' (((ht T a2 a3 +' ht T a3 a1) +' ht T a1 a2) <<' 22)) -' ((((w <<' 44) +' 999999999) /' 1000000000) +' 422212477648896)
/-- lane sums of the block `b` with labels `a1 a2 a3`: bit 51 is set where the node bound is at least the price -/
def gsum (T : Tb) (b a1 a2 a3 w : Nat) : Nat :=
  (((ord a2 a3 (pax T b 1) +' ord a3 a1 (pax T b 2)) +' (ord a1 a2 (pax T b 3) +' (lbt T *' TH b 0))) +'
   ((lax T b 1 a1 +' lax T b 2 a2) +' (lax T b 3 a3 +' (JJ b *' cst T a1 a2 a3 w))))
/-- lanes where the node bound fails -/
def fail (T : Tb) (b a1 a2 a3 w : Nat) : Nat := Nat.xor (gsum T b a1 a2 a3 w &' TP b) (TP b)

/-! ### Faces: boxes around the local minima

A box is one number: 8 bits each for the first exempted node and the number of exempted nodes on the three axes, 8 bits for the block, 8
bits each for three flags (1: the minimum is at the lower end of the axis, 2: at the upper end), 16 bits for the number of the fact; from
bit 128 on, 48 bits each: `x_1 x_2 x_3` (`2^30`), `τ` (`2^44`), `σ_1 σ_2 σ_3` (`2^44`), `φ_1 φ_2 φ_3` (`2^40`). -/
def b8 (x i : Nat) : Nat := (x >>' (i <<' 3)) &' 255
def b48 (x i : Nat) : Nat := (x >>' (128 +' (48 *' i))) &' 281474976710655
def mask (b x : Nat) : Nat :=
  (rep (b8 x 1) (rep (b8 x 3) (rep (b8 x 5) (1 <<' 51) 52 <<' (52 *' b8 x 4)) (w3 b) <<' (w3 b *' b8 x 2)) (w23 b)) <<' (w23 b *' b8 x 0)
/-- node coordinate (`2^30`) -/
def nx (i : Nat) : Nat := (NX >>' (i <<' 5)) &' 4294967295
/-- first node and last node index of an axis -/
def of0 (b ax : Nat) : Nat := ifz b 2 (ifz ax 37 0)
def cnt (b ax : Nat) : Nat := ifz ax (n1 b) (n2 b)
def lo (b ax a : Nat) : Nat := nx (of0 b ax +' (a -' 1))
def hi (b ax a c : Nat) : Nat := (fun l => nx (of0 b ax +' (l -' (l -' (a +' c))))) (cnt b ax -' 1)
def max' (a b : Nat) : Nat := (a -' b) +' b

/-- angle: `0 ≤ √Δ cos φ - w sin φ - 2^-41`, so `φ/2^40 ≤ θ`; Taylor polynomials of degree 24 and 25 -/
def horn (l : List Nat) (z : Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun c _ ih => sb c (mu z ih)) l
def angOK (Dt w f : Nat) : Nat :=
  ps (sb (mu (Dt *' 25) (horn COSL (f *' f)) <<' 40) (((mu w (mu f (horn SINL (f *' f)))) <<' 74) +' (15511210043330985984000000 <<' 1093)))

/-- derivative of the function in direction `i`, times `3 * 2^322` -/
def grd (s q1 t t3 l rq ni n w : Nat) : Nat :=
  sb ((((3 *' ((s *' s) *' s)) +' (mo q1 <<' 73)) <<' 189) +' ((3 *' mu t (sb rq (l <<' 104))) <<' 134))
     (3 *' ((mu ni t <<' 148) +' mu n (mu w t3)))
def grOK (f g r x l h : Nat) : Nat :=
  ifz f (an (ps (g +' (1 <<' 297))) (ps (sb (1 <<' 297) g))) (ifz (f -' 1) (an (ps g) (eq x l)) (an (ps (sb 0 g)) (eq x h)))
/-- share of a one-sided axis in the quadratic form -/
def one (f g r : Nat) : Nat := ifz f 0 (((ifz (f -' 1) (g %' MM) (sb 0 g)) <<' 179) /' r)
/-- one-variable remainder: twice (cubic coefficient times `r` plus the higher coefficients), times `2^470` -/
def tail (R r : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i ih => (((ih *' r) >>' 30) +' ta R 640 (14 -' i) (431 -' (30 *' (14 -' i)))) +' 2) 11
def ab (x : Nat) : Nat := ifz (ps x) (sb 0 x) (x %' MM)
def lossY (s R r : Nat) : Nat :=
  (((ab ((15 *' ((((s *' s) *' s) *' (s *' s)) *' (s *' s))) +' (tr R 640 3 341 <<' 250)) *' r) <<' 130) +' ((tail R r *' (r *' r)) <<' 350)) <<' 1
/-- diagonal entry of the lower bound of the second derivative, times `3 * 2^470` -/
def dia (s q2 t t3 t5 l rho w q lx x h e0 e1 e2 ni n ex ls rs : Nat) : Nat :=
  sb (((((9 *' (((s *' s) *' s) *' (s *' s))) <<' 249) +' (mo q2 <<' 411)) +' ((3 *' ((mu t3 (mu rho (mu w q))) +' ((mu (mu x t) (mu (rho *' rho) q)) <<' 75))) <<' 134)) +' ex)
     ((((3 *' ((mu (l *' w) t3 <<' 104) +' (((t *' rho) *' lx) <<' 178))) <<' 134) +'
       (3 *' ((mu (mu h (mu e2 e0 +' (e1 <<' 31))) t <<' 296) +' ((mu (mu ni w) t3 <<' 149) +' ((mu n t3 <<' 208) +' (3 *' mu (mu n (mu w w)) t5)))))) +'
      ((ls +' (rs <<' 396)) +' (1 <<' 462)))
/-- off-diagonal entry -/
def ofd (t t3 t5 li lj lk wi wj xk hi hj ei ej ni nj n : Nat) : Nat :=
  sb (((3 *' mu t3 (sb (lk *' (1152921504606846976 -' (xk *' xk))) ((lj *' wi) +' (li *' wj)))) <<' 238) +'
      ((3 *' ((mu ((hi *' ei) +' (hj *' ej)) t <<' 326) +' ((mu n (t3 *' xk)) <<' 178)))))
     (3 *' ((mu ((mu ni wj) +' (mu nj wi)) t3 <<' 148) +' (3 *' mu (mu n (mu wi wj)) t5)))
/-- positive definite -/
def pd (a b c d e f : Nat) : Nat :=
  an (ps (sb a 1)) (an (ps (sb (mu a d) ((mu b b) +' 1)))
    (ps (sb ((mu a (mu d f)) +' ((mu b (mu c e)) <<' 1)) (((mu a (mu e e)) +' (mu d (mu c c))) +' ((mu f (mu b b)) +' 1)))))

def ent (B i : Nat) : Nat := (B >>' (72 *' i)) &' 4722366482869645213695
def bsum (B i j k : Nat) : Nat := (ent B i +' ent B j) +' ent B k
/-- last stage: gradient, second derivative, value -/
def bx5 (F B w x1 x2 x3 t t3 t5 s1 s2 s3 g1 g2 g3 f1 f2 f3 r1 r2 r3 l1 l2 l3 h1 h2 h3 R1 R2 R3 W1 W2 W3 q1 q2 q3 rh1 rh2 rh3 E1 E2 E3
    e1 e2 e3 N1 N2 N3 N L1 L2 L3 U1 U2 U3 ph : Nat) : Nat :=
  an (an (grOK f1 g1 r1 x1 L1 U1) (an (grOK f2 g2 r2 x2 L2 U2) (grOK f3 g3 r3 x3 L3 U3)))
  (an (pd
     (dia s1 (tr R1 640 2 371) t t3 t5 l1 rh1 W1 q1 ((l2 *' x2) +' (l3 *' x3)) x1 h1 e1 (tr E1 640 1 410) (tr E1 640 2 379) N1 N (one f1 g1 r1)
       (lossY s1 R1 r1) ((r1 *' bsum B 0 1 2) +' ((r2 *' bsum B 1 3 4) +' (r3 *' bsum B 2 4 5))))
     (ofd t t3 t5 l1 l2 l3 W1 W2 x3 h1 h2 (tr E1 640 1 410) (tr E2 640 1 410) N1 N2 N)
     (ofd t t3 t5 l1 l3 l2 W1 W3 x2 h1 h3 (tr E1 640 1 410) (tr E3 640 1 410) N1 N3 N)
     (dia s2 (tr R2 640 2 371) t t3 t5 l2 rh2 W2 q2 ((l1 *' x1) +' (l3 *' x3)) x2 h2 e2 (tr E2 640 1 410) (tr E2 640 2 379) N2 N (one f2 g2 r2)
       (lossY s2 R2 r2) ((r1 *' bsum B 1 3 4) +' ((r2 *' bsum B 3 6 7) +' (r3 *' bsum B 4 7 8))))
     (ofd t t3 t5 l2 l3 l1 W2 W3 x1 h2 h3 (tr E2 640 1 410) (tr E3 640 1 410) N2 N3 N)
     (dia s3 (tr R3 640 2 371) t t3 t5 l3 rh3 W3 q3 ((l1 *' x1) +' (l2 *' x2)) x3 h3 e3 (tr E3 640 1 410) (tr E3 640 2 379) N3 N (one f3 g3 r3)
       (lossY s3 R3 r3) ((r1 *' bsum B 2 4 5) +' ((r2 *' bsum B 4 7 8) +' (r3 *' bsum B 5 8 9)))))
   (ps (sb ((((3 *' ((s1 +' s2) +' s3)) <<' 129) +' ((((tr R1 640 0 431) +' (tr R2 640 0 431)) +' (tr R3 640 0 431)) <<' 114)) +'
            (((3 *' ph) <<' 94) +' (48 <<' 174)))
       (((3 *' mu N t) +' (((ifz f1 r1 0) +' ((ifz f2 r2 0) +' (ifz f3 r3 0))) *' (33 <<' 114))) +'
         (((((3 *' w) <<' 174) +' 999999999) /' 1000000000) +' (1 <<' 138))))))
/-- direction derivatives of the numerator of the hinge term -/
def nd (h e E o : Nat) : Nat := sb (mu h (mu (tr E 640 1 410) e +' (tr E 640 0 440 <<' 30))) (o <<' 30)
def bx4 (F B w x1 x2 x3 t s1 s2 s3 f1 f2 f3 r1 r2 r3 l1 l2 l3 h1 h2 h3 R1 R2 R3 W1 W2 W3 q1 q2 q3 rh1 rh2 rh3 E1 E2 E3
    e1 e2 e3 N1 N2 N3 N L1 L2 L3 U1 U2 U3 ph : Nat) : Nat :=
  bx5 F B w x1 x2 x3 t ((t *' t) *' t) (((t *' t) *' t) *' (t *' t)) s1 s2 s3
   (grd s1 (tr R1 640 1 401) t ((t *' t) *' t) l1 (mu rh1 q1) N1 N W1) (grd s2 (tr R2 640 1 401) t ((t *' t) *' t) l2 (mu rh2 q2) N2 N W2)
   (grd s3 (tr R3 640 1 401) t ((t *' t) *' t) l3 (mu rh3 q3) N3 N W3) f1 f2 f3 r1 r2 r3 l1 l2 l3 h1 h2 h3 R1 R2 R3 W1 W2 W3 q1 q2 q3 rh1 rh2 rh3
   E1 E2 E3 e1 e2 e3 N1 N2 N3 N L1 L2 L3 U1 U2 U3 ph
def rh (x : Nat) : Nat := (1 <<' 104) /' (1152921504606846976 -' (x *' x))
def sgOK (s x : Nat) : Nat :=
  (fun y => an (le ((s *' s) *' y) (1 <<' 118)) (le (Nat.succ (1 <<' 118)) ((Nat.succ s *' Nat.succ s) *' y))) (2147483648 -' (2 *' x))
def bx3 (F B w x1 x2 x3 t s1 s2 s3 p1 p2 p3 f1 f2 f3 l1 l2 l3 h1 h2 h3 R1 R2 R3 W1 W2 W3 E1 E2 E3 e1 e2 e3 L1 L2 L3 U1 U2 U3 D : Nat) : Nat :=
  an (an (le ((t *' t) *' D) (1 <<' 178)) (le (Nat.succ (1 <<' 178)) ((Nat.succ t *' Nat.succ t) *' D)))
  (an (an (sgOK s1 x1) (an (sgOK s2 x2) (sgOK s3 x3)))
  (an (an (angOK (D *' t) W1 p1) (an (angOK (D *' t) W2 p2) (angOK (D *' t) W3 p3)))
  (an (an (an (le L1 x1) (le x1 U1)) (an (an (le L2 x2) (le x2 U2)) (an (le L3 x3) (le x3 U3))))
  ((fun a1 a2 a3 => bx4 F B w x1 x2 x3 t s1 s2 s3 f1 f2 f3 (max' (x1 -' L1) (U1 -' x1)) (max' (x2 -' L2) (U2 -' x2)) (max' (x3 -' L3) (U3 -' x3))
     l1 l2 l3 h1 h2 h3 R1 R2 R3 W1 W2 W3 (mo ((l2 *' W3) +' (l3 *' W2))) (mo ((l1 *' W3) +' (l3 *' W1))) (mo ((l1 *' W2) +' (l2 *' W1)))
     (rh x1) (rh x2) (rh x3) E1 E2 E3 e1 e2 e3 (nd h1 e1 E1 (a2 +' a3)) (nd h2 e2 E2 (a1 +' a3)) (nd h3 e3 E3 (a1 +' a2))
     (mo (((mu a1 e1) +' (mu a2 e2)) +' (mu a3 e3))) L1 L2 L3 U1 U2 U3 ((l1 *' p1) +' ((l2 *' p2) +' (l3 *' p3))))
    (mu h1 (tr E1 640 0 440)) (mu h2 (tr E2 640 0 440)) (mu h3 (tr E3 640 0 440))))))
def bx2 (F B w x1 x2 x3 t s1 s2 s3 p1 p2 p3 f1 f2 f3 l1 l2 l3 h1 h2 h3 C1 C2 C3 L1 L2 L3 U1 U2 U3 : Nat) : Nat :=
  bx3 F B w x1 x2 x3 t s1 s2 s3 p1 p2 p3 f1 f2 f3 l1 l2 l3 h1 h2 h3 (tay C1 x1 30 640 15) (tay C2 x2 30 640 15) (tay C3 x3 30 640 15)
   (sb (x1 <<' 30) (x2 *' x3)) (sb (x2 <<' 30) (x3 *' x1)) (sb (x3 <<' 30) (x1 *' x2)) (tay HC x1 30 640 3) (tay HC x2 30 640 3) (tay HC x3 30 640 3)
   (sb (1073741824 +' x1) (x2 +' x3)) (sb (1073741824 +' x2) (x1 +' x3)) (sb (1073741824 +' x3) (x1 +' x2)) L1 L2 L3 U1 U2 U3
   (((1 <<' 90) +' (2 *' (x1 *' (x2 *' x3)))) -' (((x1 *' x1) +' ((x2 *' x2) +' (x3 *' x3))) <<' 30))
/-- weighted third derivative bounds of the fact `F` -/
def fsm (lb l1 l2 l3 h1 h2 h3 F : Nat) : Nat :=
  (fun g => (((lb *' g 0) +' ((l1 -' lb) *' g 1)) +' (((l2 -' lb) *' g 2) +' ((l3 -' lb) *' g 3))) +' ((h1 *' g 4) +' ((h2 *' g 5) +' (h3 *' g 6))))
   (fun i => (F >>' (64 +' (720 *' i))) &' ((1 <<' 720) -' 1))
def bx1 (T : Tb) (b a1 a2 a3 w x F : Nat) : Nat :=
  an (eq (F &' 18446744073709551615) (x &' 72057594037927935)) (an (eq (b8 x 6) b)
   (bx2 F (fsm T.lb (nth T.lam a1) (nth T.lam a2) (nth T.lam a3) (hw T a2 a3) (hw T a3 a1) (hw T a1 a2) F) w (b48 x 0) (b48 x 1) (b48 x 2) (b48 x 3)
    (b48 x 4) (b48 x 5) (b48 x 6) (b48 x 7) (b48 x 8) (b48 x 9) (b8 x 7) (b8 x 8) (b8 x 9) (nth T.lam a1) (nth T.lam a2) (nth T.lam a3)
    (hw T a2 a3) (hw T a3 a1) (hw T a1 a2) (ord a2 a3 (polE T)) (ord a3 a1 (polE T)) (ord a1 a2 (polE T))
    (lo b 0 (b8 x 0)) (lo b 1 (b8 x 2)) (lo b 2 (b8 x 4)) (hi b 0 (b8 x 0) (b8 x 1)) (hi b 1 (b8 x 2) (b8 x 3)) (hi b 2 (b8 x 4) (b8 x 5))))
/-- all boxes are good and cover the failing nodes `F` -/
def bxs (T : Tb) (b a1 a2 a3 w : Nat) (l : List Nat) (F : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun F => ifz F 1 0)
   (fun x _ ih F => an (bx1 T b a1 a2 a3 w x (nth FACTS ((x >>' 80) &' 65535))) (ih (F -' (F &' mask b x)))) l F
def blk (T : Tb) (b a1 a2 a3 w : Nat) (l : List Nat) : Nat := bxs T b a1 a2 a3 w l (fail T b a1 a2 a3 w)
/-- the face; the block with weak coordinate at a repeated label is the mirror image of an earlier one -/
def fcOK (T : Tb) (f : Fc) : Nat :=
  Fc.rec (motive := fun _ => Nat) (fun a b c w l0 l1 l2 l3 =>
    an (blk T 0 a b c w l0) (an (blk T 1 a b c w l1) (an (ifz (Nat.xor a b) 1 (blk T 1 b c a w l2)) (ifz (Nat.xor b c) 1 (blk T 1 c a b w l3))))) f

/-! ### Nonadjacent pairs

In the chord `r = √(2-2t)` the claim is `q(r) = DEN - r P DEN - 2 r Σ Z_k P_k(1 - r²/2) ≥ 0`.  The range of `r` is cut into 49 cells; `NBL` and
`NDL` contain the Bernstein coefficients (degree 29 and 27) of `r P_k(1 - r²/2)` and of its second derivative on the cells.  On every cell the
coefficients of `q` are nonnegative, or those of `q''` are and a tangent of `q` is nonnegative at both ends of the cell. -/
def zo (z : Nat) : Nat := (z +' (1 <<' 60)) %' MM
def J1470 : Nat := rep 1470 1 128
/-- `Σ_k Z_k L_k` with offsets, `L` = `NBL` or `NDL` -/
def nsum (T : Tb) (a b : Nat) (L : List Nat) : Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0)
   (fun x _ ih l => List.rec (motive := fun _ => Nat) 0 (fun p l' _ => (zo (zn T 0 a b x) *' p) +' ih l') l) T.fac L
def takes (fs : List Fa) (L : List Nat) : Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun _ => 0) (fun _ _ ih l => List.rec (motive := fun _ => Nat) 0 (fun p l' _ => p +' ih l') l) fs L
def hd (L : List Nat) : Nat := nth L 0
/-- coefficient of the multiplicity: only the first factor has rows `(p,q)` -/
def zq (T : Tb) (a b : Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun x _ _ => (24 *' qq T.n x a b) %' MM) T.fac
def noPQ (T : Tb) : Nat :=
  List.rec (motive := fun _ => Nat) 1 (fun _ l _ => List.rec (motive := fun _ => Nat) 1
    (fun x _ ih => an (List.rec (motive := fun _ => Nat) 1 (fun _ _ _ => 0) x.pq) ih) l) T.fac
def zsum (T : Tb) (m a b : Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun x _ ih => (zn T m a b x +' ih) %' MM) T.fac
/-- lanes of `c0 - 2 Σ Z_k L_k + 2^126`; `o` is the offset of the table `L` -/
def lanes (T : Tb) (m a b o c0 : Nat) (L : List Nat) : Nat :=
  ((J1470 *' mo ((c0 +' (1 <<' 126)) +' (zsum T m a b <<' (o +' 1)))) +' ((takes T.fac L +' (m *' hd L)) <<' 61)) -'
   ((nsum T a b L +' (m *' (zo (zq T a b) *' hd L))) <<' 1)
def DEN : Nat := 432345564227567616
def pr9 (p : Nat) : Nat := ((p *' DEN) +' 999999999) /' 1000000000
def xB (T : Tb) (m a b p : Nat) : Nat := lanes T m a b 52 ((DEN <<' 50) -' (1 <<' 64)) NBL -' (pr9 p *' NR)
def xD (T : Tb) (m a b : Nat) : Nat := lanes T m a b 57 (MM -' (1 <<' 64)) NDL
/-- cells of the interval of `m`: first cell and number -/
def cl (m : Nat) : Nat := nth CLO m
def cn (m : Nat) : Nat := nth CNU m
def ce (i : Nat) : Nat := (CE >>' (48 *' i)) &' 281474976710655
def tan2 (P r q0 q1 l h : Nat) : Nat :=
  an (ps (sb ((q0 <<' 80) +' mu q1 (sb l r)) (1 <<' 206))) (ps (sb ((q0 <<' 80) +' mu q1 (sb h r)) (1 <<' 206)))
def tan1 (P r c0 c1 l h : Nat) : Nat :=
  (fun a => tan2 P r (sb (DEN <<' 114) (mu r a)) (sb 0 ((a <<' 80) +' (2 *' mu (r *' r) c1))) l h) (sb (P <<' 74) (2 *' c0))
def tanOK (C P r l h : Nat) : Nat :=
  (fun R => tan1 P r (tr R 1400 0 1074) (tr R 1400 1 993) l h) (tay C (((1 <<' 81) +' (1 <<' 2800)) -' (r *' r)) 81 1400 2)
def J28 : Nat := rep 28 (1 <<' 126) 128
def J30 : Nat := rep 30 (1 <<' 126) 128
def nus (T : Tb) (m a b p : Nat) (u : List Nat) (F : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun F => ifz F 1 0)
   (fun x _ ih F => (fun c => an (has (xD T m a b >>' (3840 *' c)) J28)
      (an (tanOK (polN T m a b) (pr9 p) (x >>' 8) (ce c) (ce (Nat.succ c))) (ih (F -' (F &' (J30 <<' (3840 *' c))))))) (x &' 255)) u F
def neg1 (T : Tb) (m a b p : Nat) (u : List Nat) : Nat :=
  nus T m a b p u ((fun t => Nat.xor (xB T m a b p &' t) t) (rep (30 *' cn m) (1 <<' 126) 128 <<' (3840 *' cl m)))
def neOK (T : Tb) (e : Ne) : Nat :=
  Ne.rec (motive := fun _ => Nat) (fun a b p0 p1 p2 p3 u0 u1 u2 u3 =>
    an (neg1 T 0 a b p0 u0) (an (neg1 T 1 a b p1 u1) (an (neg1 T 2 a b p2 u2) (neg1 T 3 a b p3 u3)))) e

/-! ### Vertices, tables -/

/-- `v` is the negated price -/
def vxOK (T : Tb) (a v : Nat) : Nat :=
  ps (sb (v *' (DEN *' (1000000000000000 <<' 40)))
    ((1000000000 *' ((6283185307179588 *' nth T.lam a) *' DEN)) +' mu (List.rec (motive := fun _ => Nat) 0 (fun x _ ih => (zd T a x +' ih) %' MM) T.fac) (1000000000000000000000000 <<' 40)))
def all {α : Type} (l : List α) (f : α → Nat) : Nat := List.rec (motive := fun _ => Nat) 1 (fun a _ ih => an (f a) ih) l
def alli (l : List Nat) (f : Nat → Nat → Nat) (i : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 1) (fun a _ ih i => an (f i a) (ih (Nat.succ i))) l i
/-- nonadjacent pairs, vertices, one-variable bounds (the pairs are listed in `non`) -/
def pairsOK (T : Tb) : Nat :=
  an (noPQ T) (an (all T.lam (fun l => le T.lb l)) (an (alli T.v (vxOK T) 0)
   (all T.non (fun e => an (neOK T e) (Ne.rec (motive := fun _ => Nat) (fun a b _ _ _ _ _ _ _ _ => yOK T a b) e)))))
def facesOK (T : Tb) : Nat := all T.fcs (fcOK T)
/-- the lists are complete: all pairs `a ≤ b < n`, all vertices, all triples `a ≤ b ≤ c < n` with at most one label of degree 4 -/
def pairsL (n : Nat) (f : Nat → Nat → List Nat → List Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) [] (fun i ih => Nat.rec (motive := fun _ => List Nat) ih
    (fun j jh => (fun a b => ifz (a -' b) (f a b jh) jh) ((n -' 1) -' i) ((n -' 1) -' j)) n) n
def eql (l m : List Nat) : Nat :=
  List.rec (motive := fun _ => List Nat → Nat) (fun m => List.rec (motive := fun _ => Nat) 1 (fun _ _ _ => 0) m)
   (fun a _ ih m => List.rec (motive := fun _ => Nat) 0 (fun b m' _ => an (eq a b) (ih m')) m) l m
def len (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) l
def is4 (d : Nat) : Nat := ifz (Nat.xor d 4) 1 0
def neK (l : List Ne) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e _ ih => Ne.rec (motive := fun _ => List Nat) (fun a b _ _ _ _ _ _ _ _ => ((a <<' 8) +' b) :: ih) e) l
def fcK (l : List Fc) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun e _ ih => Fc.rec (motive := fun _ => List Nat) (fun a b c _ _ _ _ _ => ((((a <<' 8) +' b) <<' 8) +' c) :: ih) e) l
def tripL (T : Tb) : List Nat :=
  pairsL T.n (fun a b r => Nat.rec (motive := fun _ => List Nat) r (fun k kh => (fun c => ifz (b -' c)
    (ifz (((is4 (dg T a) +' is4 (dg T b)) +' is4 (dg T c)) -' 1) (((((a <<' 8) +' b) <<' 8) +' c) :: kh) kh) kh) ((T.n -' 1) -' k)) T.n)
def compl (T : Tb) : Nat :=
  an (eql (neK T.non) (pairsL T.n (fun a b r => ((a <<' 8) +' b) :: r))) (an (eql (fcK T.fcs) (tripL T)) (an (eq (len T.v) T.n) (eq (len T.lam) T.n)))

end
end T24.Price
