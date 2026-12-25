/-!
# Kernel programs for lower bounds of the face functions on boxes

A box of products has the centre `c/Q` and the radii `r/Q`, `Q = 40000`; `u_i = (c_i + r_i x_i)/Q`, `|x_i| ≤ 1`.  A polynomial `p` in `x_1, x_2, x_3` with
integer coefficients is stored by its value `ev p` at `x_1 = 2^256`, `x_2 = 2^(256*11)`, `x_3 = 2^(256*121)` (Kronecker substitution); so every operation with
polynomials is one operation with numbers.  If the coefficients are not negative, the number is `ev p` ("plain").  Otherwise it is `ev p + of d`, where the total
degree is at most `d`.  The coefficients are read off as digits (`dgt`), the sum of their absolute values is `nrm`.

* `T` approximates `1/√Δ`: `T² Δ - 1` has a small norm.
* The radial derivative of an angle is `1/√Δ` times a rational function of `x`.  A proposed polynomial `q` of degree 3 is compared with it.
* The angles at the centre are bounded by the Taylor polynomial of the cosine.
-/
set_option Elab.async false
set_option linter.unusedVariables false
namespace P24.PC
noncomputable section
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:70 " %' " => Nat.mod
local infixl:70 " /' " => Nat.div
local infixl:68 " &' " => Nat.land
local infixl:67 " |' " => Nat.lor
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft

/-! ### Basic operations -/
def cnd {α : Type} (b : Bool) (x y : α) : α := Bool.rec (motive := fun _ => α) y x b
def bt (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
/-- `2^L` -/
def pw (L : Nat) : Nat := 1 <<' L
/-- residue modulo `2^L` -/
def rd (L a : Nat) : Nat := a &' (pw L -' 1)
def dst (a b : Nat) : Nat := (a -' b) +' (b -' a)
def sqr (a : Nat) : Nat := a *' a

/-! ### Lanes -/
/-- `Σ_{i<n} 2^(w i)` -/
def ones (w n : Nat) : Nat := (pw (w *' n) -' 1) /' (pw w -' 1)
def lsum (w a : Nat) : Nat := a %' (pw w -' 1)
def nrm3 (w J N t : Nat) : Nat :=
  ((lsum w (N &' (t *' (pw (w -' 12) -' 1)))) +' (lsum w (J -' t) <<' (w -' 13))) -'
    ((lsum w t <<' (w -' 13)) +' lsum w (N &' ((J -' t) *' (pw (w -' 12) -' 1))))
/-- sum of the absolute values of the coefficients in the lanes `J`; the lanes of `N` contain the coefficients plus `2^(w-13)` -/
def nrm (w J N : Nat) : Nat := nrm3 w J N ((N &' (J <<' (w -' 13))) >>' (w -' 13))
/-- coefficient number `e` plus `2^(w-13)` -/
def dgt (w N e : Nat) : Nat := (N >>' (w *' e)) &' (pw (w -' 12) -' 1)

/-! ### Polynomials -/
def QQ : Nat := 40000
def ke (d : Nat) : Nat := (30976 *' d) +' 255
/-- offset for the total degree `d` -/
def of (d : Nat) : Nat := pw (ke d)
/-- product of two polynomials with offsets -/
def mD (da db a b : Nat) : Nat :=
  ((a *' b) +' (pw (ke da +' ke db) +' of (da +' db))) -' ((a <<' ke db) +' (b <<' ke da))
/-- lists of pairs -/
inductive ML where
  | nil
  | cons (s o : Nat) (t : ML)
/-- `Σ x 2^(256 s)` -/
def lan (x : Nat) (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun s _ ih => (x <<' (256 *' s)) +' ih) l
/-- lanes of the monomials of degree 1, 2, 3, and of all monomials of degree at most 3 -/
def L1 : List Nat := [1, 11, 121]
def L2 : List Nat := [2, 12, 22, 122, 132, 242]
def L3 : List Nat := [3, 13, 23, 33, 123, 133, 143, 243, 253, 363]
def J1 : Nat := lan 1 L1
def J2 : Nat := lan 1 L2
def J3 : Nat := lan 1 L3
def JL : Nat := 1 +' (J1 +' (J2 +' J3))
/-- all lanes for the degree `d` -/
def Jd (d : Nat) : Nat := ones 256 ((121 *' d) +' 1)
/-- rows of the monomials of degree at most 3: distance of the lane `s` and of the digit number `o` -/
def RW : ML := .cons 0 0 (.cons 11 4 (.cons 22 7 (.cons 33 9 (.cons 121 10 (.cons 132 13 (.cons 143 15 (.cons 242 16 (.cons 253 18 (.cons 363 19 .nil)))))))))
def rw1 (wd : Nat) : Nat := ML.rec (motive := fun _ => Nat) 0 (fun s o _ ih => (1 <<' ((256 *' s) -' (wd *' o))) +' ih) RW
def rw2 (wd : Nat) : Nat := ML.rec (motive := fun _ => Nat) 0 (fun s o _ ih => ((pw (4 *' wd) -' 1) <<' (256 *' s)) +' ih) RW
/-- the 20 digits of `h` with `wd` bits, in the lanes of the monomials of degree at most 3 -/
def gat (wd h : Nat) : Nat := ((((h *' rw1 wd) &' rw2 wd) *' ones (256 -' wd) 4) &' (JL *' (pw wd -' 1)))
/-- the polynomial with these digits minus `2^(wd-1)`, and its radial derivative -/
def unp (wd z : Nat) : Nat := (z +' of 3) -' (JL <<' (wd -' 1))
def unw (wd z : Nat) : Nat :=
  (((z &' (J1 *' (pw wd -' 1))) +' ((2 *' (z &' (J2 *' (pw wd -' 1)))) +' (3 *' (z &' (J3 *' (pw wd -' 1)))))) +' of 3) -'
    ((J1 +' ((2 *' J2) +' (3 *' J3))) <<' (wd -' 1))
/-- lanes with the coefficients plus `2^243` -/
def ba (d N : Nat) : Nat := (N +' (Jd d <<' 243)) -' of d
def nl (N : Nat) : Nat := nrm 256 JL N
def nh (d N : Nat) : Nat := nrm 256 (Jd d -' JL) N
def na (d N : Nat) : Nat := nrm 256 (Jd d) N

/-! ### The polynomials of a box -/
/-- `r x_i`, `s` = lane of the variable (plain) -/
def xv (r s : Nat) : Nat := r <<' (256 *' s)
/-- `Q³ Δ`, degree 3 -/
def del (u1 u2 u3 : Nat) : Nat := ((64000000000000 +' of 3) +' (2 *' (u1 *' (u2 *' u3)))) -' (QQ *' ((u1 *' u1) +' ((u2 *' u2) +' (u3 *' u3))))
/-- `Q² (1 - u²)`, degree 2 -/
def sq1 (u : Nat) : Nat := (1600000000 +' of 2) -' (u *' u)
/-- `T² Δ - 1` in the unit `2^-(2 tau) Q^-3 = 1/uR`, balanced, degree 9 -/
def rsT (uR T D : Nat) : Nat := (mD 6 3 (mD 3 3 T T) D +' (Jd 9 <<' 243)) -' (uR +' of 9)
/-- the constant coefficient of the balanced number `t` of norm `m` is larger than the sum of the others, and `5 rho ≤ uR` -/
def okT (t m rho uR : Nat) : Bool := bt (Nat.blt ((1 <<' 244) +' m) (2 *' dgt 256 t 0)) (Nat.ble (5 *' rho) uR)
/-- `Q² (λ_3 (u_2 - u_3 u_1) + λ_2 (u_3 - u_1 u_2) - λ_1 (1 - u_1²))`, degree 2 -/
def zz (u1 u2 u3 l1 l2 l3 : Nat) : Nat :=
  (((QQ *' ((l3 *' u2) +' (l2 *' u3))) +' (l1 *' (u1 *' u1))) +' of 2) -' ((u1 *' ((l3 *' u3) +' (l2 *' u2))) +' (l1 *' 1600000000))
/-- `x_1 M_1 + x_2 M_2 + x_3 M_3`, degree 7 -/
def nu3 (x1 x2 x3 M1 M2 M3 : Nat) : Nat := (((x1 *' M1) +' ((x2 *' M2) +' (x3 *' M3))) +' of 7) -' ((x1 +' (x2 +' x3)) <<' ke 6)
/-- `Σ λ_k θ_k` has the radial derivative `N/(√Δ Q V)` with `V = s_1 s_2 s_3`; `p_i = s_j s_k` -/
def nuA (x1 x2 x3 u1 u2 u3 l1 l2 l3 p1 p2 p3 : Nat) : Nat :=
  nu3 x1 x2 x3 (mD 4 2 p1 (zz u1 u2 u3 l1 l2 l3)) (mD 4 2 p2 (zz u2 u3 u1 l2 l3 l1)) (mD 4 2 p3 (zz u3 u1 u2 l3 l1 l2))
/-- residual of the radial derivative, balanced, degree 10; `λ` has the unit `2^-kp` -/
def rsA (kp wd T N V z : Nat) : Nat :=
  (((mD 6 3 V (unw wd z) *' QQ) <<' kp) +' ((Jd 10 <<' 243) +' of 10)) -' (mD 3 7 T N +' ((QQ *' of 9) <<' kp))
/-- `SH H(u/Q) = Σ (p_m - n_m) u^m`, `SH = 10^12 8400^6` -/
def HU : ML := .cons 0x0 0x345365176506f3ae28bd2d6d9000000 (.cons 0x3b897ed138f799ce6cebe5500000 0x0 (.cons 0x0 0x1a32a4e6a2eb23d73c54e0000 (.cons 0x5df04bcc687d8e27bc000 0x0 (.cons 0x0 0xb79a89f4f77bbb000 (.cons 0xbb0bfd4eca400 0x0 (.cons 0x0 0x4e040dcc0 .nil))))))
def SH : Nat := 0x43a8548814cbb71915689000000000
def Hp (u : Nat) : Nat := ML.rec (motive := fun _ => Nat) 0 (fun p n _ ih => (ih *' u) +' p) HU
def Hn (u : Nat) : Nat := ML.rec (motive := fun _ => Nat) 0 (fun p n _ ih => (ih *' u) +' n) HU
/-- positive and negative part of `SH Q H(u_1) (1 + u_1 - u_2 - u_3)` -/
def Gp (u1 u2 u3 : Nat) : Nat := (Hp u1 *' (QQ +' u1)) +' (Hn u1 *' (u2 +' u3))
def Gn (u1 u2 u3 : Nat) : Nat := (Hn u1 *' (QQ +' u1)) +' (Hp u1 *' (u2 +' u3))
/-- minimum of `Q^6 (1 - u²) (1 - v²) (1 - w²)` -/
def vmi (a b c : Nat) : Nat := (1600000000 -' sqr a) *' ((1600000000 -' sqr b) *' (1600000000 -' sqr c))
/-- constant part and part with `n^4` of the error of `Σ λ_k θ_k`; `R` = balanced residual, `nN` = norm of the numerator, `V` = minimum -/
def eA (kp uR m eR nN R V : Nat) : Nat := Nat.succ ((((8 *' uR) *' nl R) +' (((5 *' m) *' nN) *' eR)) /' ((8 *' uR) *' ((QQ *' V) <<' kp)))
def kA (kp uR m kR nN R V : Nat) : Nat := Nat.succ ((((8 *' uR) *' nh 10 R) +' (((5 *' m) *' nN) *' kR)) /' ((32 *' uR) *' ((QQ *' V) <<' kp)))
/-- error of a product with `1/√Δ` -/
def eG (uR m eR nG : Nat) : Nat := Nat.succ ((((5 *' m) *' nG) *' eR) /' (8 *' uR))
/-- first polynomials of a box, handed to the rest `k` of the check -/
def box3 (x1 x2 x3 u1 u2 u3 T uR : Nat) (k : (x1 x2 x3 u1 u2 u3 V p1 p2 p3 T m eR kR uR : Nat) → Bool)
    (R t m s1 s2 s3 s23 : Nat) : Bool :=
  (fun eR kR => bt (okT t m (eR +' kR) uR)
      (k x1 x2 x3 u1 u2 u3 (mD 4 2 s23 s1) s23 (mD 2 2 s3 s1) (mD 2 2 s1 s2) T m eR kR uR))
     (nl R) (nh 9 R)
def box2 (x1 x2 x3 u1 u2 u3 T uR s1 s2 s3 : Nat) (k : (x1 x2 x3 u1 u2 u3 V p1 p2 p3 T m eR kR uR : Nat) → Bool) : Bool :=
  box3 x1 x2 x3 u1 u2 u3 T uR k (rsT uR T (del u1 u2 u3)) (ba 3 T) (na 3 (ba 3 T)) s1 s2 s3 (mD 2 2 s2 s3)
def box1 (x1 x2 x3 u1 u2 u3 T uR : Nat) (k : (x1 x2 x3 u1 u2 u3 V p1 p2 p3 T m eR kR uR : Nat) → Bool) : Bool :=
  box2 x1 x2 x3 u1 u2 u3 T uR (sq1 u1) (sq1 u2) (sq1 u3) k
def box (tau wd c1 c2 c3 r1 r2 r3 hT : Nat) (k : (x1 x2 x3 u1 u2 u3 V p1 p2 p3 T m eR kR uR : Nat) → Bool) : Bool :=
  box1 (xv r1 1) (xv r2 11) (xv r3 121) (c1 +' xv r1 1) (c2 +' xv r2 11) (c3 +' xv r3 121) (unp wd (gat wd hT)) (64000000000000 <<' (2 *' tau)) k

/-! ### Angles at the centre: `φ/2^44 ≤ arccos (w/√n)` -/
/-- `22!/(2k)! 2^(88 (11-k))`, `k` even and `k` odd -/
def COp : List Nat := [0x3ceea4c2b3e0d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x289f1881cd4090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x6309fc5c2a10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x22259384a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x333b910000000000000000000000000000000000000000000000000000000000000000000, 0x1ce0000000000000000000000]
def COn : List Nat := [0x1e77526159f06c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x15aa2f342933800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x119b601062800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3007d7f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2adc800000000000000000000000000000000000000000000, 0x1]
def C22 : Nat := 1124000727777607680000 <<' 968
def hr1 (l : List Nat) (z : Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun c _ ih => c +' (z *' ih)) l
/-- `w = p - q`, `cos ≥ (A - B)/C22` -/
def angC (A B p q n : Nat) : Bool :=
  cnd (Nat.ble B A) (cnd (Nat.ble p q) true (Nat.ble (sqr ((p -' q) *' C22)) (sqr (A -' B) *' n)))
    (bt (Nat.ble p q) (Nat.ble (sqr (B -' A) *' n) (sqr ((q -' p) *' C22))))
def ang2 (z p q n : Nat) : Bool := angC (hr1 COp (z *' z)) (z *' hr1 COn (z *' z)) p q n
/-- the angle at the vertex 1 for the products `c/Q` -/
def ang (f c1 c2 c3 : Nat) : Bool :=
  bt (Nat.ble f 52776558133248) (ang2 (f *' f) (QQ *' c1) (c2 *' c3) ((1600000000 -' (c2 *' c2)) *' (1600000000 -' (c3 *' c3))))
/-! ### Functions of one product: `f(u)/2 + Σ C_m u^m / yD` -/
def Q14 : Nat := 0x4140c78940f6a24fdffc78873d4490d21000000000000000000000
/-- `C_m Q^(14-m)` as residues modulo `2^5760`, `m = 0..14`; `C` contains `C_m + 2^95` with 104 bits -/
def Kl (C : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat) (fun _ _ => [])
    (fun _ ih C q => ((((C &' 20282409603651670423947251286015) *' q) +' pw 5760) -' (q <<' 95)) :: ih (C >>' 104) (q /' QQ)) 15 C Q14
/-- `Σ C_m Q^(14-m) (c + r x)^m`, balanced lanes of 384 bits -/
def hor (C c r : Nat) : Nat :=
  rd 5760 (List.rec (motive := fun _ => Nat) 0 (fun a _ ih => rd 5760 ((ih *' (c +' (r <<' 384))) +' a)) (Kl C) +' (ones 384 15 <<' 371))
def J414 : Nat := ones 384 11 <<' 1536
/-- offset of the coefficients -/
def ofV (M yD : Nat) : Nat := Nat.succ ((1 <<' (371 +' M)) /' (yD *' Q14))
def rV (M yD H j : Nat) : Nat := (dgt 384 H j <<' M) /' (yD *' Q14)
def kV (M yD H : Nat) : Nat := Nat.succ ((nrm 384 J414 H <<' M) /' (yD *' Q14))
/-- `s/2^M ≤ f(c/Q)/2` -/
def okS (fl M s c : Nat) : Bool := bt (Nat.ble (sqr s *' (8 *' (QQ -' c))) (fl *' (QQ <<' (2 *' M)))) (Nat.blt c QQ)
def V0 (M yD H s : Nat) : Nat := rV M yD H 0 +' s
def V1 (M yD H s q r : Nat) : Nat := rV M yD H 1 +' ((s *' r) /' (2 *' q))
def V2 (M yD H s q r : Nat) : Nat := rV M yD H 2 +' ((3 *' (s *' sqr r)) /' (8 *' sqr q))
def V3 (M yD H s q r : Nat) : Nat := rV M yD H 3 +' ((5 *' (s *' (r *' sqr r))) /' (16 *' (q *' sqr q)))
/-- the polynomial with these coefficients (minus the offset) in the variable of the lane `s`, plain -/
def vP (v0 v1 v2 v3 s : Nat) : Nat := v0 +' ((v1 <<' (256 *' s)) +' ((v2 <<' (512 *' s)) +' (v3 <<' (768 *' s))))
def yP (M yD H r s sq q : Nat) : Nat := vP (V0 M yD H sq) (V1 M yD H sq q r) (V2 M yD H sq q r) (V3 M yD H sq q r) s
def JY : Nat := vP 1 1 1 1 1 +' (vP 1 1 1 1 11 +' vP 1 1 1 1 121)

/-! ### Boxes of a face -/
def res (P e : Nat) : Nat := dgt 256 P e +' (pw 2048 -' pw 243)
def sB (a b : Nat) : Nat := rd 2048 (a +' (pw 2048 -' rd 2048 b))
def mB (a b : Nat) : Nat := rd 2048 (a *' b)
def nn (a : Nat) : Bool := Nat.beq (rd 2048 a >>' 2047) 0
/-- the number is positive -/
def pos (a : Nat) : Bool := nn (sB a 1)
def psd (a b c d e f : Nat) : Bool :=
  bt (pos a) ((fun m => bt (pos m) (pos (sB (mB m f +' (2 *' mB b (mB c e))) (mB a (mB e e) +' mB d (mB c c))))) (sB (mB a d) (mB b b)))
def two (p : Nat → Bool) (l m : Nat) : Bool := bt (p (sB 0 l)) (p m)
/-- `f + g x + x^T A(x) x > 0` for `-l ≤ 16 x ≤ m`, `A = N0 + 16 x · N`, `N0` without `f/4` on the diagonal: as `x_i² ≤ 1`, the expression is at least
`f/4 + g x + x^T (A + f/4) x`.  The matrices `f (A + f/4) - g g^T` are tested at the 8 vertices -/
def vtx (f : Nat) (d1 d2 d3 g1 g2 g3 q12 q13 q23 c111 c112 c113 c122 c123 c133 c222 c223 c233 c333 l1 m1 l2 m2 l3 m3 : Nat) : Bool :=
  (fun a0 b0 c0 e0 h0 k0 => two (fun x =>
    (fun a1 b1 c1 e1 h1 k1 => two (fun y =>
      (fun a2 b2 c2 e2 h2 k2 => two (fun z =>
         psd (a2 +' mB z (mB f (2 *' c113))) (b2 +' mB z (mB f c123)) (c2 +' mB z (mB f (2 *' c133)))
             (e2 +' mB z (mB f (2 *' c223))) (h2 +' mB z (mB f (2 *' c233))) (k2 +' mB z (mB f (6 *' c333)))) l3 m3)
       (a1 +' mB y (mB f (2 *' c112))) (b1 +' mB y (mB f (2 *' c122))) (c1 +' mB y (mB f c123))
       (e1 +' mB y (mB f (6 *' c222))) (h1 +' mB y (mB f (2 *' c223))) (k1 +' mB y (mB f (2 *' c233)))) l2 m2)
     (a0 +' mB x (mB f (6 *' c111))) (b0 +' mB x (mB f (2 *' c112))) (c0 +' mB x (mB f (2 *' c113)))
     (e0 +' mB x (mB f (2 *' c122))) (h0 +' mB x (mB f c123)) (k0 +' mB x (mB f (2 *' c133)))) l1 m1)
   (sB (mB f ((96 *' d1) +' (24 *' f))) (96 *' mB g1 g1)) (sB (mB f (48 *' q12)) (96 *' mB g1 g2)) (sB (mB f (48 *' q13)) (96 *' mB g1 g3))
   (sB (mB f ((96 *' d2) +' (24 *' f))) (96 *' mB g2 g2)) (sB (mB f (48 *' q23)) (96 *' mB g2 g3)) (sB (mB f ((96 *' d3) +' (24 *' f))) (96 *' mB g3 g3))
/-- a gradient that points into the box at a face of the box is moved to the diagonal -/
def mvg (g l m : Nat) : Bool := cnd (nn g) (Nat.beq l 0) (Nat.beq m 0)
/-- `P - E - K n^4 > 0`; `P` balanced -/
def tst (P E K l1 m1 l2 m2 l3 m3 : Nat) : Bool :=
  (fun c b1 b2 b3 g1 g2 g3 => bt (pos c)
     (vtx c (sB (cnd b1 (res P 2 +' cnd (nn g1) g1 (sB 0 g1)) (res P 2)) K) (sB (cnd b2 (res P 22 +' cnd (nn g2) g2 (sB 0 g2)) (res P 22)) K)
       (sB (cnd b3 (res P 242 +' cnd (nn g3) g3 (sB 0 g3)) (res P 242)) K)
       (cnd b1 0 g1) (cnd b2 0 g2) (cnd b3 0 g3) (res P 12) (res P 122) (res P 132)
       (res P 3) (res P 13) (res P 123) (res P 23) (res P 133) (res P 243) (res P 33) (res P 143) (res P 253) (res P 363) l1 m1 l2 m2 l3 m3))
   (sB (res P 0) E) (mvg (res P 1) l1 m1) (mvg (res P 11) l2 m2) (mvg (res P 121) l3 m3) (res P 1) (res P 11) (res P 121)

/-- a face function: `Σ (fl f(u_i)/2 + C_i(u_i)/yD + λ_i θ_i - h_i E_i)`, `λ`, `h` in the unit `2^-40`, minus `w` in the unit `2^-78` -/
structure Fn where
  (fl yD y1 y2 y3 a1 a2 a3 h1 h2 h3 w w0 : Nat)
def SQ : Nat := SH *' QQ
/-- the polynomial of the whole function, balanced; `q` = digits of the angle sum, `Y` = plain sum of the functions of one product -/
def pol (F : Fn) (q Y TG : Nat) : Nat :=
  ((SQ *' (((q <<' 40) +' Y) +' F.w0)) +' ((Jd 10 <<' 243) +' of 10)) -' (TG +' (SQ *' (((JL <<' 83) +' (ofV 78 F.yD *' JY)) +' F.w)))
def leaf3 (F : Fn) (l1 m1 l2 m2 l3 m3 : Nat) (ky P m eR kR uR e k nG TG : Nat) : Bool :=
  tst P ((SQ *' ((e <<' 40) +' 18)) +' eG uR m eR nG) ((SQ *' ((k <<' 40) +' ky)) +' (eG uR m kR nG +' nh 10 (ba 10 TG))) l1 m1 l2 m2 l3 m3
def leaf2 (F : Fn) (c1 c2 c3 r1 r2 r3 l1 m1 l2 m2 l3 m3 s1 s2 s3 q : Nat)
    (x1 x2 x3 u1 u2 u3 V p1 p2 p3 T m eR kR uR : Nat) : Bool :=
  (fun N v TG nG H1 H2 H3 => (fun n R =>
     leaf3 F l1 m1 l2 m2 l3 m3 ((kV 78 F.yD H1 +' kV 78 F.yD H2) +' kV 78 F.yD H3)
      (pol F q (yP 78 F.yD H1 r1 1 s1 (QQ -' c1) +' (yP 78 F.yD H2 r2 11 s2 (QQ -' c2) +' yP 78 F.yD H3 r3 121 s3 (QQ -' c3))) TG)
      m eR kR uR (eA 40 uR m eR n R v) (kA 40 uR m kR n R v) nG TG)
     (na 7 (ba 7 N)) (rsA 40 44 T N V q))
   (nuA x1 x2 x3 u1 u2 u3 F.a1 F.a2 F.a3 p1 p2 p3) (vmi (c1 +' r1) (c2 +' r2) (c3 +' r3))
   (mD 3 7 T ((((F.h1 *' Gp u1 u2 u3) +' ((F.h2 *' Gp u2 u3 u1) +' (F.h3 *' Gp u3 u1 u2))) +' of 7) -'
      ((F.h1 *' Gn u1 u2 u3) +' ((F.h2 *' Gn u2 u3 u1) +' (F.h3 *' Gn u3 u1 u2)))))
   (na 7 ((((F.h1 *' Gp u1 u2 u3) +' ((F.h2 *' Gp u2 u3 u1) +' (F.h3 *' Gp u3 u1 u2))) +' (Jd 7 <<' 243)) -'
      ((F.h1 *' Gn u1 u2 u3) +' ((F.h2 *' Gn u2 u3 u1) +' (F.h3 *' Gn u3 u1 u2)))))
   (hor F.y1 c1 r1) (hor F.y2 c2 r2) (hor F.y3 c3 r3)
/-- the constant coefficient of the angle sum is at most `Σ λ_k φ_k` (units `2^-38`, `2^-40`, `2^-44`) -/
def ok0 (F : Fn) (q f1 f2 f3 : Nat) : Bool :=
  Nat.ble ((q &' 17592186044415) <<' 46) (((F.a1 *' f1) +' ((F.a2 *' f2) +' (F.a3 *' f3))) +' (8796093022208 <<' 46))
def max (a b : Nat) : Nat := cnd (Nat.ble a b) b a
/-- `⌈16 d/r⌉` -/
def rat (d r : Nat) : Nat := ((16 *' d) +' (r -' 1)) /' r
def rng (a c b r : Nat) : Bool := bt (Nat.ble a c) (bt (Nat.ble c b) (bt (Nat.blt 0 r) (Nat.blt (c +' r) QQ)))
def leaf (F : Fn) (a1 b1 a2 b2 a3 b3 c1 c2 c3 s1 s2 s3 f1 f2 f3 hT hq : Nat) : Bool :=
  (fun r1 r2 r3 q =>
    bt (rng a1 c1 b1 r1) (bt (rng a2 c2 b2 r2) (bt (rng a3 c3 b3 r3)
     (bt (okS F.fl 78 s1 c1) (bt (okS F.fl 78 s2 c2) (bt (okS F.fl 78 s3 c3)
     (bt (ang f1 c1 c2 c3) (bt (ang f2 c2 c3 c1) (bt (ang f3 c3 c1 c2) (bt (ok0 F q f1 f2 f3)
      (box 38 44 c1 c2 c3 r1 r2 r3 hT
       (leaf2 F c1 c2 c3 r1 r2 r3 (rat (c1 -' a1) r1) (rat (b1 -' c1) r1) (rat (c2 -' a2) r2) (rat (b2 -' c2) r2) (rat (c3 -' a3) r3) (rat (b3 -' c3) r3)
         s1 s2 s3 q))))))))))))
   (max (c1 -' a1) (b1 -' c1)) (max (c2 -' a2) (b2 -' c2)) (max (c3 -' a3) (b3 -' c3)) (gat 44 hq)
end
end P24.PC
