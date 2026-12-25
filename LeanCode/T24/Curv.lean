/-
# Upper bounds of second derivatives on a cell, tested at its eight corners

For `u = (u₀, u₁, u₂)` put `Δ = 1 + 2 u₀ u₁ u₂ - u₀² - u₁² - u₂²`, and for `{k, i, j} = {0, 1, 2}`: `a_k = u_i u_j - u_k`, `s_k = 1 - u_k²`,
`n_k = 1 + u_k - u_i - u_j`, `θ_k = atan2 (√Δ, -a_k)`, `E_k = H(u_k) n_k / √Δ`.  Let `A = θ₀ + θ₁ + θ₂`.  With `w` the third index:

* `∂²θ_k/∂u_k² = a_k / Δ^(3/2)`
* `∂²θ_k/∂u_j² = (a_w a_j s_j - (2 u_j a_w + u_k s_j) Δ) / (s_j² Δ^(3/2))`
* `-∂²E_k/∂u_k² = -(H'' n_k Δ² + 2 H' (Δ² - n_k a_k Δ) + H ((n_k - 2 a_k) Δ + 3 n_k a_k²)) / Δ^(5/2)`
* `-∂²E_k/∂u_j² = -H ((2 a_j + n_k) Δ + 3 n_k a_j²) / Δ^(5/2)`
* `-∂²A/∂u_k² = ((u_i + u_j) Δ - n_k a_k (1 + u_k)) / ((1 + u_k)² Δ^(3/2))`

For every `r > 0`: `Δ^(3/2) ≥ r (3 Δ - r²)/2`, `Δ^(5/2) ≥ r³ (5 Δ - 3 r²)/2`, `Δ^(3/2) ≤ Δ (Δ + r²)/(2 r)`.  With these a bound for a second
derivative on the cell follows from a statement "polynomial ≥ 0 on the cell".  A polynomial is at least its least value at the eight corners
minus `Σ w_i²/8 · sup max(0, ∂_i²)`, where `w_i` are the side lengths.  The suprema enter as fixed constants, see `T24/Sup.lean`.
`H, H', H''` are replaced by their ranges on the interval of `u_k`.

`cell K I J L h = true` means: on the cell `I × J × L` the second derivatives of `θ_k` and `-E_k` are at most `C/2^6` with the 18 numbers `C` in the
hint `h`, and `-∂²A/∂u_k² ≥ V/2^8` with the numbers `V` of the three intervals.
Units: node coordinates are `X/U`, `r = R/2^12` (`R ≤ 3072`), the ranges of `H, H', H''` have unit `2^-24`.  Signed numbers are residues modulo `2^512`.
-/
set_option linter.unusedVariables false
set_option Elab.async false
set_option maxRecDepth 100000
namespace T24.Curv
noncomputable section
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:70 " %' " => Nat.mod
local infixl:68 " &' " => Nat.land
local infixl:75 " >>' " => Nat.shiftRight
/-- `if x = 0 then a else b` -/
def ifz {α : Type} (x : Nat) (a b : α) : α := Nat.rec (motive := fun _ => α) a (fun _ _ => b) x
def both (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
/-- modulus of the residues; residue of `-1` -/
def MM : Nat := nat_lit 0x100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def N1 : Nat := nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
/-- the residue `x` stands for a number `≥ 0` -/
def ge0 (x : Nat) : Bool := Nat.beq ((x %' MM) >>' 511) 0
/-- the least `z t` for `l ≤ t ≤ h` -/
def lh (z l h : Nat) : Nat := ifz ((z %' MM) >>' 511) (z *' l) (z *' h)
/-- constants that depend on the unit `U` of the nodes -/
structure Cst where
  (u u2 u3 u4 nu nu3 nu9 c1 c2 c3 c4 c5 c6 c7 c8 c9 : Nat)
def cstOK (K : Cst) (U : Nat) : Bool :=
  List.all [(K.u, U), (K.u2, U^2), (K.u3, U^3), (K.u4, U^4), (K.nu + U, MM), (K.nu3 + U^3, MM), (K.nu9 + 3*U^3, MM), (K.c1 + 2^43*U, MM), (K.c2, 2^43*U),
    (K.c3 + 6*2^22*U^5, MM), (K.c4 + 5*2^40*U^5, MM), (K.c5 + 9*2^40*U^3, MM), (K.c6 + 2^40*U^5, MM), (K.c7, 2^21*U^4), (K.c8 + 5*2^18*U^6, MM),
    (K.c9, 120*2^18*U^6)] (fun p => Nat.beq p.1 p.2)
/-- an interval: ends, squared length, ranges of `H, H', H''` (residues), loss constant of `-E`, concavity `V` of the angle sum -/
structure Iv where
  (x0 x1 w l0 h0 l1 h1 l2 h2 kh v : Nat)
def f13 (h i : Nat) : Nat := (h >>' i) &' 8191

/-- own second derivative of an angle: `C r (3Δ - r²)/2 ≥ a` -/
def tOwn (K : Cst) (C t3 a : Nat) : Bool := ge0 ((C *' t3) +' (Cst.c1 K *' a))
/-- angle, direction `j`: `x = u_k`, `y = u_j`, `s = s_j`, `c = a_w`, `p = a_w a_j`, `rw = R w_j²`, `sw = Σ w_i²` -/
def tOff (K : Cst) (C t3 rw sw d p c s x y : Nat) : Bool :=
  ge0 ((C *' ((t3 *' (s *' s)) +' (Cst.c3 K *' rw))) +'
    ((Cst.c2 K *' (((((2 *' y) *' c) +' (x *' s)) *' d) +' (N1 *' (p *' s)))) +' (Cst.c4 K *' sw)))
/-- `-E_k`, direction `j`: `b = a_j`, `l ≤ H ≤ h` -/
def eOff (K : Cst) (C t5 l h sw d n b : Nat) : Bool :=
  ge0 ((C *' (t5 *' Cst.u2 K)) +'
    ((8796093022208 *' lh ((((2 *' b) +' (Cst.u K *' n)) *' d) +' (3 *' (n *' (b *' b)))) l h) +' (Cst.c5 K *' (h *' sw))))
/-- `-E_k`, own direction -/
def eOwn (K : Cst) (I : Iv) (C t5 sw d n a : Nat) : Bool :=
  ge0 ((C *' (t5 *' Cst.u4 K)) +' ((8796093022208 *' ((lh (n *' (d *' d)) (Iv.l2 I) (Iv.h2 I) +'
     lh (((2 *' Cst.u K) *' d) *' (d +' (N1 *' (n *' a)))) (Iv.l1 I) (Iv.h1 I)) +'
     lh (Cst.u2 K *' ((((Cst.u K *' n) +' ((MM -' 2) *' a)) *' d) +' (3 *' (n *' (a *' a))))) (Iv.l0 I) (Iv.h0 I))) +' (Cst.c6 K *' (Iv.kh I *' sw))))
/-- concavity of the angle sum: `t = U + x`, `yz = u_i + u_j` -/
def aOwn (K : Cst) (V R u3 sw d n a yz t : Nat) : Bool :=
  ge0 ((R *' ((Cst.c7 K *' ((yz *' d) +' (N1 *' ((n *' a) *' t)))) +' (Cst.c8 K *' sw))) +'
    (N1 *' (V *' (((t *' t) *' u3) +' (Cst.c9 K *' sw)))))
/-- the seven tests with own variable `x`; `a, b, c` belong to `x, y, z`; `s, t` to `y, z` -/
def own (K : Cst) (I : Iv) (h R d t3 t5 u3 sw wy wz x y z a b c s t n : Nat) : Bool :=
  both (both (tOwn K (f13 h 0) t3 a)
      (both (tOff K (f13 h 13) t3 (R *' wy) sw d (c *' b) c s x y) (tOff K (f13 h 26) t3 (R *' wz) sw d (b *' c) b t x z)))
    (both (eOwn K I (f13 h 39) t5 sw d n a)
      (both (both (eOff K (f13 h 52) t5 (Iv.l0 I) (Iv.h0 I) sw d n b) (eOff K (f13 h 65) t5 (Iv.l0 I) (Iv.h0 I) sw d n c))
        (aOwn K (Iv.v I) R u3 sw d n a (y +' z) (Cst.u K +' x))))
/-- all tests at the corner `(x, y, z)`; the hints of the three functions are 78 bits apart -/
def corner (K : Cst) (I J L : Iv) (R h0 h1 h2 sw x y z : Nat) : Bool :=
  (fun yz xz xy =>
   (fun d a0 a1 a2 s0 s1 s2 n0 n1 n2 =>
    (fun t3 t5 u3 =>
      both (own K I h0 R d t3 t5 u3 sw (Iv.w J) (Iv.w L) x y z a0 a1 a2 s1 s2 n0)
       (both (own K J h1 R d t3 t5 u3 sw (Iv.w L) (Iv.w I) y z x a1 a2 a0 s2 s0 n1)
         (own K L h2 R d t3 t5 u3 sw (Iv.w I) (Iv.w J) z x y a2 a0 a1 s0 s1 n2)))
     ((R *' ((50331648 *' d) +' (Cst.nu3 K *' (R *' R)))) %' MM)
     (((R *' (R *' R)) *' ((83886080 *' d) +' (Cst.nu9 K *' (R *' R)))) %' MM)
     (d *' ((16777216 *' d) +' (Cst.u3 K *' (R *' R)))))
    ((Cst.u3 K +' ((2 *' (x *' yz)) +' (Cst.nu K *' (((x *' x) +' (y *' y)) +' (z *' z))))) %' MM)
    ((yz +' (Cst.nu K *' x)) %' MM) ((xz +' (Cst.nu K *' y)) %' MM) ((xy +' (Cst.nu K *' z)) %' MM)
    (Cst.u2 K -' (x *' x)) (Cst.u2 K -' (y *' y)) (Cst.u2 K -' (z *' z))
    (((Cst.u K +' x) +' (N1 *' (y +' z))) %' MM) (((Cst.u K +' y) +' (N1 *' (x +' z))) %' MM) (((Cst.u K +' z) +' (N1 *' (x +' y))) %' MM))
   (y *' z) (x *' z) (x *' y)
def cell (K : Cst) (I J L : Iv) (h : Nat) : Bool :=
  (fun R h0 h1 h2 sw => both (Nat.ble R 3072)
    (both (both (both (corner K I J L R h0 h1 h2 sw (Iv.x0 I) (Iv.x0 J) (Iv.x0 L)) (corner K I J L R h0 h1 h2 sw (Iv.x1 I) (Iv.x0 J) (Iv.x0 L)))
      (both (corner K I J L R h0 h1 h2 sw (Iv.x0 I) (Iv.x1 J) (Iv.x0 L)) (corner K I J L R h0 h1 h2 sw (Iv.x1 I) (Iv.x1 J) (Iv.x0 L))))
     (both (both (corner K I J L R h0 h1 h2 sw (Iv.x0 I) (Iv.x0 J) (Iv.x1 L)) (corner K I J L R h0 h1 h2 sw (Iv.x1 I) (Iv.x0 J) (Iv.x1 L)))
      (both (corner K I J L R h0 h1 h2 sw (Iv.x0 I) (Iv.x1 J) (Iv.x1 L)) (corner K I J L R h0 h1 h2 sw (Iv.x1 I) (Iv.x1 J) (Iv.x1 L))))))
   (h &' 4095) (h >>' 12) (h >>' 90) (h >>' 168) ((Iv.w I +' Iv.w J) +' Iv.w L)
/-- `U² · 8 · 2^6` times the interpolation loss of the angle, and of `-E` after the share `eta/2^6` of its own curvature is taken out;
`h` starts at the hints of the function, `I` is its own interval, `J, L` the next two in cyclic order -/
def sumT (I J L : Iv) (h : Nat) : Nat := ((Iv.w I *' f13 h 0) +' (Iv.w J *' f13 h 13)) +' (Iv.w L *' f13 h 26)
def sumE (I J L : Iv) (eta h : Nat) : Nat := ((Iv.w I *' (f13 h 39 -' eta)) +' (Iv.w J *' f13 h 52)) +' (Iv.w L *' f13 h 65)
/-- nodes with unit `10^-4` -/
def K4 : Cst := ⟨nat_lit 0x2710, nat_lit 0x5f5e100, nat_lit 0xe8d4a51000, nat_lit 0x2386f26fc10000, nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd8f0, nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff172b5af000, nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd458210d000, nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec7800000000000, nat_lit 0x138800000000000, nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7de54f2bbeb680000000000, nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe4e51b291d10b000000000000000, nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7d0863270000000000000, nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa9438a1d29cf000000000000000, nat_lit 0x470de4df82000000000, nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffef74d5d3d7fd6f6c0000000000, nat_lit 0x18d0bf423c03d8de00000000000⟩
/-- nodes with unit `2^-30` -/
def K30 : Cst := ⟨nat_lit 0x40000000, nat_lit 0x1000000000000000, nat_lit 0x40000000000000000000000, nat_lit 0x1000000000000000000000000000000, nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000, nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0000000000000000000000, nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff40000000000000000000000, nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe000000000000000000, nat_lit 0x2000000000000000000, nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa0000000000000000000000000000000000000000000, nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec00000000000000000000000000000000000000000000000, nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffdc00000000000000000000000000000000, nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc00000000000000000000000000000000000000000000000, nat_lit 0x200000000000000000000000000000000000, nat_lit 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffec0000000000000000000000000000000000000000000000000, nat_lit 0x1e00000000000000000000000000000000000000000000000000⟩
theorem K4_ok : cstOK K4 10000 = true := by decide +kernel
theorem K30_ok : cstOK K30 (2^30) = true := by decide +kernel
end
end T24.Curv
