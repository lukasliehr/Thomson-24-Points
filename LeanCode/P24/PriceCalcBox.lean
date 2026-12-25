import P24.PriceCalcDig
/-!
# The polynomials of a box and the numbers of the kernel program
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset MvPolynomial P24.Walk P24.PC
/-- norms of the products of a box -/
structure Uv (u : Pol) (a : ℕ) : Prop where
  pl : Pl u a
  bd : Bd u 1 40000
theorem Bd.c (n : ℕ) : Bd (MvPolynomial.C (n : ℤ)) 0 n := (Bd.C (n : ℤ)).mono le_rfl (Int.natAbs_natCast n).le
theorem Uv.mk0 {c r : ℕ} (h : c + r ≤ 40000) : Uv (C (c : ℤ) + C (r : ℤ) * X 0) (Nat.add c (xv r 1)) :=
  ⟨(Pl.const c).add (Pl.xv0 r), ((Bd.c c).add ((Bd.c r).mul (Bd.X 0))).mono (by norm_num) (by omega)⟩
theorem Uv.mk1 {c r : ℕ} (h : c + r ≤ 40000) : Uv (C (c : ℤ) + C (r : ℤ) * X 1) (Nat.add c (xv r 11)) :=
  ⟨(Pl.const c).add (Pl.xv1 r), ((Bd.c c).add ((Bd.c r).mul (Bd.X 1))).mono (by norm_num) (by omega)⟩
theorem Uv.mk2 {c r : ℕ} (h : c + r ≤ 40000) : Uv (C (c : ℤ) + C (r : ℤ) * X 2) (Nat.add c (xv r 121)) :=
  ⟨(Pl.const c).add (Pl.xv2 r), ((Bd.c c).add ((Bd.c r).mul (Bd.X 2))).mono (by norm_num) (by omega)⟩
theorem Pl.e {p : Pol} {N : ℕ} (h : Pl p N) : Ev p = N := Eq.symm h
theorem Ev_n (c : ℕ) : Ev (C (c : ℤ)) = c := ev_C _ _ _

noncomputable def Dp (u1 u2 u3 : Pol) : Pol := C ((64000000000000 : ℕ) : ℤ) + C ((2 : ℕ) : ℤ) * (u1 * (u2 * u3)) - C ((40000 : ℕ) : ℤ) * (u1 * u1 + (u2 * u2 + u3 * u3))
noncomputable def Sp (u : Pol) : Pol := C ((1600000000 : ℕ) : ℤ) - u * u
noncomputable def Zp (u1 u2 u3 : Pol) (l1 l2 l3 : ℕ) : Pol :=
  C ((40000 : ℕ) : ℤ) * (C (l3 : ℤ) * u2 + C (l2 : ℤ) * u3) + C (l1 : ℤ) * (u1 * u1) - (u1 * (C (l3 : ℤ) * u3 + C (l2 : ℤ) * u2) + C (l1 : ℤ) * C ((1600000000 : ℕ) : ℤ))
section
variable {u1 u2 u3 : Pol} {a1 a2 a3 : ℕ} (h1 : Uv u1 a1) (h2 : Uv u2 a2) (h3 : Uv u3 a3)
include h1 h2 h3
theorem Dp_bd : Bd (Dp u1 u2 u3) 3 (2^49) :=
  (((Bd.c _).add ((Bd.c _).mul (h1.bd.mul (h2.bd.mul h3.bd)))).sub ((Bd.c _).mul ((h1.bd.mul h1.bd).add ((h2.bd.mul h2.bd).add (h3.bd.mul h3.bd))))).mono
    (by norm_num) (by norm_num)
theorem Dp_rp : Rp 3 (Dp u1 u2 u3) (del a1 a2 a3) := by
  rw [del]; simp only [r_add, r_sub, r_mul, of_eq, QQ_eq]
  refine Rp.of_sub ?_ (Dp_bd h1 h2 h3) (by norm_num)
  simp only [Dp, map_add, map_sub, map_mul, Ev_n, h1.pl.e, h2.pl.e, h3.pl.e]
  push_cast; ring
theorem Zp_bd {l1 l2 l3 : ℕ} (k1 : l1 ≤ 2^45) (k2 : l2 ≤ 2^45) (k3 : l3 ≤ 2^45) : Bd (Zp u1 u2 u3 l1 l2 l3) 2 (2^79) := by
  refine (((((Bd.c _).mul (((Bd.c l3).mul h2.bd).add ((Bd.c l2).mul h3.bd)))).add ((Bd.c l1).mul (h1.bd.mul h1.bd))).sub
    ((h1.bd.mul (((Bd.c l3).mul h3.bd).add ((Bd.c l2).mul h2.bd))).add ((Bd.c l1).mul (Bd.c _)))).mono (by norm_num) ?_
  norm_num at *; omega
theorem Zp_rp {l1 l2 l3 : ℕ} (k1 : l1 ≤ 2^45) (k2 : l2 ≤ 2^45) (k3 : l3 ≤ 2^45) : Rp 2 (Zp u1 u2 u3 l1 l2 l3) (zz a1 a2 a3 l1 l2 l3) := by
  rw [zz]; simp only [r_add, r_sub, r_mul, of_eq, QQ_eq]
  refine Rp.of_sub ?_ (Zp_bd h1 h2 h3 k1 k2 k3) (by norm_num)
  simp only [Zp, map_add, map_sub, map_mul, Ev_n, h1.pl.e, h2.pl.e, h3.pl.e]
  push_cast; ring
end
theorem Sp_bd {u : Pol} {a : ℕ} (h : Uv u a) : Bd (Sp u) 2 (2^32) := ((Bd.c _).sub (h.bd.mul h.bd)).mono (by norm_num) (by norm_num)
theorem Sp_rp {u : Pol} {a : ℕ} (h : Uv u a) : Rp 2 (Sp u) (sq1 a) := by
  rw [sq1]; simp only [r_add, r_sub, r_mul, of_eq]
  refine Rp.of_sub ?_ (Sp_bd h) (by norm_num)
  simp only [Sp, map_sub, map_mul, Ev_n, h.pl.e]
  push_cast; ring
/-- `T² Δ - 1` -/
theorem rsT_ba {t d : Pol} {T D uR : ℕ} (ht : Rp 3 t T) (hd : Rp 3 d D) (bt : Bd t 3 (2^48)) (bd : Bd d 3 (2^49)) (hu : uR ≤ 2^150) :
    Ba 9 (t * t * d - C (uR : ℤ)) (rsT uR T D) := by
  have h := (ht.mul ht bt bt (by norm_num)).mul hd (bt.mul bt) bd (by norm_num)
  rw [rsT]; simp only [r_add, r_sub, r_shl, of_eq]
  refine Ba.of_sub (by norm_num) ((((bt.mul bt).mul bd).sub (Bd.c uR)).mono (by norm_num) le_rfl) (by omega) ?_
  rw [Rp] at h; push_cast; rw [h, map_sub, Ev_n]; ring
/-- the residual of the radial derivative -/
theorem rsA_ba {wd kp : ℕ} (w0 : 0 < wd) (hw : wd ≤ 44) (hkp : kp ≤ 40) {t n v : Pol} {T N V z : ℕ} (ht : Rp 3 t T) (hn : Rp 7 n N) (hv : Rp 6 v V) (bt : Bd t 3 (2^48)) (bn : Bd n 7 (2^162)) (bv : Bd v 6 (2^96)) (hz : Gd wd z) :
    Ba 10 (v * Tw wd z * C ((40000 : ℕ) : ℤ) * C (2^kp) - t * n) (rsA kp wd T N V z) := by
  have b2 : Bd (Tw wd z) 3 (60 * 2^43) := (Tw_bd w0 z).mono le_rfl (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have b3 : Bd (C (2^kp)) 0 (2^40) := (Bd.C _).mono le_rfl (by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_right (by norm_num) hkp)
  have h := hv.mul (hz.unw w0 (by omega)) bv b2 (by norm_num)
  have k := ht.mul hn bt bn (by norm_num)
  rw [rsA]; simp only [r_add, r_sub, r_shl, r_mul, of_eq, QQ_eq]
  refine Ba.of_sub (by norm_num) (((((bv.mul b2).mul (Bd.c _)).mul b3).sub (bt.mul bn)).mono (by norm_num) le_rfl) (by norm_num) ?_
  rw [Rp] at h k; push_cast; rw [h, k]
  simp only [map_sub, map_mul, ev_C]
  push_cast; ring
theorem nu3_rp {x1 x2 x3 m1 m2 m3 : Pol} {X1 X2 X3 M1 M2 M3 : ℕ} (hx1 : Pl x1 X1) (hx2 : Pl x2 X2) (hx3 : Pl x3 X3) (b1 : Bd x1 1 40000) (b2 : Bd x2 1 40000) (b3 : Bd x3 1 40000)
    (h1 : Rp 6 m1 M1) (h2 : Rp 6 m2 M2) (h3 : Rp 6 m3 M3) (k1 : Bd m1 6 (2^143)) (k2 : Bd m2 6 (2^143)) (k3 : Bd m3 6 (2^143)) :
    Rp 7 (x1 * m1 + (x2 * m2 + x3 * m3)) (nu3 X1 X2 X3 M1 M2 M3) ∧ Bd (x1 * m1 + (x2 * m2 + x3 * m3)) 7 (2^162) := by
  have b : Bd (x1 * m1 + (x2 * m2 + x3 * m3)) 7 (2^162) := ((b1.mul k1).add ((b2.mul k2).add (b3.mul k3))).mono (by norm_num) (by norm_num)
  refine ⟨?_, b⟩
  rw [nu3]; simp only [r_add, r_sub, r_shl, r_mul, of_eq]
  refine Rp.of_sub ?_ b (by norm_num)
  rw [Rp] at h1 h2 h3; rw [Pl] at hx1 hx2 hx3; push_cast; rw [h1, h2, h3, hx1, hx2, hx3]
  simp only [map_add, map_mul]; ring

/-! ### The polynomial `H` -/
/-- the coefficients of `± SH H(u/Q)` -/
def h0 : ℕ := 0x345365176506f3ae28bd2d6d9000000
def h1 : ℕ := 0x3b897ed138f799ce6cebe5500000
def h2 : ℕ := 0x1a32a4e6a2eb23d73c54e0000
def h3 : ℕ := 0x5df04bcc687d8e27bc000
def h4 : ℕ := 0xb79a89f4f77bbb000
def h5 : ℕ := 0xbb0bfd4eca400
def h6 : ℕ := 0x4e040dcc0
def Hpn (u : ℕ) : ℕ := (((h5 * u * u + h3) * u) * u + h1) * u
def Hnn (u : ℕ) : ℕ := (((((h6 * u * u) + h4) * u) * u + h2) * u) * u + h0
theorem Hp_eq (u : ℕ) : Hp u = Hpn u := by
  have : Hp u = ((((((0 * u + 0) * u + h5) * u + 0) * u + h3) * u + 0) * u + h1) * u + 0 := rfl
  rw [this, Hpn]; ring
theorem Hn_eq (u : ℕ) : Hn u = Hnn u := by
  have : Hn u = ((((((0 * u + h6) * u + 0) * u + h4) * u + 0) * u + h2) * u + 0) * u + h0 := rfl
  rw [this, Hnn]; ring
noncomputable def HpP (u : Pol) : Pol := (((C (h5 : ℤ) * u * u + C (h3 : ℤ)) * u) * u + C (h1 : ℤ)) * u
noncomputable def HnP (u : Pol) : Pol := (((((C (h6 : ℤ) * u * u) + C (h4 : ℤ)) * u) * u + C (h2 : ℤ)) * u) * u + C (h0 : ℤ)
theorem HpP_pl {u : Pol} {a : ℕ} (h : Uv u a) : Pl (HpP u) (Hp a) ∧ Bd (HpP u) 5 (840*10^36) := by
  refine ⟨?_, ((((((((Bd.c h5).mul h.bd).mul h.bd).add (Bd.c h3)).mul h.bd).mul h.bd).add (Bd.c h1)).mul h.bd).mono (by norm_num) (by unfold h5 h3 h1; norm_num)⟩
  rw [Hp_eq, Pl, HpP, Hpn]; simp only [map_add, map_mul, Ev_n, h.pl.e]; push_cast; rfl
theorem HnP_pl {u : Pol} {a : ℕ} (h : Uv u a) : Pl (HnP u) (Hn a) ∧ Bd (HnP u) 6 (840*10^36) := by
  refine ⟨?_, ((((((((((Bd.c h6).mul h.bd).mul h.bd).add (Bd.c h4)).mul h.bd).mul h.bd).add (Bd.c h2)).mul h.bd).mul h.bd).add (Bd.c h0)).mono (by norm_num) (by unfold h6 h4 h2 h0; norm_num)⟩
  rw [Hn_eq, Pl, HnP, Hnn]; simp only [map_add, map_mul, Ev_n, h.pl.e]; push_cast; rfl
/-- `SH Q H(u_1) (1 + u_1 - u_2 - u_3)` -/
noncomputable def GpP (u1 u2 u3 : Pol) : Pol := HpP u1 * (C ((40000 : ℕ) : ℤ) + u1) + HnP u1 * (u2 + u3)
noncomputable def GnP (u1 u2 u3 : Pol) : Pol := HnP u1 * (C ((40000 : ℕ) : ℤ) + u1) + HpP u1 * (u2 + u3)
theorem Bd.add' {p q : Pol} {d M e N k L : ℕ} (h : Bd p d M) (g : Bd q e N) (hd : Max.max d e ≤ k) (hL : M + N ≤ L) : Bd (p + q) k L := (h.add g).mono hd hL
theorem GP_pl {u1 u2 u3 : Pol} {a1 a2 a3 : ℕ} (k1 : Uv u1 a1) (k2 : Uv u2 a2) (k3 : Uv u3 a3) :
    (Pl (GpP u1 u2 u3) (Gp a1 a2 a3) ∧ Bd (GpP u1 u2 u3) 7 (1344*10^41)) ∧ (Pl (GnP u1 u2 u3) (Gn a1 a2 a3) ∧ Bd (GnP u1 u2 u3) 7 (1344*10^41)) := by
  obtain ⟨p, bp⟩ := HpP_pl k1; obtain ⟨n, bn⟩ := HnP_pl k1
  refine ⟨⟨(p.mul ((Pl.const 40000).add k1.pl)).add (n.mul (k2.pl.add k3.pl)),
      (bp.mul ((Bd.c _).add k1.bd)).add' (bn.mul (k2.bd.add k3.bd)) (by norm_num) (by norm_num)⟩,
    ⟨(n.mul ((Pl.const 40000).add k1.pl)).add (p.mul (k2.pl.add k3.pl)),
      (bn.mul ((Bd.c _).add k1.bd)).add' (bp.mul (k2.bd.add k3.bd)) (by norm_num) (by norm_num)⟩⟩
/-- the sum over the three edges with weights -/
noncomputable def GsP (u1 u2 u3 : Pol) (l1 l2 l3 : ℕ) : Pol :=
  (C (l1 : ℤ) * GpP u1 u2 u3 + (C (l2 : ℤ) * GpP u2 u3 u1 + C (l3 : ℤ) * GpP u3 u1 u2)) - (C (l1 : ℤ) * GnP u1 u2 u3 + (C (l2 : ℤ) * GnP u2 u3 u1 + C (l3 : ℤ) * GnP u3 u1 u2))
theorem Gs_rp {u1 u2 u3 : Pol} {a1 a2 a3 l1 l2 l3 : ℕ} (k1 : Uv u1 a1) (k2 : Uv u2 a2) (k3 : Uv u3 a3) (j1 : l1 ≤ 2^45) (j2 : l2 ≤ 2^45) (j3 : l3 ≤ 2^45) :
    Rp 7 (GsP u1 u2 u3 l1 l2 l3) (Nat.sub (Nat.add (Nat.add (Nat.mul l1 (Gp a1 a2 a3)) (Nat.add (Nat.mul l2 (Gp a2 a3 a1)) (Nat.mul l3 (Gp a3 a1 a2)))) (of 7))
      (Nat.add (Nat.mul l1 (Gn a1 a2 a3)) (Nat.add (Nat.mul l2 (Gn a2 a3 a1)) (Nat.mul l3 (Gn a3 a1 a2))))) ∧
    Ba 7 (GsP u1 u2 u3 l1 l2 l3) (Nat.sub (Nat.add (Nat.add (Nat.mul l1 (Gp a1 a2 a3)) (Nat.add (Nat.mul l2 (Gp a2 a3 a1)) (Nat.mul l3 (Gp a3 a1 a2)))) (Nat.shiftLeft (Jd 7) 243))
      (Nat.add (Nat.mul l1 (Gn a1 a2 a3)) (Nat.add (Nat.mul l2 (Gn a2 a3 a1)) (Nat.mul l3 (Gn a3 a1 a2))))) ∧
    Bd (GsP u1 u2 u3 l1 l2 l3) 7 (6 * (2^45*(1344*10^41))) := by
  obtain ⟨⟨p1, b1⟩, ⟨n1, c1⟩⟩ := GP_pl k1 k2 k3
  obtain ⟨⟨p2, b2⟩, ⟨n2, c2⟩⟩ := GP_pl k2 k3 k1
  obtain ⟨⟨p3, b3⟩, ⟨n3, c3⟩⟩ := GP_pl k3 k1 k2
  have b : Bd (GsP u1 u2 u3 l1 l2 l3) 7 (6 * (2^45*(1344*10^41))) := by
    have w {q : Pol} {l : ℕ} (hq : Bd q 7 (1344*10^41)) (hl : l ≤ 2^45) : Bd (C (l : ℤ) * q) 7 (2^45*(1344*10^41)) :=
      ((Bd.c l).mul hq).mono (by norm_num) (Nat.mul_le_mul_right _ hl)
    exact (((w b1 j1).add ((w b2 j2).add (w b3 j3))).sub ((w c1 j1).add ((w c2 j2).add (w c3 j3)))).mono (by norm_num) (by norm_num)
  have P := ((Pl.const l1).mul p1).add (((Pl.const l2).mul p2).add ((Pl.const l3).mul p3))
  have N := ((Pl.const l1).mul n1).add (((Pl.const l2).mul n2).add ((Pl.const l3).mul n3))
  rw [Pl] at P N
  refine ⟨?_, ?_, b⟩
  · rw [r_sub _ (Nat.add (Nat.mul l1 (Gn a1 a2 a3)) _), r_add _ (of 7), of_eq]
    refine Rp.of_sub ?_ b (by norm_num)
    rw [Nat.cast_add, P, N, GsP, map_sub]; push_cast; ring
  · rw [r_sub _ (Nat.add (Nat.mul l1 (Gn a1 a2 a3)) _), r_add _ (Nat.shiftLeft (Jd 7) 243), r_shl]
    refine Ba.of_sub (by norm_num) b (by norm_num) ?_
    rw [Nat.cast_add, P, N, GsP, map_sub]; push_cast; ring
end P24.PriceCalc
