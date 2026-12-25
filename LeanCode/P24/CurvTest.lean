import P24.CurvRe

/-! # The seven tests at one corner as inequalities between real numbers -/
namespace P24.Curv
open T24.Curv (MM N1 ge0 ifz f13 K4 Cst Iv)

theorem kN : Re N1 (-(1:ℕ)) 0 := Re.neg N1_eq (by norm_num)
theorem kN2 : Re (Nat.sub MM 2) (-(2:ℕ)) 1 := Re.neg (by decide +kernel) (by norm_num)
theorem k0 : Re (Cst.u K4) (10000:ℕ) 14 := (Re.nat (a := 10000) (by norm_num))
theorem k02 : Re (Cst.u2 K4) ((10000^2:ℕ):ℤ) 27 := (Re.nat (a := 10000^2) (by norm_num))
theorem k04 : Re (Cst.u4 K4) ((10000^4:ℕ):ℤ) 54 := (Re.nat (a := 10000^4) (by norm_num))
theorem k1 : Re (Cst.c1 K4) (-((2^43*10000 : ℕ):ℤ)) 57 := Re.neg (by decide +kernel) (by norm_num)
theorem k2 : Re (Cst.c2 K4) ((2^43*10000 : ℕ):ℤ) 57 := (Re.nat (a := 2^43*10000) (by norm_num))
theorem k3 : Re (Cst.c3 K4) (-((6*2^22*10000^5 : ℕ):ℤ)) 92 := Re.neg (by decide +kernel) (by norm_num)
theorem k4 : Re (Cst.c4 K4) (-((5*2^40*10000^5 : ℕ):ℤ)) 110 := Re.neg (by decide +kernel) (by norm_num)
theorem k5 : Re (Cst.c5 K4) (-((9*2^40*10000^3 : ℕ):ℤ)) 84 := Re.neg (by decide +kernel) (by norm_num)
theorem k6 : Re (Cst.c6 K4) (-((2^40*10000^5 : ℕ):ℤ)) 107 := Re.neg (by decide +kernel) (by norm_num)
theorem k7 : Re (Cst.c7 K4) ((2^21*10000^4 : ℕ):ℤ) 75 := (Re.nat (a := 2^21*10000^4) (by norm_num))
theorem k8 : Re (Cst.c8 K4) (-((5*2^18*10000^6 : ℕ):ℤ)) 101 := Re.neg (by decide +kernel) (by norm_num)
theorem k9 : Re (Cst.c9 K4) ((120*2^18*10000^6 : ℕ):ℤ) 105 := (Re.nat (a := 120*2^18*10000^6) (by norm_num))

variable {C R d t3 t5 u3 sw rw p x y a b c s n l h l0 h0 l1 h1 l2 h2 kh V yz t : ℕ}
  {D T3 T5 U3 X Y A B C' S N L H L0 H0 L1 H1 L2 H2 YZ T : ℤ}

theorem tOwn_z (hC : C ≤ 2^13) (ht : Re t3 T3 100) (ha : Re a A 30) (g : T24.Curv.tOwn K4 C t3 a = true) :
    0 ≤ (C:ℤ) * T3 - 2^43*10000 * A := by
  have := ge0_sound (((Re.nat hC).mul ht).add (k1.mul ha)) (by norm_num) g
  push_cast at this; linarith
theorem tOff_z (hC : C ≤ 2^13) (ht : Re t3 T3 100) (hR : rw ≤ 2^40) (hw : sw ≤ 2^30) (hd : Re d D 46) (hp : Re p (C' * B) 60) (hc : Re c C' 30) (hs : Re s S 30)
    (hx : Re x X 14) (hy : Re y Y 14) (g : T24.Curv.tOff K4 C t3 rw sw d p c s x y = true) :
    0 ≤ (C:ℤ) * (T3 * S^2 - 6*2^22*10000^5 * rw) + 2^43*10000 * ((2*Y*C' + X*S)*D - C'*B*S) - 5*2^40*10000^5*sw := by
  have := ge0_sound (((Re.nat hC).mul ((ht.mul (hs.mul hs)).add (k3.mul (Re.nat hR)))).add
    ((k2.mul (((((Re.nat (a := 2) (k := 1) (by norm_num)).mul hy).mul hc |>.add (hx.mul hs)).mul hd).add (kN.mul (hp.mul hs)))).add (k4.mul (Re.nat hw)))) (by norm_num) g
  push_cast at this; linarith
theorem lh_le {v a b : ℤ} {H : ℝ} (r1 : (a:ℝ) ≤ H) (r2 : H ≤ b) : (((if 0 ≤ v then v * a else v * b : ℤ)) : ℝ) ≤ (v:ℝ) * H := by
  split_ifs with q
  · push_cast; exact mul_le_mul_of_nonneg_left r1 (by exact_mod_cast q)
  · push_cast; exact mul_le_mul_of_nonpos_left r2 (by exact_mod_cast (not_le.mp q).le)
theorem eOff_z (hC : C ≤ 2^13) (ht : Re t5 T5 130) (hl : Re l L 50) (hh : h ≤ 2^50) (hw : sw ≤ 2^30) (hd : Re d D 46) (hn : Re n N 16) (hb : Re b B 30)
    (g : T24.Curv.eOff K4 C t5 l h sw d n b = true) (P : ℝ) (r1 : (L:ℝ) ≤ P) (r2 : P ≤ h) :
    0 ≤ (C:ℝ) * (T5 * 10000^2) + 2^43 * (((2*B + 10000*N)*D + 3*(N*B^2)) * P) - 9*2^40*10000^3*(h*sw) := by
  have := ge0_sound (((Re.nat hC).mul (ht.mul k02)).add (((Re.nat (a := 8796093022208) (k := 43) (by norm_num)).mul
    (re_lh (((((Re.nat (a := 2) (k := 1) (by norm_num)).mul hb).add (k0.mul hn)).mul hd).add ((Re.nat (a := 3) (k := 2) (by norm_num)).mul (hn.mul (hb.mul hb)))) hl (Re.nat hh) (by norm_num))).add
    (k5.mul ((Re.nat hh).mul (Re.nat hw))))) (by norm_num) g
  have m := lh_le (v := (((2:ℕ):ℤ) * B + ((10000:ℕ):ℤ) * N) * D + ((3:ℕ):ℤ) * (N * (B * B))) (b := (h:ℤ)) r1 (by push_cast; exact r2)
  generalize (if 0 ≤ (((2:ℕ):ℤ) * B + ((10000:ℕ):ℤ) * N) * D + ((3:ℕ):ℤ) * (N * (B * B)) then _ else _) = q at this m
  have t := Int.cast_nonneg (R := ℝ) this
  push_cast at t m; linarith
theorem eOwn_z {I : Iv} (hC : C ≤ 2^13) (ht : Re t5 T5 130) (hl0 : Re (Iv.l0 I) L0 50) (hh0 : Re (Iv.h0 I) H0 50) (hl1 : Re (Iv.l1 I) L1 50) (hh1 : Re (Iv.h1 I) H1 50)
    (hl2 : Re (Iv.l2 I) L2 50) (hh2 : Re (Iv.h2 I) H2 50) (hk : Iv.kh I ≤ 2^60) (hw : sw ≤ 2^30) (hd : Re d D 46) (hn : Re n N 16) (ha : Re a A 30)
    (g : T24.Curv.eOwn K4 I C t5 sw d n a = true) (P0 P1 P2 : ℝ) (r0 : (L0:ℝ) ≤ P0 ∧ P0 ≤ H0) (r1 : (L1:ℝ) ≤ P1 ∧ P1 ≤ H1) (r2 : (L2:ℝ) ≤ P2 ∧ P2 ≤ H2) :
    0 ≤ (C:ℝ) * (T5 * 10000^4) + 2^43 * (N*D^2 * P2 + 2*10000*D*(D - N*A) * P1 + 10000^2*((10000*N - 2*A)*D + 3*(N*A^2)) * P0) - 2^40*10000^5*(Iv.kh I*sw) := by
  have := ge0_sound (((Re.nat hC).mul (ht.mul k04)).add (((Re.nat (a := 8796093022208) (k := 43) (by norm_num)).mul
    (((re_lh (hn.mul (hd.mul hd)) hl2 hh2 (by norm_num)).add
      (re_lh ((((Re.nat (a := 2) (k := 1) (by norm_num)).mul k0).mul hd).mul (hd.add (kN.mul (hn.mul ha)))) hl1 hh1 (by norm_num))).add
      (re_lh (k02.mul ((((k0.mul hn).add (kN2.mul ha)).mul hd).add ((Re.nat (a := 3) (k := 2) (by norm_num)).mul (hn.mul (ha.mul ha))))) hl0 hh0 (by norm_num)))).add
    (k6.mul ((Re.nat hk).mul (Re.nat hw))))) (by norm_num) g
  have m2 := lh_le (v := N * (D * D)) r2.1 r2.2
  have m1 := lh_le (v := ((2:ℕ):ℤ) * ((10000:ℕ):ℤ) * D * (D + -((1:ℕ):ℤ) * (N * A))) r1.1 r1.2
  have m0 := lh_le (v := ((10000^2:ℕ):ℤ) * ((((10000:ℕ):ℤ) * N + -((2:ℕ):ℤ) * A) * D + ((3:ℕ):ℤ) * (N * (A * A)))) r0.1 r0.2
  generalize (if 0 ≤ N * (D * D) then _ else _) = q2 at this m2
  generalize (if 0 ≤ ((2:ℕ):ℤ) * ((10000:ℕ):ℤ) * D * (D + -((1:ℕ):ℤ) * (N * A)) then _ else _) = q1 at this m1
  generalize (if 0 ≤ ((10000^2:ℕ):ℤ) * ((((10000:ℕ):ℤ) * N + -((2:ℕ):ℤ) * A) * D + ((3:ℕ):ℤ) * (N * (A * A))) then _ else _) = q0 at this m0
  have t := Int.cast_nonneg (R := ℝ) this
  push_cast at t m0 m1 m2; linarith
theorem aOwn_z (hV : V ≤ 2^30) (hR : R ≤ 2^12) (hu : Re u3 U3 120) (hw : sw ≤ 2^30) (hd : Re d D 46) (hn : Re n N 16) (ha : Re a A 30) (hy : Re yz YZ 15) (hT : Re t T 15)
    (g : T24.Curv.aOwn K4 V R u3 sw d n a yz t = true) :
    0 ≤ (R:ℤ) * (2^21*10000^4 * (YZ*D - N*A*T) - 5*2^18*10000^6*sw) - V*(T^2*U3 + 120*2^18*10000^6*sw) := by
  have := ge0_sound (((Re.nat hR).mul ((k7.mul ((hy.mul hd).add (kN.mul ((hn.mul ha).mul hT)))).add (k8.mul (Re.nat hw)))).add
    (kN.mul ((Re.nat hV).mul (((hT.mul hT).mul hu).add (k9.mul (Re.nat hw)))))) (by norm_num) g
  push_cast at this; linarith
end P24.Curv
