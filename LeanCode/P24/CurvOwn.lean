import P24.CurvTest
import P24.CurvSup

/-! # The seven tests at a corner, with real numbers -/
namespace P24.Curv
open T24.Curv (MM N1 ge0 ifz f13 K4 Cst Iv both)

/-- what is known about the data of an interval -/
structure IvOK (I : Iv) where
  (L0 H0 L1 H1 L2 H2 : ℤ)
  l0 : Re (Iv.l0 I) L0 50
  h0 : Re (Iv.h0 I) H0 50
  l1 : Re (Iv.l1 I) L1 50
  h1 : Re (Iv.h1 I) H1 50
  l2 : Re (Iv.l2 I) L2 50
  h2 : Re (Iv.h2 I) H2 50
  hh : Iv.h0 I ≤ 2^50
  he : (H0 : ℤ) = Iv.h0 I
  hk : Iv.kh I ≤ 2^60
  hv : Iv.v I ≤ 2^30
/-- three numbers in the ranges of `H, H', H''` -/
def Rg {I : Iv} (o : IvOK I) (p0 p1 p2 : ℝ) : Prop :=
  ((o.L0:ℝ) ≤ 2^24*p0 ∧ 2^24*p0 ≤ o.H0) ∧ ((o.L1:ℝ) ≤ 2^24*p1 ∧ 2^24*p1 ≤ o.H1) ∧ ((o.L2:ℝ) ≤ 2^24*p2 ∧ 2^24*p2 ≤ o.H2)

/-- the seven inequalities at a point; `w` are the squared side lengths, `c` the bounds of second derivatives -/
structure OwnR (I : Iv) (o : IvOK I) (c0 c1 c2 c3 c4 c5 r wx wy wz x y z : ℝ) : Prop where
  tx : 0 ≤ c0 * (r * (3 * Dl x y z - r^2) / 2) - (y*z - x)
  ty : 0 ≤ c1 * (r/2) * (3 * (Dl x y z * (1 - y^2)^2) - r^2 * (1 - y^2)^2) - pN2 x y z - (3/4 * (c1 * r) * wy + 5/8 * (wx + wy + wz))
  tz : 0 ≤ c2 * (r/2) * (3 * (Dl x y z * (1 - z^2)^2) - r^2 * (1 - z^2)^2) - pN2 x z y - (3/4 * (c2 * r) * wz + 5/8 * (wx + wy + wz))
  ex : ∀ p0 p1 p2, Rg o p0 p1 p2 → 0 ≤ c3 * (r^3 * (5 * Dl x y z - 3 * r^2) / 2) + (p2 * pF4 x y z + 2 * p1 * pG4 x y z + p0 * pH4 x y z) - (Iv.kh I : ℝ)/2^27 * (wx + wy + wz)
  ey : ∀ p, (o.L0:ℝ) ≤ 2^24*p → 2^24*p ≤ (Iv.h0 I : ℝ) → 0 ≤ c4 * (r^3 * (5 * Dl x y z - 3 * r^2) / 2) + p * pQ3 x y z - 9/8 * ((Iv.h0 I : ℝ)/2^24) * (wx + wy + wz)
  ez : ∀ p, (o.L0:ℝ) ≤ 2^24*p → 2^24*p ≤ (Iv.h0 I : ℝ) → 0 ≤ c5 * (r^3 * (5 * Dl x y z - 3 * r^2) / 2) + p * pQ3 x z y - 9/8 * ((Iv.h0 I : ℝ)/2^24) * (wx + wy + wz)
  ax : 0 ≤ r * pN5 x y z - 5/8 * r * (wx + wy + wz) - (Iv.v I : ℝ)/2^9 * (((1 + x)^2 * Dl x y z^2 + r^2 * ((1 + x)^2 * Dl x y z)) + 15/8 * (wx + wy + wz))

def Dz (x y z : ℤ) : ℤ := 10000^3 + 2*(x*(y*z)) - 10000*(x^2 + y^2 + z^2)

theorem scale0 {K e v : ℝ} (hK : 0 < K) (h : 0 ≤ v) (e1 : v = K * e) : 0 ≤ e := by
  rw [e1] at h; exact nonneg_of_mul_nonneg_right h hK

theorem own_real {I : Iv} (o : IvOK I) {h R d t3 t5 u3 sw wx wy wz x y z a b c s t n : ℕ}
    (hR : R ≤ 2^12) (hx : x ≤ 10000) (hy : y ≤ 10000) (hz : z ≤ 10000) (w1 : wy ≤ 2^28) (w2 : wz ≤ 2^28) (w3 : sw ≤ 2^30) (hw : sw = wx + wy + wz)
    (hd : Re d (Dz x y z) 46) (h3 : Re t3 ((R:ℤ) * (3*2^24 * Dz x y z - 10000^3 * R^2)) 100) (h5 : Re t5 ((R:ℤ)^3 * (5*2^24 * Dz x y z - 3*10000^3 * R^2)) 130)
    (hu : Re u3 (Dz x y z * (2^24 * Dz x y z + 10000^3 * (R:ℤ)^2)) 120)
    (ha : Re a ((y:ℤ)*z - 10000*x) 30) (hb : Re b ((x:ℤ)*z - 10000*y) 30) (hc : Re c ((x:ℤ)*y - 10000*z) 30)
    (hs : Re s ((10000:ℤ)^2 - y^2) 30) (ht : Re t ((10000:ℤ)^2 - z^2) 30) (hn : Re n (10000 + (x:ℤ) - y - z) 16)
    (g : T24.Curv.own K4 I h R d t3 t5 u3 sw wy wz x y z a b c s t n = true) :
    OwnR I o ((f13 h 0 : ℝ)/64) ((f13 h 13 : ℝ)/64) ((f13 h 26 : ℝ)/64) ((f13 h 39 : ℝ)/64) ((f13 h 52 : ℝ)/64) ((f13 h 65 : ℝ)/64) ((R:ℝ)/2^12)
      ((wx:ℝ)/10000^2) ((wy:ℝ)/10000^2) ((wz:ℝ)/10000^2) ((x:ℝ)/10000) ((y:ℝ)/10000) ((z:ℝ)/10000) := by
  unfold T24.Curv.own at g
  simp only [both_iff] at g
  obtain ⟨⟨g1, g2, g3⟩, g4, ⟨g5, g6⟩, g7⟩ := g
  have nx : Re x (x:ℤ) 14 := Re.nat (hx.trans (by norm_num))
  have ny : Re y (y:ℤ) 14 := Re.nat (hy.trans (by norm_num))
  have nz : Re z (z:ℤ) 14 := Re.nat (hz.trans (by norm_num))
  have r1 : R * wy ≤ 2^40 := (Nat.mul_le_mul hR w1).trans (by norm_num)
  have r2 : R * wz ≤ 2^40 := (Nat.mul_le_mul hR w2).trans (by norm_num)
  have q1 := Int.cast_nonneg (R := ℝ) (tOwn_z (f13_le h 0) h3 ha g1)
  have q2 := Int.cast_nonneg (R := ℝ) (tOff_z (f13_le h 13) h3 r1 w3 hd (hc.mul hb) hc hs nx ny g2)
  have q3 := Int.cast_nonneg (R := ℝ) (tOff_z (f13_le h 26) h3 r2 w3 hd (hb.mul hc) hb ht nx nz g3)
  have q7 := Int.cast_nonneg (R := ℝ) (aOwn_z o.hv hR hu w3 hd hn ha ((ny.add nz).congr rfl (by norm_num)) ((k0.add nx).congr rfl (by norm_num)) g7)
  have l4 := eOwn_z (f13_le h 39) h5 o.l0 o.h0 o.l1 o.h1 o.l2 o.h2 o.hk w3 hd hn ha g4
  have l5 := eOff_z (f13_le h 52) h5 o.l0 o.hh w3 hd hn hb g5
  have l6 := eOff_z (f13_le h 65) h5 o.l0 o.hh w3 hd hn hc g6
  subst hw
  generalize f13 h 0 = C0 at *; generalize f13 h 13 = C1 at *; generalize f13 h 26 = C2 at *
  generalize f13 h 39 = C3 at *; generalize f13 h 52 = C4 at *; generalize f13 h 65 = C5 at *
  constructor
  · refine scale0 (K := 10000^3*2^43) (by positivity) q1 ?_
    unfold Dz Dl; push_cast; field_simp; ring
  · refine scale0 (K := 10000^7*2^43) (by positivity) q2 ?_
    unfold Dz pN2 Dl; push_cast; field_simp; ring
  · refine scale0 (K := 10000^7*2^43) (by positivity) q3 ?_
    unfold Dz pN2 Dl; push_cast; field_simp; ring
  · intro p0 p1 p2 hp
    refine scale0 (K := 10000^7*2^67) (by positivity) (l4 _ _ _ hp.1 hp.2.1 hp.2.2) ?_
    unfold Dz pF4 pG4 pH4 nn Dl; push_cast; field_simp; ring
  · intro p h1 h2
    refine scale0 (K := 10000^5*2^67) (by positivity) (l5 _ h1 h2) ?_
    unfold Dz pQ3 nn Dl; push_cast; field_simp; ring
  · intro p h1 h2
    refine scale0 (K := 10000^5*2^67) (by positivity) (l6 _ h1 h2) ?_
    unfold Dz pQ3 nn Dl; push_cast; field_simp; ring
  · refine scale0 (K := 10000^8*2^33) (by positivity) q7 ?_
    unfold Dz pN5 nn Dl; push_cast; field_simp; ring
end P24.Curv
