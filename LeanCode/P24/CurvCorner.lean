import P24.CurvOwn

/-! # The program `corner` gives the seven inequalities for each of the three angles -/
namespace P24.Curv
open T24.Curv (MM N1 ge0 ifz f13 K4 Cst Iv both)

theorem ku3 : Re (Cst.u3 K4) ((10000^3:ℕ):ℤ) 40 := (Re.nat (a := 10000^3) (by norm_num))
theorem knu : Re (Cst.nu K4) (-((10000:ℕ):ℤ)) 14 := Re.neg (by decide +kernel) (by norm_num)
theorem knu3 : Re (Cst.nu3 K4) (-((10000^3:ℕ):ℤ)) 40 := Re.neg (by decide +kernel) (by norm_num)
theorem knu9 : Re (Cst.nu9 K4) (-((3*10000^3:ℕ):ℤ)) 42 := Re.neg (by decide +kernel) (by norm_num)

/-- the seven inequalities with the hints in `h` -/
def Own {I : Iv} (o : IvOK I) (h R wx wy wz x y z : ℕ) : Prop :=
  OwnR I o ((f13 h 0 : ℝ)/64) ((f13 h 13 : ℝ)/64) ((f13 h 26 : ℝ)/64) ((f13 h 39 : ℝ)/64) ((f13 h 52 : ℝ)/64) ((f13 h 65 : ℝ)/64) ((R:ℝ)/2^12)
      ((wx:ℝ)/10000^2) ((wy:ℝ)/10000^2) ((wz:ℝ)/10000^2) ((x:ℝ)/10000) ((y:ℝ)/10000) ((z:ℝ)/10000)

section
variable {R x y z : ℕ} (hR : R ≤ 2^12) (hx : x ≤ 10000) (hy : y ≤ 10000) (hz : z ≤ 10000)
include hx hy hz
theorem re_d : Re (Nat.mod (Nat.add (Cst.u3 K4) (Nat.add (Nat.mul 2 (Nat.mul x (Nat.mul y z))) (Nat.mul (Cst.nu K4) (Nat.add (Nat.add (Nat.mul x x) (Nat.mul y y)) (Nat.mul z z))))) MM) (Dz x y z) 46 := by
  have nx : Re x (x:ℤ) 14 := Re.nat (hx.trans (by norm_num))
  have ny : Re y (y:ℤ) 14 := Re.nat (hy.trans (by norm_num))
  have nz : Re z (z:ℤ) 14 := Re.nat (hz.trans (by norm_num))
  exact (ku3.add (((Re.nat (a := 2) (k := 1) (by norm_num)).mul (nx.mul (ny.mul nz))).add (knu.mul (((nx.mul nx).add (ny.mul ny)).add (nz.mul nz))))).mod.congr
    (by unfold Dz; push_cast; ring) (by norm_num)
omit hz in
theorem re_s : Re (Nat.sub (Cst.u2 K4) (Nat.mul y y)) ((10000:ℤ)^2 - y^2) 30 := by
  have h : y * y ≤ 10000 * 10000 := Nat.mul_le_mul hy hy
  have e : Cst.u2 K4 = 10000 * 10000 := by decide +kernel
  have := Re.nat (a := 10000*10000 - y*y) (k := 30) ((Nat.sub_le _ _).trans (by norm_num))
  rw [Nat.cast_sub h] at this
  rw [e]; exact this.congr (by push_cast; ring) le_rfl
theorem re_a {p : ℕ} (hp : Re p ((y:ℤ)*z) 28) : Re (Nat.mod (Nat.add p (Nat.mul (Cst.nu K4) x)) MM) ((y:ℤ)*z - 10000*x) 30 :=
  (hp.add (knu.mul (Re.nat (a := x) (k := 14) (hx.trans (by norm_num))))).mod.congr (by push_cast; ring) (by norm_num)
theorem re_n : Re (Nat.mod (Nat.add (Nat.add (Cst.u K4) x) (Nat.mul N1 (Nat.add y z))) MM) (10000 + (x:ℤ) - y - z) 16 :=
  ((k0.add (Re.nat (a := x) (k := 14) (hx.trans (by norm_num)))).add (kN.mul ((Re.nat (a := y) (k := 14) (hy.trans (by norm_num))).add (Re.nat (a := z) (k := 14) (hz.trans (by norm_num)))))).mod.congr (by push_cast; ring) (by norm_num)
end
theorem re_t3 {d R : ℕ} {D : ℤ} (hR : R ≤ 2^12) (hd : Re d D 46) : Re (Nat.mod (Nat.mul R (Nat.add (Nat.mul 50331648 d) (Nat.mul (Cst.nu3 K4) (Nat.mul R R)))) MM) ((R:ℤ) * (3*2^24 * D - 10000^3 * R^2)) 100 :=
  ((Re.nat hR).mul (((Re.nat (a := 50331648) (k := 26) (by norm_num)).mul hd).add (knu3.mul ((Re.nat hR).mul (Re.nat hR))))).mod.congr (by push_cast; ring) (by norm_num)
theorem re_t5 {d R : ℕ} {D : ℤ} (hR : R ≤ 2^12) (hd : Re d D 46) :
    Re (Nat.mod (Nat.mul (Nat.mul R (Nat.mul R R)) (Nat.add (Nat.mul 83886080 d) (Nat.mul (Cst.nu9 K4) (Nat.mul R R)))) MM) ((R:ℤ)^3 * (5*2^24 * D - 3*10000^3 * R^2)) 130 :=
  (((Re.nat hR).mul ((Re.nat hR).mul (Re.nat hR))).mul (((Re.nat (a := 83886080) (k := 27) (by norm_num)).mul hd).add (knu9.mul ((Re.nat hR).mul (Re.nat hR))))).mod.congr (by push_cast; ring) (by norm_num)
theorem re_u3 {d R : ℕ} {D : ℤ} (hR : R ≤ 2^12) (hd : Re d D 46) : Re (Nat.mul d (Nat.add (Nat.mul 16777216 d) (Nat.mul (Cst.u3 K4) (Nat.mul R R)))) (D * (2^24 * D + 10000^3 * (R:ℤ)^2)) 120 :=
  (hd.mul (((Re.nat (a := 16777216) (k := 24) (by norm_num)).mul hd).add (ku3.mul ((Re.nat hR).mul (Re.nat hR))))).congr (by push_cast; ring) (by norm_num)
theorem Dz_c (x y z : ℤ) : Dz x y z = Dz y z x := by unfold Dz; ring
theorem re_p {x y : ℕ} (hx : x ≤ 10000) (hy : y ≤ 10000) : Re (Nat.mul x y) ((x:ℤ)*y) 28 :=
  ((Re.nat (a := x) (k := 14) (hx.trans (by norm_num))).mul (Re.nat (a := y) (k := 14) (hy.trans (by norm_num)))).congr rfl (by norm_num)

theorem corner_real {I J L : Iv} (oI : IvOK I) (oJ : IvOK J) (oL : IvOK L) {R h0 h1 h2 sw x y z : ℕ} (hR : R ≤ 2^12) (hx : x ≤ 10000) (hy : y ≤ 10000) (hz : z ≤ 10000)
    (w0 : Iv.w I ≤ 2^28) (w1 : Iv.w J ≤ 2^28) (w2 : Iv.w L ≤ 2^28) (hw : sw = Iv.w I + Iv.w J + Iv.w L)
    (g : T24.Curv.corner K4 I J L R h0 h1 h2 sw x y z = true) :
    Own oI h0 R (Iv.w I) (Iv.w J) (Iv.w L) x y z ∧ Own oJ h1 R (Iv.w J) (Iv.w L) (Iv.w I) y z x ∧ Own oL h2 R (Iv.w L) (Iv.w I) (Iv.w J) z x y := by
  unfold T24.Curv.corner at g
  beta_reduce at g
  rw [both_iff, both_iff] at g
  obtain ⟨g0, g1, g2⟩ := g
  have hd := re_d hx hy hz
  have a0 := re_a hx hy hz (re_p hy hz)
  have a1 := re_a hy hx hz (re_p hx hz)
  have a2 := re_a hz hx hy (re_p hx hy)
  have w3 : sw ≤ 2^30 := by omega
  refine ⟨own_real oI hR hx hy hz w1 w2 w3 hw hd (re_t3 hR hd) (re_t5 hR hd) (re_u3 hR hd) a0 a1 a2 (re_s hx hy) (re_s hx hz) (re_n hx hy hz) g0, ?_, ?_⟩
  · have hd' := hd; rw [Dz_c] at hd'
    exact own_real oJ hR hy hz hx w2 w0 w3 (by omega) hd' (re_t3 hR hd') (re_t5 hR hd') (re_u3 hR hd') (a1.congr (by ring) le_rfl) (a2.congr (by ring) le_rfl) (a0.congr (by ring) le_rfl)
      (re_s hx hz) (re_s hx hx) ((re_n hy hx hz).congr (by ring) le_rfl) g1
  · have hd' := hd; rw [Dz_c, Dz_c] at hd'
    exact own_real oL hR hz hx hy w0 w1 w3 (by omega) hd' (re_t3 hR hd') (re_t5 hR hd') (re_u3 hR hd') (a2.congr (by ring) le_rfl) (a0.congr (by ring) le_rfl) (a1.congr (by ring) le_rfl)
      (re_s hx hx) (re_s hx hy) ((re_n hz hx hy).congr (by ring) le_rfl) g2
end P24.Curv
