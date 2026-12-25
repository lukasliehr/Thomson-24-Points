import P24.PriceCalcDig
/-!
# Soundness of the positivity test for polynomials of degree 3 on a box

Numbers with sign are residues modulo `2^2048`; `Rz a z B`: `a` stands for the integer `z` with `|z| ≤ B`.
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset P24.PC
structure Rz (a : ℕ) (z : ℤ) (B : ℕ) : Prop where
  c : (a : ℤ) ≡ z [ZMOD ((2^2048 : ℕ) : ℤ)]
  b : |z| ≤ B
theorem rd_modEq (L a : ℕ) : ((rd L a : ℕ) : ℤ) ≡ a [ZMOD ((2^L : ℕ) : ℤ)] := by
  rw [rd_eq', Int.natCast_mod]; exact Int.mod_modEq _ _
where rd_eq' : rd L a = a % 2^L := by rw [rd, r_and, r_sub, r_pw, Nat.and_two_pow_sub_one_eq_mod]
variable {a b : ℕ} {y z : ℤ} {A B : ℕ}
theorem Rz.mono (h : Rz a z A) {C : ℕ} (k : A ≤ C) : Rz a z C := ⟨h.c, h.b.trans (by exact_mod_cast k)⟩
theorem Rz.nat (h : a ≤ A) : Rz a a A := ⟨Int.ModEq.refl _, by rw [Nat.abs_cast]; exact_mod_cast h⟩
theorem Rz.add (h : Rz a y A) (k : Rz b z B) : Rz (Nat.add a b) (y + z) (A + B) :=
  ⟨by rw [r_add, Nat.cast_add]; exact h.c.add k.c, (abs_add_le _ _).trans (by push_cast; exact add_le_add h.b k.b)⟩
theorem Rz.mul (h : Rz a y A) (k : Rz b z B) : Rz (Nat.mul a b) (y * z) (A * B) :=
  ⟨by rw [r_mul, Nat.cast_mul]; exact h.c.mul k.c, by rw [abs_mul]; push_cast; exact mul_le_mul h.b k.b (abs_nonneg _) (Nat.cast_nonneg _)⟩
theorem Rz.mB (h : Rz a y A) (k : Rz b z B) : Rz (mB a b) (y * z) (A * B) := ⟨(rd_modEq _ _).trans (h.mul k).c, (h.mul k).b⟩
theorem sub_res {N a r : ℕ} {y z : ℤ} (l : r ≤ N) (h : (a : ℤ) ≡ y [ZMOD N]) (k : (r : ℤ) ≡ z [ZMOD N]) : ((a + (N - r) : ℕ) : ℤ) ≡ y - z [ZMOD N] := by
  rw [Nat.cast_add, Nat.cast_sub l, show (a : ℤ) + ((N : ℤ) - r) = (a - r) + N by ring]
  exact Int.add_modEq_right.trans (h.sub k)
theorem rd_le (L a : ℕ) : rd L a < 2^L := by
  rw [rd, r_and, r_sub, r_pw, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
theorem Rz.sB (h : Rz a y A) (k : Rz b z B) : Rz (sB a b) (y - z) (A + B) := by
  refine ⟨?_, (abs_sub _ _).trans (by push_cast; exact add_le_add h.b k.b)⟩
  rw [P24.PC.sB, r_add, r_sub, r_pw]
  exact (rd_modEq _ _).trans (sub_res (rd_le _ _).le h.c ((rd_modEq _ _).trans k.c))
theorem Rz.nn (h : Rz a z A) (hA : A < 2^2047) : nn a = true ↔ 0 ≤ z := by
  have b := h.b
  have hA' : (A : ℤ) < ((2^2047 : ℕ) : ℤ) := by exact_mod_cast hA
  have hz := abs_lt.mp (b.trans_lt hA')
  have c := (rd_modEq 2048 a).trans h.c
  have e : 2^2048 = 2 * 2^2047 := by rw [← pow_succ']
  have r : rd 2048 a < 2^2048 := by
    rw [rd, r_and, r_sub, r_pw, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
  rw [P24.PC.nn, r_beq, r_shr, Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (by positivity)]
  rw [e] at c r
  have p : 0 < 2^2047 := by positivity
  generalize 2^2047 = N at *
  generalize rd 2048 a = d at *
  obtain ⟨q, hq⟩ := (Int.modEq_iff_dvd.mp c)
  push_cast at hq
  clear e hA' h
  have r1 : (d : ℤ) < 2 * N := by exact_mod_cast r
  have p1 : (0 : ℤ) < N := by exact_mod_cast p
  have N2 : (0 : ℤ) ≤ 2 * N := by linarith
  have q1 : -2 < q := by
    by_contra n; have t : q ≤ -2 := by omega
    have u := mul_le_mul_of_nonneg_left t N2
    nlinarith
  have q2 : q < 1 := by
    by_contra n; have t : 1 ≤ q := by omega
    have u := mul_le_mul_of_nonneg_left t N2
    nlinarith
  have : q = 0 ∨ q = -1 := by omega
  rcases this with rfl|rfl <;> constructor <;> intro g <;> omega
theorem Rz.pos (h : Rz a z A) (hA : A + 1 < 2^2047) (g : pos a = true) : 0 < z := by
  have := ((h.sB (Rz.nat (a := 1) (A := 1) le_rfl)).nn hA).mp g
  push_cast at this; omega

/-- a positive definite form -/
structure Pd (a b c d e f : ℤ) : Prop where
  p1 : 0 < a
  p2 : 0 < a * d - b * b
  p3 : 0 < (a * d - b * b) * f + 2 * (b * (c * e)) - (a * (e * e) + d * (c * c))
theorem Pd.form {a b c d e f : ℤ} (h : Pd a b c d e f) {x y z : ℝ} (n : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    0 < a * x^2 + d * y^2 + f * z^2 + 2 * b * (x * y) + 2 * c * (x * z) + 2 * e * (y * z) := by
  have p1 : (0:ℝ) < a := by exact_mod_cast h.p1
  have p2 : (0:ℝ) < a * d - b * b := by exact_mod_cast h.p2
  have p3 : (0:ℝ) < (a * d - b * b) * f + 2 * (b * (c * e)) - (a * (e * e) + d * (c * c)) := by exact_mod_cast h.p3
  generalize (a : ℝ) = a at *; generalize (b : ℝ) = b at *; generalize (c : ℝ) = c at *
  generalize (d : ℝ) = d at *; generalize (e : ℝ) = e at *; generalize (f : ℝ) = f at *
  have key : a * (a * d - b * b) * (a * x^2 + d * y^2 + f * z^2 + 2 * b * (x * y) + 2 * c * (x * z) + 2 * e * (y * z)) =
      (a * d - b * b) * (a * x + b * y + c * z)^2 + ((a * d - b * b) * y + (a * e - b * c) * z)^2 +
        a * ((a * d - b * b) * f + 2 * (b * (c * e)) - (a * (e * e) + d * (c * c))) * z^2 := by ring
  have r : 0 < a * (a * d - b * b) * (a * x^2 + d * y^2 + f * z^2 + 2 * b * (x * y) + 2 * c * (x * z) + 2 * e * (y * z)) := by
    rw [key]
    by_cases z0 : z = 0
    · subst z0
      by_cases y0 : y = 0
      · subst y0
        have x0 : x ≠ 0 := fun k => n ⟨k, rfl, rfl⟩
        have : 0 < (a * d - b * b) * (a * x + b * 0 + c * 0)^2 := by
          have : a * x + b * 0 + c * 0 ≠ 0 := by simpa using ⟨p1.ne', x0⟩
          positivity
        nlinarith [sq_nonneg ((a * d - b * b) * 0 + (a * e - b * c) * 0)]
      · have : 0 < ((a * d - b * b) * y + (a * e - b * c) * 0)^2 := by
          have : (a * d - b * b) * y + (a * e - b * c) * 0 ≠ 0 := by simpa using ⟨p2.ne', y0⟩
          positivity
        have := mul_nonneg p2.le (sq_nonneg (a * x + b * y + c * 0))
        linarith
    · have := mul_pos (mul_pos p1 p3) (show 0 < z^2 by positivity)
      have := mul_nonneg p2.le (sq_nonneg (a * x + b * y + c * z))
      have := sq_nonneg ((a * d - b * b) * y + (a * e - b * c) * z)
      linarith
  exact pos_of_mul_pos_of_pos_left r (mul_pos p1 p2)
where pos_of_mul_pos_of_pos_left {p q : ℝ} (h : 0 < p * q) (k : 0 < p) : 0 < q := (mul_pos_iff_of_pos_left k).mp h
set_option exponentiation.threshold 2100 in
theorem psd_sound {a b c d e f : ℕ} {a' b' c' d' e' f' : ℤ} (ha : Rz a a' (2^680)) (hb : Rz b b' (2^680)) (hc : Rz c c' (2^680)) (hd : Rz d d' (2^680))
    (he : Rz e e' (2^680)) (hf : Rz f f' (2^680)) (h : psd a b c d e f = true) : Pd a' b' c' d' e' f' := by
  rw [psd, r_bt, r_bt] at h
  have m := (ha.mB hd).sB (hb.mB hb)
  have two : Rz 2 2 2 := Rz.nat le_rfl
  have D := ((m.mB hf).add (two.mul (hb.mB (hc.mB he)))).sB ((ha.mB (he.mB he)).add (hd.mB (hc.mB hc)))
  exact ⟨ha.pos (by norm_num) h.1, m.pos (by norm_num) h.2.1, D.pos (by norm_num) h.2.2⟩

/-- an end of an interval, as residue and as integer -/
def End (l m x : ℕ) (X : ℤ) : Prop := (x = sB 0 l ∧ X = -l) ∨ (x = m ∧ X = m)
theorem two_end {p : ℕ → Bool} {l m x : ℕ} {X : ℤ} (h : two p l m = true) (e : End l m x X) : p x = true := by
  rw [two, r_bt] at h
  rcases e with ⟨rfl, _⟩|⟨rfl, _⟩ <;> [exact h.1; exact h.2]
theorem End.rz {l m x : ℕ} {X : ℤ} (e : End l m x X) (hl : l ≤ 16) (hm : m ≤ 16) : Rz x X 16 := by
  rcases e with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
  · have := (Rz.nat (a := 0) (A := 0) le_rfl).sB (Rz.nat hl)
    simpa using this
  · exact Rz.nat hm
/-- an affine function is positive between two points where it is positive -/
theorem aff {l m : ℕ} {t α β : ℝ} (h : ∀ x X, End l m x X → 0 < α + β * (X : ℝ)) (h1 : -(l : ℝ) ≤ t) (h2 : t ≤ m) : 0 < α + β * t := by
  have a := h _ _ (Or.inl ⟨rfl, rfl⟩); have b := h _ _ (Or.inr ⟨rfl, rfl⟩)
  push_cast at a b
  rcases le_total 0 β with k|k
  · nlinarith [mul_le_mul_of_nonneg_left h1 k]
  · nlinarith [mul_le_mul_of_nonpos_left h2 k]
theorem aff' {l m : ℕ} {Q : ℝ → ℝ} (hQ : ∀ t, Q t = Q 0 + (Q 1 - Q 0) * t) (h : ∀ x X, End l m x X → 0 < Q (X : ℝ)) {t : ℝ} (h1 : -(l : ℝ) ≤ t) (h2 : t ≤ m) : 0 < Q t := by
  rw [hQ]; exact aff (fun x X e => by rw [← hQ]; exact h x X e) h1 h2

section
variable {f d1 d2 d3 g1 g2 g3 q12 q13 q23 c111 c112 c113 c122 c123 c133 c222 c223 c233 c333 l1 m1 l2 m2 l3 m3 : ℕ}
  {F D1 D2 D3 G1 G2 G3 Q12 Q13 Q23 C111 C112 C113 C122 C123 C133 C222 C223 C233 C333 : ℤ}
set_option exponentiation.threshold 2100 in
theorem vtx_ends (hf : Rz f F (2^243)) (hd1 : Rz d1 D1 (2^425)) (hd2 : Rz d2 D2 (2^425)) (hd3 : Rz d3 D3 (2^425)) (hg1 : Rz g1 G1 (2^243)) (hg2 : Rz g2 G2 (2^243)) (hg3 : Rz g3 G3 (2^243))
    (hq12 : Rz q12 Q12 (2^243)) (hq13 : Rz q13 Q13 (2^243)) (hq23 : Rz q23 Q23 (2^243)) (h111 : Rz c111 C111 (2^243)) (h112 : Rz c112 C112 (2^243)) (h113 : Rz c113 C113 (2^243))
    (h122 : Rz c122 C122 (2^243)) (h123 : Rz c123 C123 (2^243)) (h133 : Rz c133 C133 (2^243)) (h222 : Rz c222 C222 (2^243)) (h223 : Rz c223 C223 (2^243)) (h233 : Rz c233 C233 (2^243)) (h333 : Rz c333 C333 (2^243))
    (b1 : l1 ≤ 16) (b1' : m1 ≤ 16) (b2 : l2 ≤ 16) (b2' : m2 ≤ 16) (b3 : l3 ≤ 16) (b3' : m3 ≤ 16)
    (h : vtx f d1 d2 d3 g1 g2 g3 q12 q13 q23 c111 c112 c113 c122 c123 c133 c222 c223 c233 c333 l1 m1 l2 m2 l3 m3 = true)
    {x y z : ℕ} {X Y Z : ℤ} (e1 : End l1 m1 x X) (e2 : End l2 m2 y Y) (e3 : End l3 m3 z Z) :
    Pd (F * (96 * D1 + 24 * F) - 96 * (G1 * G1) + X * (F * (6 * C111)) + Y * (F * (2 * C112)) + Z * (F * (2 * C113)))
       (F * (48 * Q12) - 96 * (G1 * G2) + X * (F * (2 * C112)) + Y * (F * (2 * C122)) + Z * (F * C123))
       (F * (48 * Q13) - 96 * (G1 * G3) + X * (F * (2 * C113)) + Y * (F * C123) + Z * (F * (2 * C133)))
       (F * (96 * D2 + 24 * F) - 96 * (G2 * G2) + X * (F * (2 * C122)) + Y * (F * (6 * C222)) + Z * (F * (2 * C223)))
       (F * (48 * Q23) - 96 * (G2 * G3) + X * (F * C123) + Y * (F * (2 * C223)) + Z * (F * (2 * C233)))
       (F * (96 * D3 + 24 * F) - 96 * (G3 * G3) + X * (F * (2 * C133)) + Y * (F * (2 * C233)) + Z * (F * (6 * C333))) := by
  rw [vtx] at h; beta_reduce at h
  have k1 := two_end h e1; beta_reduce at k1
  have k2 := two_end k1 e2; beta_reduce at k2
  have k := two_end k2 e3
  have x1 := e1.rz b1 b1'; have x2 := e2.rz b2 b2'; have x3 := e3.rz b3 b3'
  have n {c : ℕ} : Rz c c c := Rz.nat le_rfl
  have dia {d gg cx cy cz a1 a2 a3 : ℕ} {D GG Cx Cy Cz : ℤ} (hd : Rz d D (2^425)) (hg : Rz gg GG (2^243)) (hx : Rz cx Cx (2^243)) (hy : Rz cy Cy (2^243)) (hz : Rz cz Cz (2^243))
      (s1 : a1 ≤ 6) (s2 : a2 ≤ 6) (s3 : a3 ≤ 6) := (((((hf.mB ((n (c := 96)).mul hd |>.add ((n (c := 24)).mul hf))).sB ((n (c := 96)).mul (hg.mB hg))).add (x1.mB (hf.mB ((n (c := a1)).mul hx)))).add
        (x2.mB (hf.mB ((n (c := a2)).mul hy)))).add (x3.mB (hf.mB ((n (c := a3)).mul hz)))).mono (C := 2^680) (by
          have t1 := Nat.mul_le_mul_right (16 * (2^243 * 2^243)) s1; have t2 := Nat.mul_le_mul_right (16 * (2^243 * 2^243)) s2; have t3 := Nat.mul_le_mul_right (16 * (2^243 * 2^243)) s3
          norm_num at t1 t2 t3 ⊢; omega)
  have off {q g g' : ℕ} {Q G G' : ℤ} (hq : Rz q Q (2^243)) (hg : Rz g G (2^243)) (hg' : Rz g' G' (2^243)) := (hf.mB ((n (c := 48)).mul hq)).sB ((n (c := 96)).mul (hg.mB hg'))
  have o1 := (((off hq12 hg1 hg2).add (x1.mB (hf.mB ((n (c := 2)).mul h112)))).add (x2.mB (hf.mB ((n (c := 2)).mul h122)))).add (x3.mB (hf.mB h123)) |>.mono (C := 2^680) (by norm_num)
  have o2 := (((off hq13 hg1 hg3).add (x1.mB (hf.mB ((n (c := 2)).mul h113)))).add (x2.mB (hf.mB h123))).add (x3.mB (hf.mB ((n (c := 2)).mul h133))) |>.mono (C := 2^680) (by norm_num)
  have o3 := (((off hq23 hg2 hg3).add (x1.mB (hf.mB h123))).add (x2.mB (hf.mB ((n (c := 2)).mul h223)))).add (x3.mB (hf.mB ((n (c := 2)).mul h233))) |>.mono (C := 2^680) (by norm_num)
  have r1 := dia (a1 := 6) (a2 := 2) (a3 := 2) hd1 hg1 h111 h112 h113 (by norm_num) (by norm_num) (by norm_num)
  have r2 := dia (a1 := 2) (a2 := 6) (a3 := 2) hd2 hg2 h122 h222 h223 (by norm_num) (by norm_num) (by norm_num)
  have r3 := dia (a1 := 2) (a2 := 2) (a3 := 6) hd3 hg3 h133 h233 h333 (by norm_num) (by norm_num) (by norm_num)
  beta_reduce at k
  exact psd_sound r1 o1 o2 r2 o3 r3 k
end
end P24.PriceCalc
