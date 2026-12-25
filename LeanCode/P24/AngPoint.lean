import P24.AngSlab
import P24.AngPick
import P24.AngCell3
import P24.AngFaces
import P24.AngOneC

/-! # The inequality of one face at the true products -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option maxRecDepth 20000
set_option exponentiation.threshold 2000
namespace P24.Ang
open T24.One T24.Nodes P24.Curv P24.CaseGeometry
noncomputable section

/-- a packed side as a function on ℕ -/
def yy (Y : Fin 26 → ℕ) (n : ℕ) : ℝ := if h : n < 26 then (Y ⟨n, h⟩ : ℝ) else 0
theorem yy_eq (Y : Fin 26 → ℕ) {n : ℕ} (h : n < 26) : yy Y n = Y ⟨n, h⟩ := dif_pos h
/-- the part that is moved across the edge, at the node `n` and between two nodes -/
def vr (sg : ℕ) (z : ℕ → ℕ) (n : ℕ) : ℝ := if sg = 0 then (lz z n : ℝ) else -(lz z n : ℝ)
def zv (sg : ℕ) (z : ℕ → ℕ) (n : ℕ) (w : ℝ) : ℝ := (1 - w) * vr sg z n + w * vr sg z (n+1)
theorem zv_neg (z : ℕ → ℕ) (n : ℕ) (w : ℝ) : zv 0 z n w + zv 1 z n w = 0 := by
  unfold zv vr; rw [if_pos rfl, if_neg one_ne_zero, if_pos rfl, if_neg one_ne_zero]; ring

/-- the nodes with positive weight -/
def Us (n : ℕ) (w : ℝ) (p : ℕ) : Prop := p = n ∧ 1 - w ≠ 0 ∨ p = n+1 ∧ w ≠ 0

theorem side_avg {Y : Fin 26 → ℕ} {sg : ℕ} {x z : ℕ → ℕ} {lb m n : ℕ} {w : ℝ} (hx : Gam x) (hn : n ∈ ivs) (pw : Wt w)
    (h : ∀ p : Fin 26, Us n w p → (Y p : ℤ) = vv sg x z p - mc x lb m p) :
    (1 - w) * yy Y n + w * yy Y (n+1) ≤ 2^59 + 2^55 * gf x (pt n w) + zv sg z n w + qd w * (lb * ((at' DN n : ℝ) / 64) - m * ((at' DE n : ℝ) / 64)) := by
  have hn' := ivs_mem.mp hn
  have l1 : n < 26 := by omega
  have l2 : n + 1 < 26 := by omega
  have o := one_var hx hn pw.lo pw.hi
  set c : ℝ := (cc x lb m n : ℝ) with hc
  have c0 : 0 ≤ c := Nat.cast_nonneg _
  have c1 : (dd x lb m n : ℝ) / 64 - 1 ≤ c := by
    have : dd x lb m n < 64 * ((cc x lb m n : ℕ) : ℤ) + 64 := by unfold cc; omega
    have : (dd x lb m n : ℝ) < 64 * c + 64 := by rw [hc]; exact_mod_cast this
    linarith
  have m1 : c ≤ (mc x lb m ⟨n, l1⟩ : ℝ) := by rw [hc]; exact Nat.cast_le.mpr (le_max_left _ _)
  have m2 : c ≤ (mc x lb m ⟨n+1, l2⟩ : ℝ) := by
    rw [hc]; refine Nat.cast_le.mpr (le_trans (le_of_eq ?_) (le_max_right _ _))
    unfold up; rw [if_neg (Nat.succ_ne_zero n)]; rfl
  have v (p : ℕ) (hp : p < 26) : (vv sg x z p : ℝ) = 2^59 + ((at' U0 p : ℝ) + ls UL x p) + vr sg z p := by
    unfold vv vr; split_ifs <;> push_cast <;> ring
  have a1 : (1 - w) * yy Y n ≤ (1 - w) * (2^59 + ((at' U0 n : ℝ) + ls UL x n) + vr sg z n - c) := by
    by_cases e : 1 - w = 0
    · rw [e, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ pw.co
      have := h ⟨n, l1⟩ (.inl ⟨rfl, e⟩)
      have t : (Y ⟨n, l1⟩ : ℝ) = (vv sg x z n : ℝ) - (mc x lb m ⟨n, l1⟩ : ℝ) := by exact_mod_cast this
      rw [yy_eq Y l1, t, v n l1]; linarith
  have a2 : w * yy Y (n+1) ≤ w * (2^59 + ((at' U0 (n+1) : ℝ) + ls UL x (n+1)) + vr sg z (n+1) - c) := by
    by_cases e : w = 0
    · rw [e, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ pw.lo
      have := h ⟨n+1, l2⟩ (.inr ⟨rfl, e⟩)
      have t : (Y ⟨n+1, l2⟩ : ℝ) = (vv sg x z (n+1) : ℝ) - (mc x lb m ⟨n+1, l2⟩ : ℝ) := by exact_mod_cast this
      rw [yy_eq Y l2, t, v (n+1) l2]; linarith
  have q0 := pw.q0
  have q1 := pw.q1
  have k : qd w * ((dd x lb m n : ℝ) / 64) ≤ c + 1 := by
    rcases le_total 0 ((dd x lb m n : ℝ) / 64) with p | p
    · have := mul_le_mul_of_nonneg_right q1 p; linarith
    · have := mul_nonpos_of_nonneg_of_nonpos q0 p; linarith
  have d : (dd x lb m n : ℝ) = at' D0 n + ls DL x n - lb * at' DN n + m * at' DE n := by unfold dd; push_cast; ring
  rw [d] at k
  have o' : (1 - w) * ((at' U0 n : ℝ) + ls UL x n) + w * ((at' U0 (n+1) : ℝ) + ls UL x (n+1)) + 1 ≤
      2^55 * gf x (pt n w) + qd w * (((at' D0 n : ℝ) + ls DL x n) / 2^6) := o
  have r : qd w * (((at' D0 n : ℝ) + ls DL x n - lb * at' DN n + m * at' DE n) / 64) =
      qd w * (((at' D0 n : ℝ) + ls DL x n) / 2^6) - qd w * (lb * ((at' DN n : ℝ) / 64) - m * ((at' DE n : ℝ) / 64)) := by ring
  rw [r] at k
  unfold zv
  linarith

/-- the node inequality with the tables -/
theorem nod_real {n b c : ℕ} (hn : n < 26) (hb : 8 ≤ b) (hb' : b < 26) (hc : 8 ≤ c) (hc' : c < 26) {Y0 Y1 Y2 : Fin 26 → ℕ} {t l0 a0 a1 a2 m0 m1 m2 : ℕ}
    (h : ∀ k, Nod (sb ⟨n, hn⟩) k (Y1 (st' (rw' k)) + Y2 (st' (cl' k)) + Y0 ⟨n, hn⟩) t l0 a0 a1 a2 m0 m1 m2) :
    (2:ℝ)^63 ≤ yy Y1 b + yy Y2 c + yy Y0 n + t + (tv n b c + tv b c n + tv c n b) * l0 + tl n b c * a0 + tl b c n * a1 + tl c n b * a2 +
      el n b c * m0 + el b c n * m1 + el c n b * m2 := by
  obtain ⟨k, k1, k2⟩ : ∃ k : Fin 324, b = 8 + rw' k ∧ c = 8 + cl' k :=
    ⟨⟨18 * (b - 8) + (c - 8), by omega⟩, by show b = 8 + (18 * (b - 8) + (c - 8)) / 18; omega, by show c = 8 + (18 * (b - 8) + (c - 8)) % 18; omega⟩
  obtain ⟨s0, s1, s2, s3, s4, s5, s6⟩ := slab_at ⟨n, hn⟩ k b c k1 k2
  have e1 : st' (rw' k) = ⟨b, hb'⟩ := Fin.ext k1.symm
  have e2 : st' (cl' k) = ⟨c, hc'⟩ := Fin.ext k2.symm
  have g := h k
  rw [e1, e2] at g
  unfold Nod at g
  have g : ((2^63 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr g
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at g
  rw [s0, s1, s2, s3, s4, s5, s6] at g
  rw [yy_eq _ hb', yy_eq _ hc', yy_eq _ hn, tv_symm b c n, tl_symm b c n, el_symm b c n]
  linarith

/-- average over the corners of a cell -/
theorem face_avg {i j l : ℕ} {u v w : ℝ} (q : CellT i j l) (pu : Wt u) (pv : Wt v) (pw : Wt w) {y0 y1 y2 : ℕ → ℝ} {t l0 a0 a1 a2 m0 m1 m2 : ℕ}
    (h : ∀ a b c, Us i u a → Us j v b → Us l w c → (2:ℝ)^63 ≤ y1 b + y2 c + y0 a + t + (tv a b c + tv b c a + tv c a b) * l0 + tl a b c * a0 + tl b c a * a1 + tl c a b * a2 +
      el a b c * m0 + el b c a * m1 + el c a b * m2) :
    (2:ℝ)^63 ≤ ((1 - u) * y0 i + u * y0 (i+1)) + ((1 - v) * y1 j + v * y1 (j+1)) + ((1 - w) * y2 l + w * y2 (l+1)) + t +
      l0 * (2^39 * Sa (pt i u) (pt j v) (pt l w) - (qd u * ((at' DN i : ℝ) / 64) + qd v * ((at' DN j : ℝ) / 64) + qd w * ((at' DN l : ℝ) / 64))) +
      a0 * (2^39 * angle (pt i u) (pt j v) (pt l w)) + a1 * (2^39 * angle (pt j v) (pt l w) (pt i u)) + a2 * (2^39 * angle (pt l w) (pt i u) (pt j v)) +
      m0 * (2^39 * (1/4 - Ef hu (pt i u) (pt j v) (pt l w)) + qd u * ((at' DE i : ℝ) / 64)) +
      m1 * (2^39 * (1/4 - Ef hu (pt j v) (pt l w) (pt i u)) + qd v * ((at' DE j : ℝ) / 64)) +
      m2 * (2^39 * (1/4 - Ef hu (pt l w) (pt i u) (pt j v)) + qd w * ((at' DE l : ℝ) / 64)) := by
  have k := cr_mono' (i := i) (j := j) (l := l) pu pv pw (F := fun _ _ _ => (2:ℝ)^63) h
  rw [cr_const] at k
  have S := q.s u v w pu pv pw
  have T0 := q.a.th u v w pu pv pw
  have T1 := q.b.th v w u pv pw pu
  have T2 := q.c.th w u v pw pu pv
  have E0 := q.a.en u v w pu pv pw
  have E1 := q.b.en v w u pv pw pu
  have E2 := q.c.en w u v pw pu pv
  have n (m : ℕ) : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have S' := mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mpr S) (n l0)
  have T0 := mul_le_mul_of_nonneg_left T0 (n a0)
  have T1 := mul_le_mul_of_nonneg_left T1 (n a1)
  have T2 := mul_le_mul_of_nonneg_left T2 (n a2)
  have E0 := mul_le_mul_of_nonneg_left E0 (n m0)
  have E1 := mul_le_mul_of_nonneg_left E1 (n m1)
  have E2 := mul_le_mul_of_nonneg_left E2 (n m2)
  refine le_trans (k.trans (le_of_eq ?_)) (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add le_rfl S') T0) T1) T2) E0) E1) E2)
  unfold cr; ring

/-- **One face at the true products**, `x0, x1, x2` the fields of the sides, `n`, `w` the interval and the position of a side -/
theorem face_point {i j l : ℕ} {u v w : ℝ} (hi : i ∈ ivs) (hj : j ∈ ivs) (hl : l ∈ ivs) (j8 : 8 ≤ j) (l8 : 8 ≤ l) (pu : Wt u) (pv : Wt v) (pw : Wt w)
    {Y0 Y1 Y2 : Fin 26 → ℕ} {s0 s1 s2 : ℕ} {x0 x1 x2 z0 z1 z2 : ℕ → ℕ} {t l0 a0 a1 a2 m0 m1 m2 : ℕ} (g0 : Gam x0) (g1 : Gam x1) (g2 : Gam x2)
    (h0 : ∀ p : Fin 26, Us i u p → (Y0 p : ℤ) = vv s0 x0 z0 p - mc x0 l0 m0 p)
    (h1 : ∀ p : Fin 26, Us j v p → (Y1 p : ℤ) = vv s1 x1 z1 p - mc x1 l0 m1 p)
    (h2 : ∀ p : Fin 26, Us l w p → (Y2 p : ℤ) = vv s2 x2 z2 p - mc x2 l0 m2 p)
    (h : ∀ p : Fin 26, Us i u p → ∀ k, Nod (sb p) k (Y1 (st' (rw' k)) + Y2 (st' (cl' k)) + Y0 p) t l0 a0 a1 a2 m0 m1 m2) :
    (2:ℝ)^63 ≤ 3 * 2^59 + t + 2^55 * (gf x0 (pt i u) + gf x1 (pt j v) + gf x2 (pt l w)) + (zv s0 z0 i u + zv s1 z1 j v + zv s2 z2 l w) +
      2^39 * ((l0 + a0) * angle (pt i u) (pt j v) (pt l w) + (l0 + a1) * angle (pt j v) (pt l w) (pt i u) + (l0 + a2) * angle (pt l w) (pt i u) (pt j v)) +
      2^39 * (m0 * (1/4 - Ef hu (pt i u) (pt j v) (pt l w)) + m1 * (1/4 - Ef hu (pt j v) (pt l w) (pt i u)) + m2 * (1/4 - Ef hu (pt l w) (pt i u) (pt j v))) := by
  have i' := ivs_mem.mp hi; have j' := ivs_mem.mp hj; have l' := ivs_mem.mp hl
  have k := face_avg (cell_any i'.1 i'.2 j8 j'.1 l8 l'.1) pu pv pw (y0 := yy Y0) (y1 := yy Y1) (y2 := yy Y2) (t := t) (l0 := l0) (a0 := a0) (a1 := a1) (a2 := a2) (m0 := m0) (m1 := m1) (m2 := m2)
    fun a b c ha hb hc => by
      have a' : a < 26 := by rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
      have b' : b < 26 ∧ 8 ≤ b := by rcases hb with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
      have c' : c < 26 ∧ 8 ≤ c := by rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> omega
      exact nod_real a' b'.2 b'.1 c'.2 c'.1 (h ⟨a, a'⟩ ha)
  have r0 := side_avg g0 hi pu h0
  have r1 := side_avg g1 hj pv h1
  have r2 := side_avg g2 hl pw h2
  unfold Sa at k
  have e : l0 * (2^39 * (angle (pt i u) (pt j v) (pt l w) + angle (pt j v) (pt l w) (pt i u) + angle (pt l w) (pt i u) (pt j v)) -
      (qd u * ((at' DN i : ℝ) / 64) + qd v * ((at' DN j : ℝ) / 64) + qd w * ((at' DN l : ℝ) / 64))) =
      2^39 * (l0 * angle (pt i u) (pt j v) (pt l w)) + 2^39 * (l0 * angle (pt j v) (pt l w) (pt i u)) + 2^39 * (l0 * angle (pt l w) (pt i u) (pt j v)) -
      (qd u * (l0 * ((at' DN i : ℝ) / 64)) + qd v * (l0 * ((at' DN j : ℝ) / 64)) + qd w * (l0 * ((at' DN l : ℝ) / 64))) := by ring
  rw [e] at k
  have p (q d m : ℝ) (a : ℝ) : m * (2^39 * a + q * d) = 2^39 * (m * a) + q * (m * d) := by ring
  rw [p, p, p] at k
  have p' (q a b : ℝ) : q * (a - b) = q * a - q * b := by ring
  rw [p'] at r0 r1 r2
  have p1 (a b c : ℝ) : (a + b) * c = a * c + b * c := by ring
  rw [p1, p1, p1]
  linarith
end
end P24.Ang
