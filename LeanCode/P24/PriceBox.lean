import P24.PriceCalcRay
/-!
# Lower bounds of the angle sum and of minus the hinge terms on a box, from the numbers of the kernel program
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Real Finset P24.PC P24.Curv P24.CaseGeometry
open MvPolynomial (X C)

/-- the unit of the residual -/
def uR0 (tau : ℕ) : ℕ := 64000000000000 * 2^(2*tau)
/-- the products as polynomials -/
def up (c r : ℕ) (i : Fin 3) : Pol := C (c : ℤ) + C (r : ℤ) * X i
theorem at_up (y : Fin 3 → ℝ) (c r : ℕ) (i : Fin 3) : at' y (up c r i) = 40000 * uu c r (y i) := by
  simp only [up, map_add, map_mul, at_C, at_X, uu]; push_cast; ring
section
variable {c1 c2 c3 r1 r2 r3 : ℕ} (hc1 : c1 + r1 < 40000) (hc2 : c2 + r2 < 40000) (hc3 : c3 + r3 < 40000) (t : Pol)
/-- residual of `T² Δ - 1` -/
def Rr (tau c1 c2 c3 r1 r2 r3 : ℕ) (t : Pol) : Pol := t * t * Dp (up c1 r1 0) (up c2 r2 1) (up c3 r3 2) - C ((uR0 tau : ℕ) : ℤ)
/-- `Δ` at the point `y` of the box -/
def Db (c1 c2 c3 r1 r2 r3 : ℕ) (y : Fin 3 → ℝ) : ℝ := Dl (uu c1 r1 (y 0)) (uu c2 r2 (y 1)) (uu c3 r3 (y 2))
theorem delta_pt {tau : ℕ} {t : Pol} (h0 : (nm t : ℤ) < 2 * t.coeff 0) (h5 : 5 * (lo 3 (Rr tau c1 c2 c3 r1 r2 r3 t) + hi 3 (Rr tau c1 c2 c3 r1 r2 r3 t)) ≤ uR0 tau)
    {y : Fin 3 → ℝ} {n : ℝ} (hy : ∀ i, |y i| ≤ n) (n1 : n ≤ 1) :
    0 < at' y t ∧ 0 < Db c1 c2 c3 r1 r2 r3 y ∧
      |2^tau / √(Db c1 c2 c3 r1 r2 r3 y) - at' y t| ≤ 5 * (lo 3 (Rr tau c1 c2 c3 r1 r2 r3 t) + hi 3 (Rr tau c1 c2 c3 r1 r2 r3 t) * n^4) / (8 * uR0 tau) * at' y t := by
  have n0 : 0 ≤ n := (abs_nonneg _).trans (hy 0)
  have hT : 0 < at' y t := by
    refine lt_of_lt_of_le ?_ (at_ge_const (fun i => (hy i).trans n1) t)
    have : ((nm t : ℤ) : ℝ) < ((2 * t.coeff 0 : ℤ) : ℝ) := by exact_mod_cast h0
    push_cast at this; linarith
  have uR : (0:ℝ) < uR0 tau := by unfold uR0; positivity
  have val : at' y (Rr tau c1 c2 c3 r1 r2 r3 t) = at' y t^2 * (64000000000000 * Db c1 c2 c3 r1 r2 r3 y) - uR0 tau := by
    rw [Rr, map_sub, map_mul, map_mul, at_C, at_Dp y _ _ _ (at_up y c1 r1 0) (at_up y c2 r2 1) (at_up y c3 r3 2), Db]; push_cast; ring
  have b := at_le_pow hy n1 (Rr tau c1 c2 c3 r1 r2 r3 t) 0 3 (fun _ _ => Nat.zero_le _)
  rw [pow_zero, mul_one] at b
  set L : ℝ := (lo 3 (Rr tau c1 c2 c3 r1 r2 r3 t) : ℝ)
  set K : ℝ := (hi 3 (Rr tau c1 c2 c3 r1 r2 r3 t) : ℝ)
  have K0 : 0 ≤ K := Nat.cast_nonneg _
  have L0 : 0 ≤ L := Nat.cast_nonneg _
  have h5' : 5 * (L + K) ≤ uR0 tau := by simp only [L, K]; exact_mod_cast h5
  have n4 : n^4 ≤ 1 := pow_le_one₀ n0 n1
  set d := at' y (Rr tau c1 c2 c3 r1 r2 r3 t) / uR0 tau with hd
  have dd : |d| ≤ (L + K * n^4) / uR0 tau := by
    rw [hd, abs_div, abs_of_pos uR]; exact div_le_div_of_nonneg_right b uR.le
  have d5 : |d| ≤ 1/5 := by
    refine dd.trans ?_
    rw [div_le_iff₀ uR]
    have : K * n^4 ≤ K := mul_le_of_le_one_right K0 n4
    linarith
  have eq : (at' y t / 2^tau)^2 * Db c1 c2 c3 r1 r2 r3 y = 1 + d := by
    rw [hd, val]
    have : (uR0 tau : ℝ) = 64000000000000 * 2^(2*tau) := by unfold uR0; push_cast; rfl
    rw [this]; field_simp; ring
  obtain ⟨p, q⟩ := inv_sqrt (T := at' y t / 2^tau) (by positivity) eq d5
  refine ⟨hT, p, ?_⟩
  have e : (2:ℝ)^tau / √(Db c1 c2 c3 r1 r2 r3 y) - at' y t = 2^tau * (1/√(Db c1 c2 c3 r1 r2 r3 y) - at' y t / 2^tau) := by field_simp
  rw [e, abs_mul, abs_of_pos (show (0:ℝ) < 2^tau by positivity)]
  calc 2^tau * |1/√(Db c1 c2 c3 r1 r2 r3 y) - at' y t / 2^tau| ≤ 2^tau * (5/8 * |d| * (at' y t / 2^tau)) := mul_le_mul_of_nonneg_left q (by positivity)
    _ = 5/8 * |d| * at' y t := by field_simp
    _ ≤ 5/8 * ((L + K * n^4) / uR0 tau) * at' y t := by gcongr
    _ = _ := by ring

/-- numerator of the radial derivative -/
def Nn (c1 c2 c3 r1 r2 r3 l1 l2 l3 : ℕ) : Pol :=
  C (r1 : ℤ) * X 0 * (Sp (up c2 r2 1) * Sp (up c3 r3 2) * Zp (up c1 r1 0) (up c2 r2 1) (up c3 r3 2) l1 l2 l3) +
  (C (r2 : ℤ) * X 1 * (Sp (up c3 r3 2) * Sp (up c1 r1 0) * Zp (up c2 r2 1) (up c3 r3 2) (up c1 r1 0) l2 l3 l1) +
   C (r3 : ℤ) * X 2 * (Sp (up c1 r1 0) * Sp (up c2 r2 1) * Zp (up c3 r3 2) (up c1 r1 0) (up c2 r2 1) l3 l1 l2))
def Vv (c1 c2 c3 r1 r2 r3 : ℕ) : Pol := Sp (up c2 r2 1) * Sp (up c3 r3 2) * Sp (up c1 r1 0)
/-- the angle sum at a point of the box -/
def As (c1 c2 c3 r1 r2 r3 l1 l2 l3 : ℕ) (y : Fin 3 → ℝ) : ℝ :=
  l1 * angle (uu c1 r1 (y 0)) (uu c2 r2 (y 1)) (uu c3 r3 (y 2)) + l2 * angle (uu c2 r2 (y 1)) (uu c3 r3 (y 2)) (uu c1 r1 (y 0)) +
    l3 * angle (uu c3 r3 (y 2)) (uu c1 r1 (y 0)) (uu c2 r2 (y 1))
theorem sq_lt {u : ℝ} (h : |u| < 1) : 0 < 1 - u^2 := by have := (sq_lt_one_iff_abs_lt_one u).mpr h; linarith
include hc1 hc2 hc3 in
theorem As_deriv (l1 l2 l3 : ℕ) {x : Fin 3 → ℝ} {s : ℝ} (hs : ∀ i, |s * x i| ≤ 1) (hD : 0 < Db c1 c2 c3 r1 r2 r3 (fun i => s * x i)) :
    ∃ d, HasDerivAt (fun s => As c1 c2 c3 r1 r2 r3 l1 l2 l3 (fun i => s * x i)) d s ∧
      s * d = at' (fun i => s * x i) (Nn c1 c2 c3 r1 r2 r3 l1 l2 l3) / (40000 * at' (fun i => s * x i) (Vv c1 c2 c3 r1 r2 r3) * √(Db c1 c2 c3 r1 r2 r3 (fun i => s * x i))) := by
  have a1 := (uu_abs hc1 (hs 0)); have a2 := (uu_abs hc2 (hs 1)); have a3 := (uu_abs hc3 (hs 2))
  have p1 := sq_lt (a1.1.trans_lt a1.2); have p2 := sq_lt (a2.1.trans_lt a2.2); have p3 := sq_lt (a3.1.trans_lt a3.2)
  have d1 := uu_deriv c1 r1 (x 0) s; have d2 := uu_deriv c2 r2 (x 1) s; have d3 := uu_deriv c3 r3 (x 2) s
  have e2 : Dl (uu c2 r2 (s * x 1)) (uu c3 r3 (s * x 2)) (uu c1 r1 (s * x 0)) = Db c1 c2 c3 r1 r2 r3 (fun i => s * x i) := by unfold Db Dl; ring
  have e3 : Dl (uu c3 r3 (s * x 2)) (uu c1 r1 (s * x 0)) (uu c2 r2 (s * x 1)) = Db c1 c2 c3 r1 r2 r3 (fun i => s * x i) := by unfold Db Dl; ring
  have g1 := ang_path d1 d2 d3 p2 p3 hD
  have g2 := ang_path d2 d3 d1 p3 p1 (by rw [e2]; exact hD)
  have g3 := ang_path d3 d1 d2 p1 p2 (by rw [e3]; exact hD)
  refine ⟨_, ((g1.const_mul (l1:ℝ)).add (g2.const_mul (l2:ℝ))).add (g3.const_mul (l3:ℝ)), ?_⟩
  rw [e2, e3, show Dl (uu c1 r1 (s * x 0)) (uu c2 r2 (s * x 1)) (uu c3 r3 (s * x 2)) = Db c1 c2 c3 r1 r2 r3 (fun i => s * x i) from rfl]
  have S0 := (sqrt_pos.mpr hD).ne'
  have b1 := at_up (fun i => s * x i) c1 r1 0; have b2 := at_up (fun i => s * x i) c2 r2 1; have b3 := at_up (fun i => s * x i) c3 r3 2
  simp only [Nn, Vv, map_add, map_mul, at_C, at_X, at_Sp _ _ b1, at_Sp _ _ b2, at_Sp _ _ b3, at_Zp _ _ _ _ b1 b2 b3, at_Zp _ _ _ _ b2 b3 b1, at_Zp _ _ _ _ b3 b1 b2]
  generalize √(Db c1 c2 c3 r1 r2 r3 (fun i => s * x i)) = S at *
  generalize uu c1 r1 (s * x 0) = u at *
  generalize uu c2 r2 (s * x 1) = v at *
  generalize uu c3 r3 (s * x 2) = w at *
  have q1 := p1.ne'; have q2 := p2.ne'; have q3 := p3.ne'
  push_cast
  field_simp
  ring
/-! ### Polynomials without constant coefficient -/
def Nc (p : Pol) : Prop := ∀ m ∈ p.support, 1 ≤ dg m
theorem Nc.add {p q : Pol} (h : Nc p) (k : Nc q) : Nc (p + q) := by
  classical
  intro m hm
  rcases mem_union.mp (MvPolynomial.support_add hm) with a|a <;> [exact h m a; exact k m a]
theorem Nc.neg {p : Pol} (h : Nc p) : Nc (-p) := by unfold Nc; rw [MvPolynomial.support_neg]; exact h
theorem Nc.sub {p q : Pol} (h : Nc p) (k : Nc q) : Nc (p - q) := by rw [sub_eq_add_neg]; exact h.add k.neg
theorem Nc.mul {p : Pol} (h : Nc p) (q : Pol) : Nc (p * q) := by
  classical
  intro m hm
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp (MvPolynomial.support_mul p q hm)
  rw [dg_add]; have := h a ha; omega
theorem Nc.mul' {p : Pol} (h : Nc p) (q : Pol) : Nc (q * p) := by rw [mul_comm]; exact h.mul q
theorem Nc.X (i : Fin 3) : Nc (MvPolynomial.X i) := by
  classical
  intro m hm
  rw [mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]
  fin_cases i <;> simp [dg]
theorem Nc.Tw (wd z : ℕ) : Nc (Tw wd z) := by
  classical
  intro m hm
  obtain ⟨t, ht, k⟩ := mem_biUnion.mp (MvPolynomial.support_sum hm)
  have e := mem_singleton.mp (MvPolynomial.support_monomial_subset k)
  rw [e, dg_tm]
  by_contra n
  have : t.1 + t.2.1 + t.2.2 = 0 := by omega
  rw [this] at k; simp at k
theorem Nc.bound {p : Pol} (h : Nc p) {y : Fin 3 → ℝ} {n : ℝ} (hy : ∀ i, |y i| ≤ n) (n1 : n ≤ 1) : |at' y p| ≤ nm p * n := by
  have := at_le_pow hy n1 p 1 0 h
  rw [zero_add, pow_one, ← add_mul, ← Nat.cast_add, lo_add_hi] at this; exact this
theorem Nn_nc (c1 c2 c3 r1 r2 r3 l1 l2 l3 : ℕ) : Nc (Nn c1 c2 c3 r1 r2 r3 l1 l2 l3) :=
  (((Nc.X 0).mul' _).mul _).add ((((Nc.X 1).mul' _).mul _).add (((Nc.X 2).mul' _).mul _))

theorem vm_le {c r : ℕ} (h : c + r < 40000) {x : ℝ} (hx : |x| ≤ 1) :
    0 < 1600000000 - (c + r) * (c + r) ∧ ((1600000000 - (c + r) * (c + r) : ℕ) : ℝ) ≤ 1600000000 * (1 - uu c r x^2) := by
  have a : (c + r) * (c + r) < 1600000000 := by nlinarith
  refine ⟨by omega, ?_⟩
  rw [Nat.cast_sub a.le]
  have b := (uu_abs h hx).1
  have : uu c r x^2 ≤ ((c + r : ℝ)/40000)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) b 2
  push_cast; nlinarith
include hc1 hc2 hc3 in
theorem Vv_le {y : Fin 3 → ℝ} (hy : ∀ i, |y i| ≤ 1) :
    0 < vmi (Nat.add c1 r1) (Nat.add c2 r2) (Nat.add c3 r3) ∧ ((vmi (Nat.add c1 r1) (Nat.add c2 r2) (Nat.add c3 r3) : ℕ) : ℝ) ≤ at' y (Vv c1 c2 c3 r1 r2 r3) := by
  obtain ⟨p1, k1⟩ := vm_le hc1 (hy 0); obtain ⟨p2, k2⟩ := vm_le hc2 (hy 1); obtain ⟨p3, k3⟩ := vm_le hc3 (hy 2)
  rw [vmi]; simp only [r_mul, r_sub, sqr, r_add]
  refine ⟨Nat.mul_pos p1 (Nat.mul_pos p2 p3), ?_⟩
  rw [Vv, map_mul, map_mul, at_Sp _ _ (at_up y c1 r1 0), at_Sp _ _ (at_up y c2 r2 1), at_Sp _ _ (at_up y c3 r3 2), Nat.cast_mul, Nat.cast_mul]
  calc _ ≤ 1600000000 * (1 - uu c1 r1 (y 0)^2) * (1600000000 * (1 - uu c2 r2 (y 1)^2) * (1600000000 * (1 - uu c3 r3 (y 2)^2))) := by
        refine mul_le_mul k1 (mul_le_mul k2 k3 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans k2)) (by positivity) ((Nat.cast_nonneg _).trans k1)
    _ = _ := by ring

/-- the inequality at one point of the ray -/
theorem ray_alg {κ P E s n T S V U vm m N nN R W eR kR eS kS a k A' q' : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (s1 : s ≤ 1) (n0 : 0 ≤ n) (n1 : n ≤ 1) (T0 : 0 < T) (S0 : 0 < S) (V0 : 0 < V) (uR : 0 < U)
    (P1 : 0 < P) (kP : κ * P = E) (vm0 : 0 < vm) (vle : vm ≤ V) (Tm : T ≤ m) (Nb : |N| ≤ nN * (s * n)) (Rb : |R| ≤ eS * (s * n)^1 + kS * (s * n)^(3 + 1)) (Rv : R = V * W * 40000 * P - T * N)
    (dT : |E / S - T| ≤ 5 * (eR + kR * (s * n)^4) / (8 * U) * T) (e1 : s * A' = N / (40000 * V * S)) (e2 : s * q' = W)
    (nN0 : 0 ≤ nN) (m0 : 0 ≤ m) (lr0 : 0 ≤ eR) (hr0 : 0 ≤ kR) (ls0 : 0 ≤ eS) (hs0 : 0 ≤ kS)
    (ha : eS + 5 * m * nN * eR / (8 * U) ≤ a * (40000 * vm * P)) (hk : kS + 5 * m * nN * kR / (8 * U) ≤ 4 * k * (40000 * vm * P)) :
    q' - κ * A' ≤ a + 4 * (k * n^4) * s^3 := by
  have s0 : 0 < s := hs.1
  have P0 : 0 < 40000 * V * P := by positivity
  have n4 : 0 ≤ n^4 := by positivity
  have s34 : s^4 ≤ s^3 := pow_le_pow_of_le_one s0.le s1 (by norm_num)
  -- the difference times `s Q V P`
  have d1 : s * (q' - κ * A') * (40000 * V * P) = R - N * (E / S - T) := by
    have : s * (q' - κ * A') = W - κ * (N / (40000 * V * S)) := by rw [← e1, ← e2]; ring
    rw [this, Rv, ← kP]; field_simp; ring
  have b1 : R ≤ s * (eS + kS * (s^3 * n^4)) := by
    refine (le_abs_self R).trans (Rb.trans ?_)
    have : eS * (s * n)^1 ≤ eS * s := mul_le_mul_of_nonneg_left (by rw [pow_one]; exact mul_le_of_le_one_right s0.le n1) ls0
    have e : s * (eS + kS * (s^3 * n^4)) = eS * s + kS * (s * n)^(3 + 1) := by ring
    rw [e]; exact add_le_add this le_rfl
  have b2 : -(N * (E / S - T)) ≤ s * (5 * m * nN / (8 * U) * (eR + kR * (s^3 * n^4))) := by
    have c1 : |N * (E / S - T)| ≤ (nN * (s * n)) * (5 * (eR + kR * (s * n)^4) / (8 * U) * T) := by
      rw [abs_mul]; exact mul_le_mul Nb dT (abs_nonneg _) (by positivity)
    have c2 : (nN * (s * n)) * (5 * (eR + kR * (s * n)^4) / (8 * U) * T) ≤ (nN * s) * (5 * (eR + kR * (s^3 * n^4)) / (8 * U) * m) := by
      have k1 : nN * (s * n) ≤ nN * s := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right s0.le n1) nN0
      have k2 : kR * (s * n)^4 ≤ kR * (s^3 * n^4) := mul_le_mul_of_nonneg_left (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right s34 n4) hr0
      gcongr
    exact ((neg_le_abs _).trans (c1.trans c2)).trans (le_of_eq (by ring))
  have sum : s * (q' - κ * A') * (40000 * V * P) ≤ s * ((a + 4 * k * (s^3 * n^4)) * (40000 * vm * P)) := by
    rw [d1]
    have t0 : 0 ≤ s^3 * n^4 := by positivity
    have := mul_le_mul_of_nonneg_right hk t0
    calc R - N * (E / S - T) ≤ s * ((eS + 5 * m * nN * eR / (8 * U)) + (kS + 5 * m * nN * kR / (8 * U)) * (s^3 * n^4)) := by
          refine (add_le_add b1 b2 : R + -(N * (E / S - T)) ≤ _).trans (le_of_eq (by ring))
      _ ≤ s * (a * (40000 * vm * P) + 4 * k * (40000 * vm * P) * (s^3 * n^4)) := mul_le_mul_of_nonneg_left (add_le_add ha this) s0.le
      _ = _ := by ring
  have B0 : 0 ≤ a + 4 * k * (s^3 * n^4) := by
    have a0 : 0 ≤ a := by
      have : 0 ≤ a * (40000 * vm * P) := le_trans (by positivity) ha
      exact nonneg_of_mul_nonneg_left this (by positivity)
    have k0 : 0 ≤ 4 * k := by
      have : 0 ≤ 4 * k * (40000 * vm * P) := le_trans (by positivity) hk
      exact nonneg_of_mul_nonneg_left this (by positivity)
    positivity
  have fin : s * (q' - κ * A') * (40000 * V * P) ≤ s * (a + 4 * k * (s^3 * n^4)) * (40000 * V * P) := by
    refine sum.trans ?_
    rw [mul_assoc s]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ B0) s0.le
    gcongr
  have := le_of_mul_le_mul_left (le_of_mul_le_mul_right fin P0) s0
  linarith
/-- residual of the radial derivative -/
def Rs (wd kp c1 c2 c3 r1 r2 r3 l1 l2 l3 : ℕ) (t : Pol) (z : ℕ) : Pol :=
  Vv c1 c2 c3 r1 r2 r3 * Tw wd z * C ((40000 : ℕ) : ℤ) * C (2^kp) - t * Nn c1 c2 c3 r1 r2 r3 l1 l2 l3
include hc1 hc2 hc3 in
/-- the angle sum (unit `2^-38`) at the point `x` compared with the centre -/
theorem As_lower {tau wd kp : ℕ} {κ : ℝ} (hκ : κ * 2^kp = 2^tau) (l1 l2 l3 z : ℕ) {t : Pol} (h0 : (nm t : ℤ) < 2 * t.coeff 0) (h5 : 5 * (lo 3 (Rr tau c1 c2 c3 r1 r2 r3 t) + hi 3 (Rr tau c1 c2 c3 r1 r2 r3 t)) ≤ uR0 tau)
    {x : Fin 3 → ℝ} {n : ℝ} (hx : ∀ i, |x i| ≤ n) (n1 : n ≤ 1) {a k : ℝ}
    (ha : (lo 3 (Rs wd kp c1 c2 c3 r1 r2 r3 l1 l2 l3 t z) + 5 * nm t * nm (Nn c1 c2 c3 r1 r2 r3 l1 l2 l3) * lo 3 (Rr tau c1 c2 c3 r1 r2 r3 t) / (8 * uR0 tau) : ℝ) ≤
      a * (40000 * vmi (Nat.add c1 r1) (Nat.add c2 r2) (Nat.add c3 r3) * 2^kp))
    (hk : (hi 3 (Rs wd kp c1 c2 c3 r1 r2 r3 l1 l2 l3 t z) + 5 * nm t * nm (Nn c1 c2 c3 r1 r2 r3 l1 l2 l3) * hi 3 (Rr tau c1 c2 c3 r1 r2 r3 t) / (8 * uR0 tau) : ℝ) ≤
      4 * k * (40000 * vmi (Nat.add c1 r1) (Nat.add c2 r2) (Nat.add c3 r3) * 2^kp)) :
    κ * As c1 c2 c3 r1 r2 r3 l1 l2 l3 (fun i => 0 * x i) + (at' x (Tp wd z) - at' (fun i => 0 * x i) (Tp wd z)) - a - k * n^4 ≤ κ * As c1 c2 c3 r1 r2 r3 l1 l2 l3 x := by
  have n0 : 0 ≤ n := (abs_nonneg _).trans (hx 0)
  have sx {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (i : Fin 3) : |s * x i| ≤ s * n := by
    rw [abs_mul, abs_of_nonneg hs.1]; exact mul_le_mul_of_nonneg_left (hx i) hs.1
  have sn {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) : s * n ≤ 1 := mul_le_one₀ hs.2 n0 n1
  choose! A' hA hA' using fun s (hs : s ∈ Set.Icc (0:ℝ) 1) =>
    As_deriv hc1 hc2 hc3 l1 l2 l3 (x := x) (s := s) (fun i => (sx hs i).trans (sn hs)) (delta_pt h0 h5 (sx hs) (sn hs)).2.1
  choose! q' hq hq' using fun s (_ : s ∈ Set.Icc (0:ℝ) 1) => ray wd z x s
  have key := ray_int (A := fun s => κ * As c1 c2 c3 r1 r2 r3 l1 l2 l3 (fun i => s * x i)) (A' := fun s => κ * A' s) (a := a) (b := k * n^4)
    (fun s hs => (hA s hs).const_mul κ) hq fun s hs => ?_
  · simp only [one_mul] at key; exact key
  have hs' : s ∈ Set.Icc (0:ℝ) 1 := Set.Ioo_subset_Icc_self hs
  have s0 : 0 < s := hs.1
  obtain ⟨T0, D0, dT⟩ := delta_pt h0 h5 (sx hs') (sn hs')
  have e1 := hA' s hs'
  have e2 := hq' s hs'
  obtain ⟨vm0, vle⟩ := Vv_le hc1 hc2 hc3 (y := fun i => s * x i) (fun i => (sx hs' i).trans (sn hs'))
  have Tm : at' (fun i => s * x i) t ≤ nm t := (le_abs_self _).trans (at_le (sx hs') (sn hs') t)
  have Nb := (Nn_nc c1 c2 c3 r1 r2 r3 l1 l2 l3).bound (sx hs') (sn hs')
  have Rb := at_le_pow (sx hs') (sn hs') (Rs wd kp c1 c2 c3 r1 r2 r3 l1 l2 l3 t z) 1 3
    (((((Nc.Tw wd z).mul' _).mul _).mul _).sub ((Nn_nc c1 c2 c3 r1 r2 r3 l1 l2 l3).mul' _))
  have Rv : at' (fun i => s * x i) (Rs wd kp c1 c2 c3 r1 r2 r3 l1 l2 l3 t z) = at' (fun i => s * x i) (Vv c1 c2 c3 r1 r2 r3) * at' (fun i => s * x i) (Tw wd z) * 40000 * 2^kp
      - at' (fun i => s * x i) t * at' (fun i => s * x i) (Nn c1 c2 c3 r1 r2 r3 l1 l2 l3) := by
    rw [Rs, map_sub, map_mul, map_mul, map_mul, map_mul, at_C, at_C]; push_cast; ring
  have uR : (0:ℝ) < uR0 tau := by unfold uR0; positivity
  have S0 := sqrt_pos.mpr D0
  generalize √(Db c1 c2 c3 r1 r2 r3 (fun i => s * x i)) = S at *
  generalize at' (fun i => s * x i) t = T at *
  generalize at' (fun i => s * x i) (Nn c1 c2 c3 r1 r2 r3 l1 l2 l3) = N at *
  generalize at' (fun i => s * x i) (Vv c1 c2 c3 r1 r2 r3) = V at *
  generalize at' (fun i => s * x i) (Tw wd z) = W at *
  generalize at' (fun i => s * x i) (Rs wd kp c1 c2 c3 r1 r2 r3 l1 l2 l3 t z) = R at *
  have nN0 : (0:ℝ) ≤ nm (Nn c1 c2 c3 r1 r2 r3 l1 l2 l3) := Nat.cast_nonneg _
  have m0 : (0:ℝ) ≤ nm t := Nat.cast_nonneg _
  have lr0 : (0:ℝ) ≤ lo 3 (Rr tau c1 c2 c3 r1 r2 r3 t) := Nat.cast_nonneg _
  have hr0 : (0:ℝ) ≤ hi 3 (Rr tau c1 c2 c3 r1 r2 r3 t) := Nat.cast_nonneg _
  have ls0 : (0:ℝ) ≤ lo 3 (Rs wd kp c1 c2 c3 r1 r2 r3 l1 l2 l3 t z) := Nat.cast_nonneg _
  have hs0 : (0:ℝ) ≤ hi 3 (Rs wd kp c1 c2 c3 r1 r2 r3 l1 l2 l3 t z) := Nat.cast_nonneg _
  have vm0' : (0:ℝ) < vmi (Nat.add c1 r1) (Nat.add c2 r2) (Nat.add c3 r3) := by exact_mod_cast vm0
  generalize ((nm (Nn c1 c2 c3 r1 r2 r3 l1 l2 l3) : ℕ) : ℝ) = nN at *
  generalize ((nm t : ℕ) : ℝ) = m at *
  generalize ((lo 3 (Rr tau c1 c2 c3 r1 r2 r3 t) : ℕ) : ℝ) = eR at *
  generalize ((hi 3 (Rr tau c1 c2 c3 r1 r2 r3 t) : ℕ) : ℝ) = kR at *
  generalize ((lo 3 (Rs wd kp c1 c2 c3 r1 r2 r3 l1 l2 l3 t z) : ℕ) : ℝ) = eS at *
  generalize ((hi 3 (Rs wd kp c1 c2 c3 r1 r2 r3 l1 l2 l3 t z) : ℕ) : ℝ) = kS at *
  generalize ((vmi (Nat.add c1 r1) (Nat.add c2 r2) (Nat.add c3 r3) : ℕ) : ℝ) = vm at *
  generalize (uR0 tau : ℝ) = U at *
  have V0 : 0 < V := vm0'.trans_le vle
  exact ray_alg hs hs.2.le n0 n1 T0 S0 V0 uR (by positivity) hκ vm0' vle Tm Nb Rb Rv dT e1 e2 nN0 m0 lr0 hr0 ls0 hs0 ha hk
end
end P24.PriceCalc
