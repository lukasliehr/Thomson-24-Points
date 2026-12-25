import P24.AngLow

/-! # The tables at the nodes: the values are bounds -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000
namespace P24.Ang
open T24.One T24.Nodes P24.Curv P24.CaseGeometry Set
open T24.Curv (Iv MM K4 f13)

/-- values at a triple of nodes -/
def NodeOK (n q r : ℕ) : Prop := tv n q r ≤ 2^39 * angle (xn n) (xn q) (xn r) ∧ ev' n q r ≤ 2^39 * (1/4 - Ef hu (xn n) (xn q) (xn r))
theorem NodeOK.symm {n q r : ℕ} (h : NodeOK n q r) : NodeOK n r q := by
  unfold NodeOK at *
  have e : angle (xn n) (xn r) (xn q) = angle (xn n) (xn q) (xn r) := by unfold angle; rw [mul_comm (xn r), mul_comm (1 - xn r^2)]
  have f : Ef hu (xn n) (xn r) (xn q) = Ef hu (xn n) (xn q) (xn r) := by unfold Ef; rw [Dl_c, show nn (xn n) (xn r) (xn q) = nn (xn n) (xn q) (xn r) by unfold nn; ring]
  rw [tv_symm, ev'_symm, e, f]; exact h

theorem nv_x1 {N : Nv} (h : N ∈ nvL) : (N.x : ℝ) = 10000 * xn N.m := by
  have h1 := (nv_ok h).1
  have r : (N.x : ℝ) = at' T24.One.X N.m := by exact_mod_cast h1
  unfold xn; rw [r]; field_simp
theorem nv_s1 {N : Nv} (h : N ∈ nvL) : (N.s : ℝ) = 10000^2 * (1 - xn N.m^2) := by
  have h2 : (N.s : ℤ) + (N.x : ℤ) * N.x = 100000000 := by rw [(nv_ok h).2.1]; ring
  have r : (N.s : ℝ) + (N.x : ℝ) * N.x = 100000000 := by exact_mod_cast h2
  rw [nv_x1 h] at r; linarith
theorem nv_x {N : Nv} (h : N ∈ nvL) : (N.x : ℝ) = 10000 * xn N.m ∧ (N.s : ℝ) = 10000^2 * (1 - xn N.m^2) ∧ (N.l : ℝ) ≤ 2^60 * hu (xn N.m) ∧ 2^60 * hu (xn N.m) ≤ (N.h : ℝ) :=
  ⟨nv_x1 h, nv_s1 h, (nv_ok h).2.2.1, (nv_ok h).2.2.2⟩

theorem node_s {P Q R : Nv} (hP : P ∈ nvL) (hQ : Q ∈ nvL) (hR : R ∈ nvL) (d : D4 (xn P.m) (xn Q.m) (xn R.m)) (g : T24.Nodes.node P Q R = true) :
    (val P.t (pos Q.m R.m) : ℝ) ≤ 2^39 * angle (xn P.m) (xn Q.m) (xn R.m) ∧ (val P.e (pos Q.m R.m) : ℝ) ≤ 2^39 * (1/4 - Ef hu (xn P.m) (xn Q.m) (xn R.m)) := by
  unfold T24.Nodes.node at g; beta_reduce at g
  obtain ⟨g1, g2⟩ := both_iff.mp g
  obtain ⟨xP, sP, lP, hP⟩ := nv_x hP
  obtain ⟨xQ, sQ, _, _⟩ := nv_x hQ
  obtain ⟨xR, sR, _, _⟩ := nv_x hR
  have p := Dl_pos d
  have yp : 0 < 1 - xn Q.m^2 := by have := d.abs.2.1; nlinarith
  have zp : 0 < 1 - xn R.m^2 := by have := d.abs.2.2; nlinarith
  constructor
  · have s0 : 0 < Q.s * R.s := by
      have : (0:ℝ) < (Q.s : ℝ) * R.s := by rw [sQ, sR]; positivity
      exact_mod_cast this
    have t := angOK_sound (V := val P.t (pos Q.m R.m)) (v0 := 10000 * P.x) (v1 := Q.x * R.x) s0 g1
    rw [div_le_iff₀ (by positivity)] at t
    refine t.trans_eq ?_
    rw [mul_comm]; congr 1
    unfold angle
    push_cast
    rw [xP, xQ, xR, sQ, sR, show (10000:ℝ)^2 * (1 - xn Q.m^2) * (10000^2 * (1 - xn R.m^2)) = (10000^2)^2 * ((1 - xn Q.m^2) * (1 - xn R.m^2)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), show (10000:ℝ) * (10000 * xn P.m) - 10000 * xn Q.m * (10000 * xn R.m) = 10000^2 * (xn P.m - xn Q.m * xn R.m) by ring,
      mul_div_mul_left _ _ (by positivity)]
  · have dl : (0:ℝ) < 10000^3 * Dl (xn P.m) (xn Q.m) (xn R.m) := by positivity
    have le : 10000 * (P.x * P.x + Q.x * Q.x + R.x * R.x) ≤ 1000000000000 + 2 * (P.x * (Q.x * R.x)) := by
      have : ((10000 * (P.x * P.x + Q.x * Q.x + R.x * R.x) : ℕ) : ℝ) ≤ ((1000000000000 + 2 * (P.x * (Q.x * R.x)) : ℕ) : ℝ) := by
        push_cast; rw [xP, xQ, xR]; unfold Dl at dl; nlinarith
      exact_mod_cast this
    have e : (((1000000000000 + 2 * (P.x * (Q.x * R.x))) - 10000 * (P.x * P.x + Q.x * Q.x + R.x * R.x) : ℕ) : ℝ) = 10000^3 * Dl (xn P.m) (xn Q.m) (xn R.m) := by
      rw [Nat.cast_sub le]; push_cast; rw [xP, xQ, xR]; unfold Dl; ring
    have t := enOK_sound (V := val P.e (pos Q.m R.m)) (n0 := 10000 + P.x) (n1 := Q.x + R.x) (H := hu (xn P.m)) (D := Dl (xn P.m) (xn Q.m) (xn R.m))
      (by have := e ▸ dl; exact_mod_cast this) e lP hP g2
    rw [div_le_iff₀ (by positivity)] at t
    refine t.trans_eq ?_
    rw [mul_comm]; congr 1
    unfold Ef nn
    push_cast
    rw [xP, xQ, xR]; ring
theorem node_sound {n q r : ℕ} (hn : n < 26) (hq : q < 26) (hr : r < 26) (d : D4 (xn n) (xn q) (xn r)) (g : T24.Nodes.node (nva n) (nva q) (nva r) = true) : NodeOK n q r := by
  obtain ⟨m1, e1⟩ := nva_mem n hn
  obtain ⟨m2, e2⟩ := nva_mem q hq
  obtain ⟨m3, e3⟩ := nva_mem r hr
  have := node_s m1 m2 m3 (by rw [e1, e2, e3]; exact d) g
  rw [e1, e2, e3] at this
  exact this
end P24.Ang
