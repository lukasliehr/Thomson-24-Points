import P24.Interface

/-! Two crossing arcs (B10), for the constants of a row of the table. -/
open scoped RealInnerProductSpace
noncomputable section
namespace P24.Sep.Arc

def wlen (r a : ℝ) := r+(1-r)*a^2
def heavy (r a : ℝ) := r+(1-r)*a

/-- The numerical conditions on the constants: `A, B` are the lower bounds of the smaller and of the larger
product, `P = (1+A)/2`, `Q = (1+B)/2`. -/
structure Row (P Q p t c lam S T : ℝ) : Prop where
  P0 : 1/2 ≤ P
  PQ : P ≤ Q
  Q1 : Q ≤ 1
  t0 : 0 ≤ t
  t1 : t ≤ 1
  p0 : 0 ≤ p
  c0 : 0 < c
  l0 : 0 ≤ lam
  n1 : 0.811^2 * (P+(1-P)*t^2) < P * (P+(1-P)*t)^2
  n2 : 0.811^2 ≤ P
  n3 : 0.811^2 * (1+t) ≤ 2 * P * (t+(1-t)*P)
  n4 : 2 * 0.811^2 ≤ P * (1+T)
  n5 : lam * 0.811 ≤ (1-t^2) * P
  n6 : p^2 ≤ P * Q
  n7 : (1-P)*(1-Q) - 2*p*c ≤ 0
  n8 : 2*p*c + 2*c^2*t^2*(1+t^2/2)^2 ≤ P*(1-Q) + t^2/2*((1-P)*(1-Q) - 2*p*c)
  n9 : (0.811-p) * (2*c + (0.811-S)/4) ≤ 2*c*((0.811-S)/4)
  n10 : (0.811-S)/4 ≤ 2*c
  S0 : S < 0.811

variable {P Q p t c lam S T : ℝ} (R : Row P Q p t c lam S T)
include R

theorem test_pos {r a : ℝ} (hr : P ≤ r) (hr1 : r ≤ 1) (ha : t ≤ a) (ha1 : a ≤ 1) : 0.811^2 * wlen r a < P * heavy r a ^ 2 := by
  have h0 := R.P0; have h2 := R.n2; have ht := R.t0; have ht1 := R.t1
  have e1 : 0 ≤ P * (2*r + (1-r)*(a+t)) - 0.811^2*(a+t) := by
    have a0 : 0 ≤ a+t := by linarith
    have a2 : 0 ≤ 2 - (a+t) := by linarith
    have k1 := mul_nonneg (mul_nonneg (show 0 ≤ P by linarith) (show 0 ≤ r by linarith)) a2
    have k2 := mul_nonneg (sub_nonneg.mpr h2) a0
    linarith only [k1, k2]
  have m1 := mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hr1)) e1
  have e2 : 0 ≤ P * (2*t + (1-t)*(r+P)) - 0.811^2*(1+t) := by
    have := mul_nonneg (mul_nonneg (show 0 ≤ P by linarith) (sub_nonneg.mpr ht1)) (sub_nonneg.mpr hr)
    linarith only [R.n3, this]
  have m2 := mul_nonneg (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr ht1)) e2
  have := R.n1
  unfold wlen heavy
  linarith only [m1, m2, this]

/-- The product of the lengths of two points on the chords. -/
theorem low {r s X Y M : ℝ} (hr : P ≤ r) (hs : P ≤ s) (hr1 : r ≤ 1) (hs1 : s ≤ 1) (hrs : P + Q ≤ r + s) (hX : 0 ≤ X) (hX1 : X ≤ t^2)
    (hY : 0 ≤ Y) (hY1 : Y ≤ t^2) (hM : 0 ≤ M) (hM1 : M ≤ 0.811) (h : M^2 = (r+(1-r)*X)*(s+(1-s)*Y)) :
    p + c*(X+Y+X*Y) + lam/2*(r+s-P-Q) ≤ M := by
  have P0 := R.P0; have PQ := R.PQ; have Q1 := R.Q1; have t0 := R.t0; have t1 := R.t1; have p0 := R.p0; have c0 := R.c0; have l0 := R.l0
  have t2 : t^2 ≤ 1 := pow_le_one₀ t0 t1
  obtain ⟨u, u0, u1, u2, u3⟩ : ∃ u, 0 ≤ u ∧ u ≤ Q - P ∧ P + u ≤ r ∧ Q - u ≤ s :=
    ⟨max 0 (Q - s), le_max_left _ _, max_le (by linarith) (by linarith), by
      have : max 0 (Q - s) ≤ r - P := max_le (by linarith) (by linarith)
      linarith, by linarith [le_max_right 0 (Q - s)]⟩
  set Λ := X+Y+X*Y
  have XY : X*Y ≤ t^2/2*(X+Y) := by linarith only [mul_le_mul_of_nonneg_left hX1 hY, mul_le_mul_of_nonneg_left hY1 hX]
  have XY0 : 0 ≤ X*Y := mul_nonneg hX hY
  have L0 : 0 ≤ Λ := by positivity
  have L1 : Λ^2 ≤ 2*t^2*(1+t^2/2)^2*(X+Y) := by
    have a : Λ ≤ (1+t^2/2)*(X+Y) := by simp only [Λ]; linarith
    have b : (X+Y)^2 ≤ 2*t^2*(X+Y) := by linarith only [mul_nonneg (add_nonneg hX hY) (show 0 ≤ 2*t^2 - (X+Y) by linarith)]
    calc Λ^2 ≤ ((1+t^2/2)*(X+Y))^2 := by gcongr
      _ = (1+t^2/2)^2*(X+Y)^2 := by ring
      _ ≤ (1+t^2/2)^2*(2*t^2*(X+Y)) := by gcongr
      _ = _ := by ring
  have base : (p + c*Λ)^2 ≤ P*Q + P*(1-Q)*(X+Y) + (1-P)*(1-Q)*(X*Y) := by
    have a := mul_le_mul_of_nonneg_left L1 (sq_nonneg c)
    have b := mul_le_mul_of_nonneg_right R.n8 (add_nonneg hX hY)
    have d := mul_le_mul_of_nonpos_left XY R.n7
    have e := R.n6
    simp only [Λ] at a ⊢
    linear_combination a + b + d + e
  have mid : (P+u+(1-(P+u))*X)*(Q-u+(1-(Q-u))*Y) = P*Q + P*(1-Q)*(X+Y) + (1-P)*(1-Q)*(X*Y) + ((Q-P-u)*X + u*Y + (1-X)*(1-Y)*(u*(Q-P-u))) := by ring
  have mid0 : 0 ≤ (Q-P-u)*X + u*Y + (1-X)*(1-Y)*(u*(Q-P-u)) := by
    have : 0 ≤ Q-P-u := by linarith
    have : 0 ≤ 1-X := by linarith
    have : 0 ≤ 1-Y := by linarith
    positivity
  have inc : (P+u+(1-(P+u))*X)*(Q-u+(1-(Q-u))*Y) + (1-t^2)*P*(r+s-P-Q) ≤ (r+(1-r)*X)*(s+(1-s)*Y) := by
    have a1 : P ≤ P+u+(1-(P+u))*X := by linarith only [u0, mul_nonneg (show 0 ≤ 1-(P+u) by linarith) hX]
    have b1 : P ≤ s+(1-s)*Y := by linarith only [hs, mul_nonneg (show 0 ≤ 1-s by linarith) hY]
    have x1 : (1-t^2) ≤ 1-X := by linarith
    have y1 : (1-t^2) ≤ 1-Y := by linarith
    have k0 : 0 ≤ 1-t^2 := by linarith
    have m1 : (1-t^2)*P*(r-(P+u)) ≤ (1-X)*(s+(1-s)*Y)*(r-(P+u)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul x1 b1 (by linarith) (by linarith)) (by linarith)
    have m2 : (1-t^2)*P*(s-(Q-u)) ≤ (1-Y)*(P+u+(1-(P+u))*X)*(s-(Q-u)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul y1 a1 (by linarith) (by linarith)) (by linarith)
    linarith only [m1, m2]
  set m := p + c*Λ
  have m0 : 0 ≤ m := by positivity
  set δ := r+s-P-Q
  have d0 : 0 ≤ δ := by simp only [δ]; linarith
  have key : m^2 + lam*0.811*δ ≤ M^2 := by
    have := mul_le_mul_of_nonneg_right R.n5 d0
    rw [h]; linarith
  have mM : m ≤ M := by
    refine le_of_sq_le_sq ?_ hM
    have := mul_nonneg (mul_nonneg l0 (show (0:ℝ) ≤ 0.811 by norm_num)) d0
    linarith
  linarith only [key, mul_nonneg (sub_nonneg.mpr mM) (show 0 ≤ 2*0.811 - (M+m) by linarith)]

omit R in
def penalty (p c s : ℝ) := s-p+(s-p)^2/(4*c)
omit R in
def weighted (a b p q r s : ℝ) := (1+a)*(1+b)*p + (1+a)*(1-b)*q + (1-a)*(1+b)*r + (1-a)*(1-b)*s

theorem weighted_ineq (s x : ℝ) : x*(s-p) ≤ c*x^2 + (s-p)^2/(4*c) := by
  have c0 := R.c0
  rw [← sub_nonneg]
  have : c*x^2 + (s-p)^2/(4*c) - x*(s-p) = (2*c*x-(s-p))^2/(4*c) := by field_simp; ring
  rw [this]; positivity

theorem penalty_bound (a b e f g h : ℝ) :
    weighted a b e f g h ≤ 4*p + 4*c*(a^2+b^2+a^2*b^2) + penalty p c e + penalty p c f + penalty p c g + penalty p c h := by
  unfold weighted penalty
  linear_combination weighted_ineq R e ((1+a)*(1+b)-1) + weighted_ineq R f ((1+a)*(1-b)-1) +
    weighted_ineq R g ((1-a)*(1+b)-1) + weighted_ineq R h ((1-a)*(1-b)-1)

theorem side_numeric {a b : ℝ} : 0.811-p ≤ (0.811 - S)/4 * ((1-a)*(1-b)) + c*(a^2+b^2) := by
  have c0 := R.c0
  set d := (0.811-S)/4
  have d0 : 0 < d := by have := R.S0; simp only [d]; linarith
  have n : (0.811-p) * (2*c+d) ≤ 2*c*d := R.n9
  have hd : d ≤ 2*c := R.n10
  have k : 0 < 2*c+d := by positivity
  have e : (2*c+d)*(d * ((1-a)*(1-b)) + c*(a^2+b^2)) - 2*c*d = ((2*c+d)*(a+b)/2 - d)^2 + (2*c+d)*(2*c-d)*(a-b)^2/4 := by ring
  have : 0 ≤ (2*c+d)*(d * ((1-a)*(1-b)) + c*(a^2+b^2)) - 2*c*d := by
    rw [e]; have : 0 ≤ 2*c-d := by linarith
    positivity
  have : (2*c+d)*(0.811-p) ≤ (2*c+d)*(d * ((1-a)*(1-b)) + c*(a^2+b^2)) := by linarith
  exact le_of_mul_le_mul_left this k

/-! ### Points of the chords -/
omit R

def blend (x y : V) (a : ℝ) : V := ((1+a)/2) • x + ((1-a)/2) • y

theorem blend_len {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (a : ℝ) :
    ‖blend x y a‖^2 = wlen ((1 + ⟪x,y⟫)/2) a := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [blend,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq y, real_inner_comm x y, hx, hy, wlen]
  ring

theorem blend_dot (x y z w : V) (a b : ℝ) :
    4 * ⟪blend x y a, blend z w b⟫ = weighted a b ⟪x,z⟫ ⟪x,w⟫ ⟪y,z⟫ ⟪y,w⟫ := by
  simp only [blend,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,weighted]
  ring

theorem blend_cap {x z w : V} {b : ℝ} (hb : |b| ≤ 1) (hxz : ⟪x,z⟫ ≤ 0.811) (hxw : ⟪x,w⟫ ≤ 0.811) : ⟪x,blend z w b⟫ ≤ 0.811 := by
  simp only [blend, inner_add_right, real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left hxz (show 0 ≤ 1+b by linarith [(abs_le.mp hb).1]),
    mul_le_mul_of_nonneg_left hxw (sub_nonneg.mpr (abs_le.mp hb).2)]

theorem heavy_cap {x y z w : V} {a b : ℝ} (hc : ‖blend z w b‖ • blend x y a = ‖blend x y a‖ • blend z w b)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hb : |b| ≤ 1) (hxz : ⟪x,z⟫ ≤ 0.811) (hxw : ⟪x,w⟫ ≤ 0.811) (hyz : ⟪y,z⟫ ≤ 0.811) (hyw : ⟪y,w⟫ ≤ 0.811) :
    ‖blend z w b‖ * heavy ((1+⟪x,y⟫)/2) |a| ≤ 0.811 * ‖blend x y a‖ := by
  have end_cap : ∀ p : V, ⟪p,z⟫ ≤ 0.811 → ⟪p,w⟫ ≤ 0.811 → ‖blend z w b‖ * ⟪p, blend x y a⟫ ≤ 0.811 * ‖blend x y a‖ := fun p hpz hpw => by
    have he := congrArg (fun v : V => ⟪p,v⟫) hc
    rw [real_inner_smul_right,real_inner_smul_right] at he
    exact he.trans_le ((mul_le_mul_of_nonneg_left (blend_cap hb hpz hpw) (norm_nonneg _)).trans_eq (mul_comm _ _))
  unfold heavy
  rcases le_total 0 a with ha|ha
  · have he := end_cap x hxz hxw
    simp only [blend, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq x, hx, abs_of_nonneg ha] at he ⊢
    linarith only [he]
  · have he := end_cap y hyz hyw
    simp only [blend, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq y, hy, real_inner_comm x y, abs_of_nonpos ha] at he ⊢
    linarith only [he]

/-- The point of the arc which divides the chord in the ratio `q : p`. -/
theorem to_blend (x y : V) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : |(p-q)/(p+q)| < 1 ∧ p • x + q • y = (p+q) • blend x y ((p-q)/(p+q)) := by
  have s : 0 < p+q := by linarith
  refine ⟨by rw [abs_div, abs_of_pos s, div_lt_one s, abs_lt]; constructor <;> linarith, ?_⟩
  unfold blend
  rw [smul_add, smul_smul, smul_smul]
  congr 2 <;> field_simp <;> ring

theorem inner_le_one {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ⟪x,y⟫ ≤ 1 := by
  have := real_inner_le_norm x y; rwa [hx, hy, one_mul] at this

include R in
theorem arcs {x y z w : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hc : ∃ p q r s : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ 0 < s ∧ p • x + q • y = r • z + s • w)
    (hxz : ⟪x,z⟫ ≤ 0.811) (hxw : ⟪x,w⟫ ≤ 0.811) (hyz : ⟪y,z⟫ ≤ 0.811) (hyw : ⟪y,w⟫ ≤ 0.811)
    (h1 : P ≤ (1+⟪x,y⟫)/2) (h2 : P ≤ (1+⟪z,w⟫)/2) (h3 : P + Q ≤ (1+⟪x,y⟫)/2 + (1+⟪z,w⟫)/2) :
    (S ≤ ⟪x,z⟫ ∧ S ≤ ⟪x,w⟫ ∧ S ≤ ⟪y,z⟫ ∧ S ≤ ⟪y,w⟫) ∧ (⟪x,y⟫ ≤ T ∧ ⟪z,w⟫ ≤ T) ∧
      0 ≤ penalty p c ⟪x,z⟫ + penalty p c ⟪x,w⟫ + penalty p c ⟪y,z⟫ + penalty p c ⟪y,w⟫ -
        lam * (⟪x,y⟫ + ⟪z,w⟫ + 2 - 2*(P+Q)) := by
  have P0 := R.P0
  have t0 := R.t0
  obtain ⟨p1, q1, r1, s1, hp, hq, hr, hs, e⟩ := hc
  obtain ⟨ha, ea⟩ := to_blend x y hp hq
  obtain ⟨hb, eb⟩ := to_blend z w hr hs
  set a := (p1-q1)/(p1+q1)
  set b := (r1-s1)/(r1+s1)
  rw [ea, eb] at e
  set L := blend x y a
  set M := blend z w b
  have k1 : 0 < p1+q1 := by linarith
  have k2 : 0 < r1+s1 := by linarith
  have n : (p1+q1) * ‖L‖ = (r1+s1) * ‖M‖ := by
    have := congrArg norm e
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg k1.le, Real.norm_of_nonneg k2.le] at this
  have c1 : ‖M‖ • L = ‖L‖ • M := by
    have : (p1+q1) • (‖M‖ • L) = (p1+q1) • (‖L‖ • M) := by
      rw [smul_comm, e, smul_smul, smul_smul, n, mul_comm]
    exact smul_right_injective V k1.ne' this
  have r1' := inner_le_one hx hy
  have s1' := inner_le_one hz hw
  have lL : ‖L‖^2 = _ := blend_len hx hy a
  have lM : ‖M‖^2 = _ := blend_len hz hw b
  have PL : P ≤ ‖L‖^2 := by rw [lL]; unfold wlen; linarith only [h1, mul_nonneg (show 0 ≤ 1-(1+⟪x,y⟫)/2 by linarith) (sq_nonneg a)]
  have PM : P ≤ ‖M‖^2 := by rw [lM]; unfold wlen; linarith only [h2, mul_nonneg (show 0 ≤ 1-(1+⟪z,w⟫)/2 by linarith) (sq_nonneg b)]
  have small : ∀ {r a l m : ℝ}, P ≤ r → r ≤ 1 → |a| < 1 → l^2 = wlen r a → 0 ≤ m → P ≤ m^2 → m * heavy r |a| ≤ 0.811 * l → |a| < t := fun {r a l m} hr hr1 ha hl hm hPm hh => by
    by_contra! bad
    have k := test_pos R hr hr1 bad ha.le
    have hn : 0 ≤ heavy r |a| := by unfold heavy; have := mul_nonneg (sub_nonneg.mpr hr1) (abs_nonneg a); linarith
    have e : wlen r |a| = l^2 := by rw [hl]; simp [wlen]
    rw [e] at k
    have := pow_le_pow_left₀ (mul_nonneg hm hn) hh 2
    have := mul_le_mul_of_nonneg_right hPm (sq_nonneg (heavy r |a|))
    linarith
  have c2 : ‖L‖ • M = ‖M‖ • L := c1.symm
  have sa := small h1 (by linarith) ha lL (norm_nonneg M) PM (heavy_cap c1 hx hy hb.le hxz hxw hyz hyw)
  have sb := small h2 (by linarith) hb lM (norm_nonneg L) PL (heavy_cap c2 hz hw ha.le (by rwa [real_inner_comm]) (by rwa [real_inner_comm]) (by rwa [real_inner_comm]) (by rwa [real_inner_comm]))
  have a2 : a^2 ≤ t^2 := sq_le_sq' (by linarith [(abs_lt.mp sa).1]) (abs_lt.mp sa).2.le
  have b2 : b^2 ≤ t^2 := sq_le_sq' (by linarith [(abs_lt.mp sb).1]) (abs_lt.mp sb).2.le
  have M0 : 0 < ‖M‖ := by
    rcases (norm_nonneg M).lt_or_eq with h | h
    · exact h
    · rw [← h] at PM; linarith
  have ip : ⟪L, M⟫ = ‖L‖ * ‖M‖ := by
    have he := congrArg (fun v : V => ⟪v,M⟫) c1
    simp only [real_inner_smul_left, real_inner_self_eq_norm_sq] at he
    exact mul_left_cancel₀ M0.ne' (by linarith only [he])
  have bl := blend_dot x y z w a b
  have cap : ‖L‖ * ‖M‖ ≤ 0.811 := by
    rw [← ip, real_inner_comm]
    exact blend_cap ha.le (by rw [real_inner_comm]; exact blend_cap hb.le hxz hxw) (by rw [real_inner_comm]; exact blend_cap hb.le hyz hyw)
  have lo := low R h1 h2 (by linarith) (by linarith) h3 (sq_nonneg a) a2 (sq_nonneg b) b2 (by positivity) cap (by rw [mul_pow, lL, lM]; rfl)
  have l0 := R.l0
  have c0 := R.c0
  have bl' : 4 * (‖L‖ * ‖M‖) = weighted a b ⟪x,z⟫ ⟪x,w⟫ ⟪y,z⟫ ⟪y,w⟫ := by rw [← ip]; exact bl
  have side : ∀ {a b e f g h : ℝ}, |a| < 1 → |b| < 1 → f ≤ 0.811 → g ≤ 0.811 → h ≤ 0.811 → 4*(p + c*(a^2+b^2)) ≤ weighted a b e f g h → S ≤ e := fun {a b e f g h} ha hb hf hg hh hl => by
    have a1 := abs_lt.mp ha
    have b1 := abs_lt.mp hb
    by_contra! bad
    have n := side_numeric R (a := -a) (b := -b)
    unfold weighted at hl
    have m1 := mul_lt_mul_of_pos_left bad (mul_pos (show 0 < 1+a by linarith) (show 0 < 1+b by linarith))
    have m2 := mul_le_mul_of_nonneg_left hf (mul_nonneg (show 0 ≤ 1+a by linarith) (show 0 ≤ 1-b by linarith))
    have m3 := mul_le_mul_of_nonneg_left hg (mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ 1+b by linarith))
    have m4 := mul_le_mul_of_nonneg_left hh (mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ 1-b by linarith))
    linarith only [hl, n, m1, m2, m3, m4]
  have δ0 := mul_nonneg l0 (sub_nonneg.mpr h3)
  have base : 4*(p + c*(a^2+b^2)) ≤ weighted a b ⟪x,z⟫ ⟪x,w⟫ ⟪y,z⟫ ⟪y,w⟫ := by
    rw [← bl']
    have := mul_nonneg c0.le (mul_nonneg (sq_nonneg a) (sq_nonneg b))
    linarith only [lo, this, δ0]
  refine ⟨⟨side ha hb hxw hyz hyw base, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · refine side ha (b := -b) (by rwa [abs_neg]) hxz hyw hyz ?_
    unfold weighted at base ⊢; linarith only [base]
  · refine side (a := -a) (by rwa [abs_neg]) hb hyw hxz hxw ?_
    unfold weighted at base ⊢; linarith only [base]
  · refine side (a := -a) (b := -b) (by rwa [abs_neg]) (by rwa [abs_neg]) hyz hxw hxz ?_
    unfold weighted at base ⊢; linarith only [base]
  · have k : ‖L‖^2 * ‖M‖^2 ≤ 0.811^2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) cap 2
    have l1 : (1+⟪x,y⟫)/2 ≤ ‖L‖^2 := by rw [lL]; unfold wlen; linarith only [mul_nonneg (show 0 ≤ 1-(1+⟪x,y⟫)/2 by linarith) (sq_nonneg a)]
    have := mul_le_mul l1 PM (by linarith) (sq_nonneg _)
    have n4 := R.n4
    exact le_of_mul_le_mul_left (by linarith : P * ⟪x,y⟫ ≤ P * T) (by linarith)
  · have k : ‖L‖^2 * ‖M‖^2 ≤ 0.811^2 := by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) cap 2
    have l1 : (1+⟪z,w⟫)/2 ≤ ‖M‖^2 := by rw [lM]; unfold wlen; linarith only [mul_nonneg (show 0 ≤ 1-(1+⟪z,w⟫)/2 by linarith) (sq_nonneg b)]
    have := mul_le_mul PL l1 (by linarith) (sq_nonneg _)
    have n4 := R.n4
    exact le_of_mul_le_mul_left (by linarith : P * ⟪z,w⟫ ≤ P * T) (by linarith)
  · have pb := penalty_bound R a b ⟪x,z⟫ ⟪x,w⟫ ⟪y,z⟫ ⟪y,w⟫
    linarith only [pb, bl', lo]

/-- Rows (b) and (c). -/
theorem rowB : Row 0.7605 0.7605 0.7605 0.242 0.1163 0.882 0.552 0.730 := by constructor <;> norm_num
theorem rowC : Row 0.7545 0.771 0.7627 0.269 0.1094 0.863 0.563 0.744 := by constructor <;> norm_num

end P24.Sep.Arc
