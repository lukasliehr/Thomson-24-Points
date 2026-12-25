import P24.PlanTrig
import P24.HullCircularGaps

/-! Directions around the normal of a face (A24, no common neighbour): elementary part. -/

namespace P24.Pair
open CaseGeometry
noncomputable section

/-- An angle in `[0, 2π]` whose cosine is at most `cos A`. -/
theorem ge_of_cos {φ A : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 2 * Real.pi) (a0 : 0 ≤ A) (a1 : A ≤ Real.pi)
    (c : Real.cos φ ≤ Real.cos A) : A ≤ φ ∧ φ ≤ 2 * Real.pi - A := by
  constructor
  · by_contra! x
    exact absurd c (not_le.mpr (Real.cos_lt_cos_of_nonneg_of_le_pi h0 a1 x))
  · by_contra! x
    have e : Real.cos φ = Real.cos (2 * Real.pi - φ) := (Real.cos_two_pi_sub φ).symm
    rw [e] at c
    exact absurd c (not_le.mpr (Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) a1 (by linarith)))

/-- Positions `x` on an arc of length `L`. -/
theorem arc_one {L x u1 u2 v1 v2 m : ℝ} (h1 : u1 ≤ x) (h2 : u2 ≤ L - x) (h : v1 ≤ x ∨ v2 ≤ L - x) (m1 : m ≤ v1 + u2)
    (m2 : m ≤ u1 + v2) : m ≤ L := by rcases h with h | h <;> linarith
theorem arc_two {L x y u1 u2 c : ℝ} (h1 : u1 ≤ x) (h2 : u2 ≤ L - x) (k1 : u1 ≤ y) (k2 : u2 ≤ L - y) (d : c ≤ |x - y|) :
    u1 + c + u2 ≤ L := by rcases le_abs.mp d with h | h <;> linarith
theorem arc_three {L x y z u1 u2 c : ℝ} (h1 : u1 ≤ x) (h2 : u2 ≤ L - x) (k1 : u1 ≤ y) (k2 : u2 ≤ L - y) (l1 : u1 ≤ z)
    (l2 : u2 ≤ L - z) (c0 : 0 ≤ c) (d : c ≤ |x - y|) (e : c ≤ |x - z|) (f : c ≤ |y - z|) : u1 + 2 * c + u2 ≤ L := by
  rcases le_abs.mp d with h | h <;> rcases le_abs.mp e with k | k <;> rcases le_abs.mp f with l | l <;> linarith

/-- Position `x` of a corner; the two points are at `0` and `q`. -/
structure Corner (q u1 u2 v1 v2 x : ℝ) : Prop where
  a : u1 ≤ x ∧ x ≤ 2 * Real.pi - u1
  b : u2 ≤ |x - q|
  c : (v1 ≤ x ∧ x ≤ 2 * Real.pi - v1) ∨ v2 ≤ |x - q|

theorem Corner.side {q u1 u2 v1 v2 x : ℝ} (h : Corner q u1 u2 v1 v2 x) (p2 : 0 < u2) (w2 : 0 < v2) :
    (u1 ≤ x ∧ u2 ≤ q - x ∧ (v1 ≤ x ∨ v2 ≤ q - x)) ∨
    (u1 ≤ 2 * Real.pi - x ∧ u2 ≤ (2 * Real.pi - q) - (2 * Real.pi - x) ∧
      (v1 ≤ 2 * Real.pi - x ∨ v2 ≤ (2 * Real.pi - q) - (2 * Real.pi - x))) := by
  obtain ⟨⟨a, a'⟩, b, c⟩ := h
  rcases le_total x q with s | s
  · left
    rw [abs_of_nonpos (by linarith)] at b c
    refine ⟨a, by linarith, ?_⟩
    rcases c with c | c
    · exact Or.inl c.1
    · exact Or.inr (by linarith)
  · right
    rw [abs_of_nonneg (by linarith)] at b c
    refine ⟨by linarith, by linarith, ?_⟩
    rcases c with c | c
    · exact Or.inl (by linarith [c.2])
    · exact Or.inr (by linarith)

theorem planar {q x y z u1 u2 v1 v2 c w m : ℝ} (hw : w ≤ q) (hw' : q ≤ 2 * Real.pi - w) (c0 : 0 ≤ c) (p2 : 0 < u2) (w2 : 0 < v2)
    (hx : Corner q u1 u2 v1 v2 x) (hy : Corner q u1 u2 v1 v2 y) (hz : Corner q u1 u2 v1 v2 z)
    (xy : c ≤ |x - y|) (xz : c ≤ |x - z|) (yz : c ≤ |y - z|) (m1 : m ≤ v1 + u2) (m2 : m ≤ u1 + v2)
    (s1 : 2 * Real.pi < u1 + c + u2 + m) (s2 : 2 * Real.pi < u1 + 2 * c + u2 + w) : False := by
  have r (a b : ℝ) : |(2 * Real.pi - a) - (2 * Real.pi - b)| = |a - b| := by rw [abs_sub_comm]; congr 1; ring
  rw [← r] at xy xz yz
  have xy' := r x y ▸ xy
  have xz' := r x z ▸ xz
  have yz' := r y z ▸ yz
  rcases hx.side p2 w2 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;> rcases hy.side p2 w2 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
    rcases hz.side p2 w2 with ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩
  · linarith [arc_three a1 a2 b1 b2 d1 d2 c0 xy' xz' yz']
  · linarith [arc_two a1 a2 b1 b2 xy', arc_one d1 d2 d3 m1 m2]
  · linarith [arc_two a1 a2 d1 d2 xz', arc_one b1 b2 b3 m1 m2]
  · linarith [arc_two b1 b2 d1 d2 yz, arc_one a1 a2 a3 m1 m2]
  · linarith [arc_two b1 b2 d1 d2 yz', arc_one a1 a2 a3 m1 m2]
  · linarith [arc_two a1 a2 d1 d2 xz, arc_one b1 b2 b3 m1 m2]
  · linarith [arc_two a1 a2 b1 b2 xy, arc_one d1 d2 d3 m1 m2]
  · linarith [arc_three a1 a2 b1 b2 d1 d2 c0 xy xz yz]

/-! Lower bounds for the angles as linear functions of `s = (P·n)/h`. -/
def La (s : ℝ) : ℝ := 0.9716 + 1.495 * (s - 0.8519)
def Lb (s : ℝ) : ℝ := 0.158 + 1.495 * (s - 0.8519)

theorem cos_low (n : ℕ) {x v : ℝ} (h0 : 0 ≤ x) (h : v ≤ Plan.Cs (2 * n + 1) x) : v ≤ Real.cos x := by
  have t := (Plan.taylor (2 * n + 1)).1 x h0
  rw [pow_succ, pow_mul] at t
  norm_num at t
  linarith

theorem La_cos {s : ℝ} (s0 : 0.8519 ≤ s) (s1 : s ≤ 1) : 1.69 - 1.322 * s ≤ Real.cos (La s) := by
  have e0 : 1.69 - 1.322 * 0.8519 ≤ Real.cos 0.9716 :=
    cos_low 1 (by norm_num) (by norm_num [Plan.Cs, Plan.pw, Nat.factorial])
  have e1 : 1.69 - 1.322 ≤ Real.cos 1.1930095 :=
    cos_low 1 (by norm_num) (by norm_num [Plan.Cs, Plan.pw, Nat.factorial])
  have p := Real.pi_gt_d2
  have conc := strictConcaveOn_cos_Icc.concaveOn.2 (show (0.9716:ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith, by linarith⟩)
    (show (1.1930095:ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith, by linarith⟩)
    (show (0:ℝ) ≤ (1 - s) / 0.1481 from div_nonneg (by linarith) (by norm_num))
    (show (0:ℝ) ≤ (s - 0.8519) / 0.1481 from div_nonneg (by linarith) (by norm_num)) (by field_simp; ring)
  simp only [smul_eq_mul] at conc
  rw [show (1 - s) / 0.1481 * 0.9716 + (s - 0.8519) / 0.1481 * 1.1930095 = La s by unfold La; field_simp; ring] at conc
  refine le_trans ?_ conc
  have a := mul_le_mul_of_nonneg_left e0 (div_nonneg (by linarith : 0 ≤ 1 - s) (by norm_num : (0:ℝ) ≤ 0.1481))
  have b := mul_le_mul_of_nonneg_left e1 (div_nonneg (by linarith : 0 ≤ s - 0.8519) (by norm_num : (0:ℝ) ≤ 0.1481))
  refine le_trans (le_of_eq ?_) (add_le_add a b)
  field_simp; ring

theorem Lb_cos {s : ℝ} (s0 : 0.8519 ≤ s) : -Lb s ≤ Real.cos (Real.pi / 2 + Lb s) := by
  rw [add_comm, Real.cos_add_pi_div_two]
  have : 0 ≤ Lb s := by unfold Lb; linarith
  linarith [Real.sin_le this]

theorem polyA {s H : ℝ} (s0 : 0.8519 ≤ s) (s1 : s ≤ 1) (h0 : 0.7056 ≤ H) (h1 : s * H ≤ 0.811) :
    (0.811 - s * H) ^ 2 ≤ (1.69 - 1.322 * s) ^ 2 * ((1 - s ^ 2 * H) * (1 - H)) := by
  have sp : 0 < s := by linarith
  have low : (0.811 - s * 0.7056) ^ 2 ≤ (1.69 - 1.322 * s) ^ 2 * ((1 - s ^ 2 * 0.7056) * (1 - 0.7056)) := by
    obtain ⟨x, rfl⟩ : ∃ x, s = 0.8519 + x := ⟨s - 0.8519, by ring⟩
    have x0 : 0 ≤ x := by linarith
    have x1 : x ≤ 0.1481 := by linarith
    nlinarith [mul_nonneg x0 (sub_nonneg.mpr x1), mul_nonneg (mul_nonneg x0 (sub_nonneg.mpr x1)) x0, pow_nonneg x0 3,
      mul_nonneg (mul_nonneg x0 (sub_nonneg.mpr x1)) (sub_nonneg.mpr x1), pow_nonneg x0 2, sq_nonneg (x - 0.074),
      mul_nonneg (pow_nonneg x0 3) (sub_nonneg.mpr x1), sq_nonneg (x * (x - 0.074))]
  set L := 1.69 - 1.322 * s
  have L0 : 0 ≤ L := by simp only [L]; linarith
  have L1 : L ≤ 1 := by simp only [L]; linarith
  have L2 : L ^ 2 ≤ 1 := pow_le_one₀ L0 L1
  have u0 : 0 ≤ 0.811 - s * H := by linarith
  have k0 : 0 < 0.811 - s * 0.7056 := by linarith
  have d0 : 0 ≤ s * (H - 0.7056) := mul_nonneg sp.le (by linarith)
  have id : s * (0.811 - s * 0.7056) * (L ^ 2 * ((1 - s ^ 2 * H) * (1 - H)) - (0.811 - s * H) ^ 2) =
      s * (0.811 - s * H) * (L ^ 2 * ((1 - s ^ 2 * 0.7056) * (1 - 0.7056)) - (0.811 - s * 0.7056) ^ 2) +
      s * (H - 0.7056) * (L ^ 2 * ((1 - 0.811 * s) * (s - 0.811))) +
      s * (1 - L ^ 2) * (s * (H - 0.7056)) * (0.811 - s * H) * (0.811 - s * 0.7056) := by ring
  have t1 := mul_nonneg (mul_nonneg sp.le u0) (sub_nonneg.mpr low)
  have t2 : 0 ≤ s * (H - 0.7056) * (L ^ 2 * ((1 - 0.811 * s) * (s - 0.811))) :=
    mul_nonneg d0 (mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (by linarith)))
  have t3 : 0 ≤ s * (1 - L ^ 2) * (s * (H - 0.7056)) * (0.811 - s * H) * (0.811 - s * 0.7056) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg sp.le (by linarith)) d0) u0) k0.le
  have t : 0 ≤ s * (0.811 - s * 0.7056) * (L ^ 2 * ((1 - s ^ 2 * H) * (1 - H)) - (0.811 - s * H) ^ 2) := by
    rw [id]; exact add_nonneg (add_nonneg t1 t2) t3
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right t (mul_pos sp k0))

theorem polyB {s H : ℝ} (s0 : 0.8519 ≤ s) (s1 : s ≤ 1) (h0 : 0.7056 ≤ H) (h1 : H ≤ 1) :
    Lb s ^ 2 * ((1 - s ^ 2 * H) * (1 - H)) ≤ (s * H - 0.54) ^ 2 := by
  have low : Lb s ^ 2 * ((1 - s ^ 2 * 0.7056) * (1 - 0.7056)) ≤ (s * 0.7056 - 0.54) ^ 2 := by
    unfold Lb
    obtain ⟨x, rfl⟩ : ∃ x, s = 0.8519 + x := ⟨s - 0.8519, by ring⟩
    have x0 : 0 ≤ x := by linarith
    have x1 : x ≤ 0.1481 := by linarith
    nlinarith [mul_nonneg x0 (sub_nonneg.mpr x1), mul_nonneg (mul_nonneg x0 (sub_nonneg.mpr x1)) x0, pow_nonneg x0 3,
      pow_nonneg x0 2]
  have b : 0 ≤ s ^ 2 * (H + 0.7056) - 1.08 * s + Lb s ^ 2 * (1 + s ^ 2 - s ^ 2 * (H + 0.7056)) := by
    have a1 : 0 ≤ s ^ 2 * (H + 0.7056) - 1.08 * s := by nlinarith
    have a2 : 0 ≤ 1 + s ^ 2 - s ^ 2 * (H + 0.7056) := by nlinarith
    exact add_nonneg a1 (mul_nonneg (sq_nonneg _) a2)
  have c := mul_nonneg (sub_nonneg.mpr h0) b
  linear_combination low + c

end
end P24.Pair
