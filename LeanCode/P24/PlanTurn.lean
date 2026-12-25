import P24.PlanStar

/-! Oriented angles around a vertex: `tu Y i a b` is the counterclockwise angle from `Y a` to `Y b` seen from `Y i`. -/

namespace P24.Plan
open Finset CaseGeometry TangentCircle
open scoped RealInnerProductSpace ComplexConjugate
noncomputable section

theorem oriented_frame (r : V) (hr : ‖r‖ = 1) :
    ∃ F : TangentFrame r, ∀ a b, (conj (F.project a) * F.project b).im = sideMap r a b := by
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict fun _ => r) :=
    ⟨fun _ => hr, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have b0 := hb 0 (Set.mem_singleton 0)
  obtain ⟨s, hs⟩ : ∃ s, s = sideMap r (b 1) (b 2) := ⟨_, rfl⟩
  have o01 : ⟪r, b 1⟫ = 0 := b0 ▸ b.orthonormal.2 (by decide)
  have o02 : ⟪r, b 2⟫ = 0 := b0 ▸ b.orthonormal.2 (by decide)
  have o12 : ⟪b 1, b 2⟫ = 0 := b.orthonormal.2 (by decide)
  have s2 : s * s = 1 := by
    have h := PhysicalFace.oriented_sq r (b 1) (b 2) hr (b.orthonormal.1 1) (b.orthonormal.1 2)
    rw [o01, o02, o12] at h
    change sideMap r (b 1) (b 2) ^ 2 = _ at h
    rw [← hs] at h; nlinarith
  let z : V →ₗ[ℝ] ℂ := {
    toFun := fun x => ⟨⟪b 1, x⟫, s * ⟪b 2, x⟫⟩
    map_add' := by intro x y; apply Complex.ext <;> simp [inner_add_right]; ring
    map_smul' := by intro t x; apply Complex.ext <;> simp [real_inner_smul_right]; ring }
  have ex (x : V) : x = ⟪r, x⟫ • r + ⟪b 1, x⟫ • b 1 + ⟪b 2, x⟫ • b 2 := by
    have h := b.sum_repr x
    rw [Fin.sum_univ_three, b.repr_apply_apply, b.repr_apply_apply, b.repr_apply_apply, b0] at h
    exact h.symm
  refine ⟨⟨z, fun x y => ?_⟩, fun x y => ?_⟩
  · have eq := b.sum_inner_mul_inner x y
    rw [Fin.sum_univ_three, b0, real_inner_comm r x, real_inner_comm (b 1) x, real_inner_comm (b 2) x] at eq
    change ((⟨⟪b 1, x⟫, s * ⟪b 2, x⟫⟩ : ℂ) * conj (⟨⟪b 1, y⟫, s * ⟪b 2, y⟫⟩ : ℂ)).re = _
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linear_combination eq + ⟪b 2, x⟫ * ⟪b 2, y⟫ * s2
  · change (conj (⟨⟪b 1, x⟫, s * ⟪b 2, x⟫⟩ : ℂ) * (⟨⟪b 1, y⟫, s * ⟪b 2, y⟫⟩ : ℂ)).im = _
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
    have h : sideMap r x y = (⟪b 1, x⟫ * ⟪b 2, y⟫ - ⟪b 2, x⟫ * ⟪b 1, y⟫) * s := by
      rw [hs]
      conv_lhs => rw [ex y]
      simp only [map_add, map_smul, side_first, smul_eq_mul]
      rw [show sideMap r x (b 1) = -sideMap r (b 1) x by rw [← side_cyclic r x, side_reverse, side_cyclic],
        show sideMap r x (b 2) = -sideMap r (b 2) x by rw [← side_cyclic r x, side_reverse, side_cyclic]]
      conv_lhs => rw [ex x]
      simp only [map_add, map_smul, side_first, side_second, smul_eq_mul]
      rw [show sideMap r (b 2) (b 1) = -sideMap r (b 1) (b 2) by rw [← side_cyclic r (b 2), side_reverse, side_cyclic]]
      ring
    rw [h]; ring

def frame {Y : Config} (hy : admissible Y) (i : Label) : TangentFrame (Y i) := (oriented_frame (Y i) (hy.2 i)).choose
theorem frame_im {Y : Config} (hy : admissible Y) (i : Label) (a b : V) :
    (conj ((frame hy i).project a) * (frame hy i).project b).im = sideMap (Y i) a b :=
  (oriented_frame (Y i) (hy.2 i)).choose_spec a b

/-- counterclockwise angle from `a` to `b` at `i`, in `(0, 2π]` -/
def tu {Y : Config} (hy : admissible Y) (i a b : Label) : ℝ := turn (frame hy i) a b

/-- the length factor of the tangent components -/
def fac (Y : Config) (i a b : Label) : ℝ := Real.sqrt ((1 - prod Y i a ^ 2) * (1 - prod Y i b ^ 2))

section
variable {Y : Config} (hy : admissible Y)

theorem proj_norm (i a : Label) : ‖(frame hy i).project (Y a)‖ = Real.sqrt (1 - prod Y i a ^ 2) := by
  have h := (frame hy i).norm_sq (Y a)
  rw [hy.2 a, one_pow] at h
  unfold prod; rw [← h, Real.sqrt_sq (norm_nonneg _)]

theorem norms (i a b : Label) : ‖(frame hy i).project (Y a)‖ * ‖(frame hy i).project (Y b)‖ = fac Y i a b := by
  have h := (frame hy i).norm_sq (Y a)
  rw [hy.2 a, one_pow] at h
  rw [proj_norm, proj_norm, fac, Real.sqrt_mul]
  unfold prod; rw [← h]; positivity

theorem gap_sin (a b : ℝ) : Real.sin (gap a b) = Real.sin (b - a) := by
  unfold gap; split
  · rfl
  · rw [Real.sin_add_two_pi]

theorem tu_cos (i a b : Label) : prod Y a b = prod Y i a * prod Y i b + fac Y i a b * Real.cos (tu hy i a b) := by
  have x := (frame hy i).dot (Y a) (Y b)
  rw [← norms hy, tu, turn, gap_cos, Real.cos_sub, az, az]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im] at x
  have h (z : ℂ) : ‖z‖ * Real.cos z.arg = z.re ∧ ‖z‖ * Real.sin z.arg = z.im := by
    have e := ray_arg z
    constructor
    · conv_rhs => rw [← e]
      simp [ray]
    · conv_rhs => rw [← e]
      simp [ray]
  have ha := h ((frame hy i).project (Y a))
  have hb := h ((frame hy i).project (Y b))
  unfold prod
  rw [← ha.1, ← ha.2, ← hb.1, ← hb.2] at x
  linear_combination -x

theorem tu_sin (i a b : Label) : sideMap (Y i) (Y a) (Y b) = fac Y i a b * Real.sin (tu hy i a b) := by
  have x := frame_im hy i (Y a) (Y b)
  rw [← norms hy, tu, turn, gap_sin, Real.sin_sub, az, az]
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at x
  have h (z : ℂ) : ‖z‖ * Real.cos z.arg = z.re ∧ ‖z‖ * Real.sin z.arg = z.im := by
    have e := ray_arg z
    constructor
    · conv_rhs => rw [← e]
      simp [ray]
    · conv_rhs => rw [← e]
      simp [ray]
  have ha := h ((frame hy i).project (Y a))
  have hb := h ((frame hy i).project (Y b))
  rw [← ha.1, ← ha.2, ← hb.1, ← hb.2] at x
  linear_combination -x

variable (A : Faceted Y) (cap : Cap Y 0.84)
include hy cap A

theorem az_ne {i a b : Label} (ea : A.tab i a = true) (eb : A.tab i b = true) (ab : a ≠ b) :
    az (frame hy i) a ≠ az (frame hy i) b :=
  fun e => ab (A.azimuth_injective hy (by norm_num : (0:ℝ) ≤ 0.84) cap (frame hy i) ea eb e)

theorem tu_pos {i a b : Label} (ea : A.tab i a = true) (eb : A.tab i b = true) (ab : a ≠ b) :
    0 < tu hy i a b ∧ tu hy i a b < 2 * Real.pi := turn_pos _ (az_ne hy A cap ea eb ab)

theorem tu_rev {i a b : Label} (ea : A.tab i a = true) (eb : A.tab i b = true) (ab : a ≠ b) :
    tu hy i a b + tu hy i b a = 2 * Real.pi := gap_reverse (az_ne hy A cap ea eb ab)

theorem tu_add {i a b c : Label} (ea : A.tab i a = true) (eb : A.tab i b = true) (ec : A.tab i c = true) (ab : a ≠ b)
    (ac : a ≠ c) (bc : b ≠ c) (h : tu hy i a b < tu hy i a c) : tu hy i a c = tu hy i a b + tu hy i b c := by
  have := between_gap (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) (az_ne hy A cap ea eb ab)
    (az_ne hy A cap ea ec ac) (az_ne hy A cap eb ec bc) h
  change tu hy i b c = tu hy i a c - tu hy i a b at this
  linarith

theorem tu_inj {i a b c : Label} (eb : A.tab i b = true) (ec : A.tab i c = true) (h : tu hy i a b = tu hy i a c) : b = c := by
  by_contra bc
  exact az_ne hy A cap eb ec bc (gap_injective (Complex.arg_mem_Ioc _) (Complex.arg_mem_Ioc _) h)

theorem fac_pos {i a b : Label} (ea : A.tab i a = true) (eb : A.tab i b = true) : 0 < fac Y i a b := by
  rw [← norms hy]
  exact mul_pos (norm_pos_iff.mpr (A.nonzero_projection hy (by norm_num : (0:ℝ) ≤ 0.84) cap _ ea))
    (norm_pos_iff.mpr (A.nonzero_projection hy (by norm_num : (0:ℝ) ≤ 0.84) cap _ eb))

theorem tu_lt {i a b : Label} (ea : A.tab i a = true) (eb : A.tab i b = true) (ab : a ≠ b) :
    tu hy i a b < Real.pi ↔ 0 < sideMap (Y i) (Y a) (Y b) := by
  have p := tu_pos hy A cap ea eb ab
  rw [tu_sin hy, mul_pos_iff_of_pos_left (fac_pos hy A cap ea eb)]
  refine ⟨fun h => Real.sin_pos_of_pos_of_lt_pi p.1 h, fun h => ?_⟩
  by_contra! le
  have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := tu hy i a b - 2 * Real.pi) (by linarith [p.2]) (by linarith)
  rw [Real.sin_sub_two_pi] at this
  linarith

end
end
end P24.Plan
