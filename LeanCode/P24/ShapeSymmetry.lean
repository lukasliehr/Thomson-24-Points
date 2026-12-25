import P24.ShapeDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The symmetry group of the configuration

The orthogonal transformations that map the set of the 24 points of `X(b, c)` onto itself are the
24 rotations of the cube (`symmetryGroup`).

* The points of `X(b, c)` are the images of the point `(u, v, w)` under the 24 rotations of the cube
  (`mem_range_pts`). The composition of two rotations of the cube is a rotation of the cube, so every
  rotation of the cube maps the set of the points into itself, and hence onto itself.
* Let `U` be an orthogonal transformation that maps the set of the points onto itself. The point
  `U (u, v, w)` is the image of `(u, v, w)` under a rotation `R` of the cube. The map `F = R⁻¹ U`
  preserves inner products, permutes the points and fixes `x₀ = (u, v, w)`. No point except
  `x₁ = (u, -v, -w)` has the same inner product with `x₀` as `x₁`, and no point except
  `x₂ = (-u, v, -w)` has the same inner product with `x₀` as `x₂` (`eq_of_inner`). So `F` fixes
  `x₀`, `x₁` and `x₂`. A point `p` is determined by its inner products with these three points
  (`eq_of_inner_three`), and `F p` has the same ones as `p`, since `F` preserves inner products. So
  `F p = p` for every `p`, and `U = R`.
-/

noncomputable section

namespace P24.Shape

open Equiv

variable {u v w b c : ℝ}

/-! ## The rotations of the cube -/

/-- The map `(p₀, p₁, p₂) ↦ (s 0 * p_{σ 0}, s 1 * p_{σ 1}, s 2 * p_{σ 2})`. -/
def rot (σ : Perm (Fin 3)) (s : Fin 3 → ℤˣ) (p : Point) : Point :=
  WithLp.toLp 2 fun k => s k * p (σ k)

theorem rot_apply (σ : Perm (Fin 3)) (s : Fin 3 → ℤˣ) (p : Point) (k : Fin 3) :
    rot σ s p k = s k * p (σ k) := rfl

theorem sign_mul_self (e : ℤˣ) : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or e with rfl | rfl <;> norm_num

/-- The composition of two maps `rot`. -/
theorem rot_rot (σ τ : Perm (Fin 3)) (s t : Fin 3 → ℤˣ) (p : Point) :
    rot σ s (rot τ t p) = rot (τ * σ) (fun k => s k * t (σ k)) p := by
  ext k
  simp only [rot_apply, Perm.mul_apply, Units.val_mul, Int.cast_mul, mul_assoc]

/-- The inverse of `rot σ s`. -/
def rotInv (σ : Perm (Fin 3)) (s : Fin 3 → ℤˣ) : Point → Point := rot σ⁻¹ fun k => s (σ⁻¹ k)

theorem rotInv_rot (σ : Perm (Fin 3)) (s : Fin 3 → ℤˣ) (p : Point) :
    rotInv σ s (rot σ s p) = p := by
  ext k
  have e : σ (σ⁻¹ k) = k := σ.apply_symm_apply k
  simp only [rotInv, rot_apply, e, ← mul_assoc, sign_mul_self, one_mul]

theorem rot_rotInv (σ : Perm (Fin 3)) (s : Fin 3 → ℤˣ) (p : Point) :
    rot σ s (rotInv σ s p) = p := by
  ext k
  have e : σ⁻¹ (σ k) = k := σ.symm_apply_apply k
  simp only [rotInv, rot_apply, e, ← mul_assoc, sign_mul_self, one_mul]

theorem inner_eq (p q : Point) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial, mul_comm]

/-- The maps `rot` preserve inner products. -/
theorem inner_rot (σ : Perm (Fin 3)) (s : Fin 3 → ℤˣ) (p q : Point) :
    inner ℝ (rot σ s p) (rot σ s q) = inner ℝ p q := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, rot_apply]
  rw [← Equiv.sum_comp σ fun k => q k * p k]
  refine Finset.sum_congr rfl fun k _ => ?_
  linear_combination q (σ k) * p (σ k) * sign_mul_self (s k)

/-- The signs `s` belong to the permutation `σ`: the map `rot σ s` has the determinant `1`. -/
def Admissible (σ : Perm (Fin 3)) (s : Fin 3 → ℤˣ) : Prop := s 0 * s 1 * s 2 = Perm.sign σ

instance (σ : Perm (Fin 3)) (s : Fin 3 → ℤˣ) : Decidable (Admissible σ s) :=
  inferInstanceAs (Decidable (_ = _))

/-- The composition of two rotations of the cube is a rotation of the cube. -/
theorem Admissible.mul {σ τ : Perm (Fin 3)} {s t : Fin 3 → ℤˣ} (hs : Admissible σ s)
    (ht : Admissible τ t) : Admissible (τ * σ) fun k => s k * t (σ k) := by
  have e : t (σ 0) * t (σ 1) * t (σ 2) = t 0 * t 1 * t 2 := by
    rw [← Fin.prod_univ_three t, ← Fin.prod_univ_three fun k => t (σ k), Equiv.prod_comp σ t]
  unfold Admissible at *
  rw [Perm.sign_mul, ← hs, ← ht, ← e]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- The inverse of a rotation of the cube is a rotation of the cube. -/
theorem Admissible.inv {σ : Perm (Fin 3)} {s : Fin 3 → ℤˣ} (h : Admissible σ s) :
    Admissible σ⁻¹ fun k => s (σ⁻¹ k) := by
  unfold Admissible at *
  rw [Perm.sign_inv, ← h, ← Fin.prod_univ_three s, ← Equiv.prod_comp σ⁻¹ s, Fin.prod_univ_three]

/-! ## The 24 points are the images of one point -/

/-- The points of `X b c`, written with the three numbers `u`, `v`, `w`. -/
def pts (u v w : ℝ) : Fin 24 → Point :=
  ![!₂[ u,  v,  w], !₂[ u, -v, -w], !₂[-u,  v, -w], !₂[-u, -v,  w],
    !₂[ u, -w,  v], !₂[ u,  w, -v], !₂[-u,  w,  v], !₂[-u, -w, -v],
    !₂[ v,  u, -w], !₂[-v,  u,  w], !₂[ v, -u,  w], !₂[-v, -u, -w],
    !₂[ v,  w,  u], !₂[-v, -w,  u], !₂[ v, -w, -u], !₂[-v,  w, -u],
    !₂[ w,  u,  v], !₂[-w,  u, -v], !₂[-w, -u,  v], !₂[ w, -u, -v],
    !₂[-w,  v,  u], !₂[ w, -v,  u], !₂[ w,  v, -u], !₂[-w, -v, -u]]

/-- The permutation of the coordinates that belongs to the point with the label `i`. -/
def keyPerm : Fin 24 → Perm (Fin 3) :=
  ![1, 1, 1, 1, swap 1 2, swap 1 2, swap 1 2, swap 1 2, swap 0 1, swap 0 1, swap 0 1, swap 0 1,
    finRotate 3, finRotate 3, finRotate 3, finRotate 3,
    (finRotate 3)⁻¹, (finRotate 3)⁻¹, (finRotate 3)⁻¹, (finRotate 3)⁻¹,
    swap 0 2, swap 0 2, swap 0 2, swap 0 2]

/-- The signs that belong to the point with the label `i`. -/
def keySign : Fin 24 → Fin 3 → ℤˣ :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1],
    ![1, -1, 1], ![1, 1, -1], ![-1, 1, 1], ![-1, -1, -1],
    ![1, 1, -1], ![-1, 1, 1], ![1, -1, 1], ![-1, -1, -1],
    ![1, 1, 1], ![-1, -1, 1], ![1, -1, -1], ![-1, 1, -1],
    ![1, 1, 1], ![-1, 1, -1], ![-1, -1, 1], ![1, -1, -1],
    ![-1, 1, 1], ![1, -1, 1], ![1, 1, -1], ![-1, -1, -1]]

theorem key_admissible : ∀ i, Admissible (keyPerm i) (keySign i) := by decide +kernel

/-- Every rotation of the cube belongs to one of the 24 labels. -/
theorem key_complete : ∀ (σ : Perm (Fin 3)) (s : Fin 3 → ℤˣ), Admissible σ s →
    ∃ i, keyPerm i = σ ∧ keySign i = s := by decide +kernel

/-- The point with the label `i` is the image of `(u, v, w)` under the rotation with this label. -/
theorem pts_eq_rot (u v w : ℝ) (i : Fin 24) :
    pts u v w i = rot (keyPerm i) (keySign i) !₂[u, v, w] := by
  have e0 : keyPerm i 0 =
      ![0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2] i := by
    revert i; decide +kernel
  have e1 : keyPerm i 1 =
      ![1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 0, 0, 2, 2, 2, 2, 0, 0, 0, 0, 1, 1, 1, 1] i := by
    revert i; decide +kernel
  have e2 : keyPerm i 2 =
      ![2, 2, 2, 2, 1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0] i := by
    revert i; decide +kernel
  ext k
  rw [rot_apply]
  fin_cases k
  · show _ = _ * !₂[u, v, w] (keyPerm i 0)
    rw [e0]; fin_cases i <;> simp [pts, keySign]
  · show _ = _ * !₂[u, v, w] (keyPerm i 1)
    rw [e1]; fin_cases i <;> simp [pts, keySign]
  · show _ = _ * !₂[u, v, w] (keyPerm i 2)
    rw [e2]; fin_cases i <;> simp [pts, keySign]

/-- The 24 points are the images of `(u, v, w)` under the 24 rotations of the cube. -/
theorem mem_range_pts {p : Point} :
    p ∈ Set.range (pts u v w) ↔ ∃ σ s, Admissible σ s ∧ p = rot σ s !₂[u, v, w] := by
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨_, _, key_admissible i, pts_eq_rot u v w i⟩
  · rintro ⟨σ, s, h, rfl⟩
    obtain ⟨i, rfl, rfl⟩ := key_complete σ s h
    exact ⟨i, pts_eq_rot u v w i⟩

/-- A rotation of the cube maps every one of the 24 points to one of the 24 points. -/
theorem rot_mem {σ : Perm (Fin 3)} {s : Fin 3 → ℤˣ} (h : Admissible σ s) {p : Point}
    (hp : p ∈ Set.range (pts u v w)) : rot σ s p ∈ Set.range (pts u v w) := by
  obtain ⟨τ, t, ht, rfl⟩ := mem_range_pts.mp hp
  exact mem_range_pts.mpr ⟨_, _, h.mul ht, rot_rot σ τ s t _⟩

/-! ## Two inner products that occur only once -/

/-- Bounds for the products of two of the numbers `u`, `v = b u`, `w = c u`, divided by `u²`. -/
theorem products (hb : 0.51248 < b ∧ b < 0.51249) (hc : 0.29046 < c ∧ c < 0.29047) :
    (0.2626 < b * b ∧ b * b < 0.2627) ∧ (0.0843 < c * c ∧ c * c < 0.0844) ∧
      (0.1488 < b * c ∧ b * c < 0.1489) := by
  obtain ⟨h1, h2⟩ := hb
  obtain ⟨h3, h4⟩ := hc
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith

/-- Among the inner products of `x₀` with the points, that of `x₁` occurs once and that of `x₂`
occurs once. -/
theorem eq_of_inner (hu : 0 < u) (hb : 0.51248 < b ∧ b < 0.51249) (hc : 0.29046 < c ∧ c < 0.29047)
    {j : Fin 24} (hj : j = 1 ∨ j = 2) {i : Fin 24}
    (h : inner ℝ (pts u (b * u) (c * u) i) (pts u (b * u) (c * u) 0) =
      inner ℝ (pts u (b * u) (c * u) j) (pts u (b * u) (c * u) 0)) : i = j := by
  obtain ⟨⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩⟩ := products hb hc
  obtain ⟨b3, b4⟩ := hb
  obtain ⟨c3, c4⟩ := hc
  have hh : 0 < u * u := mul_pos hu hu
  have m {x y : ℝ} (hxy : x < y) : x * (u * u) < y * (u * u) := mul_lt_mul_of_pos_right hxy hh
  replace b1 := m b1; replace b2 := m b2; replace b3 := m b3; replace b4 := m b4
  replace c1 := m c1; replace c2 := m c2; replace c3 := m c3; replace c4 := m c4
  replace d1 := m d1; replace d2 := m d2
  rw [inner_eq, inner_eq] at h
  rcases hj with rfl | rfl <;> fin_cases i <;> first
    | rfl
    | (exfalso; simp [pts] at h; linarith)

/-- A point is determined by its inner products with `x₀`, `x₁` and `x₂`. -/
theorem eq_of_inner_three (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) {p q : Point}
    (h : ∀ j : Fin 24, j = 0 ∨ j = 1 ∨ j = 2 →
      inner ℝ p (pts u v w j) = inner ℝ q (pts u v w j)) : p = q := by
  have h0 := h 0 (by simp)
  have h1 := h 1 (by simp)
  have h2 := h 2 (by simp)
  simp only [inner_eq] at h0 h1 h2
  simp [pts] at h0 h1 h2
  have e0 : p 0 = q 0 := mul_right_cancel₀ hu.ne' (by linear_combination (h0 + h1) / 2)
  have e1 : p 1 = q 1 := mul_right_cancel₀ hv.ne' (by linear_combination (h0 + h2) / 2)
  have e2 : p 2 = q 2 := mul_right_cancel₀ hw.ne' (by linear_combination -(h1 + h2) / 2)
  ext k
  fin_cases k
  exacts [e0, e1, e2]

/-! ## The symmetry group -/

/-- The conditions `IsCubeRotation f` and `f = rot σ s` with admissible signs mean the same. -/
theorem isCubeRotation_iff {f : Point → Point} :
    IsCubeRotation f ↔ ∃ σ s, Admissible σ s ∧ ∀ p, f p = rot σ s p := by
  refine exists_congr fun σ => exists_congr fun s => and_congr_right fun _ => forall_congr' fun p => ?_
  exact ⟨fun h => by ext k; exact h k, fun h k => by rw [h]; rfl⟩

/-- **The symmetry group of the configuration.** An orthogonal transformation maps the set of the
points of `X(b, c)` onto itself exactly if it is one of the 24 rotations of the cube. -/
theorem symmetryGroup {b c : ℝ} (hb : 0.51248 < b ∧ b < 0.51249) (hc : 0.29046 < c ∧ c < 0.29047) :
    HasSymmetryGroupO (X b c) := by
  intro U
  obtain ⟨u, hu, hX⟩ : ∃ u, 0 < u ∧ X b c = pts u (b * u) (c * u) :=
    ⟨1 / √(1 + b ^ 2 + c ^ 2), by positivity, rfl⟩
  have hv : 0 < b * u := mul_pos (by linarith [hb.1]) hu
  have hw : 0 < c * u := mul_pos (by linarith [hc.1]) hu
  rw [IsSymmetry, hX, isCubeRotation_iff]
  constructor
  · intro h
    have hU {p : Point} (hp : p ∈ Set.range (pts u (b * u) (c * u))) :
        U p ∈ Set.range (pts u (b * u) (c * u)) := h ▸ Set.mem_image_of_mem U hp
    -- the rotation `R = rot σ s` with `U x₀ = R x₀`
    obtain ⟨σ, s, hs, h0⟩ := mem_range_pts.mp (hU ⟨0, rfl⟩)
    refine ⟨σ, s, hs, ?_⟩
    -- the map `F = R⁻¹ U`
    let F (p : Point) : Point := rotInv σ s (U p)
    have F_inner (p q : Point) : inner ℝ (F p) (F q) = inner ℝ p q :=
      (inner_rot _ _ _ _).trans (U.inner_map_map p q)
    have F0 : F (pts u (b * u) (c * u) 0) = pts u (b * u) (c * u) 0 :=
      (congrArg (rotInv σ s) h0).trans (rotInv_rot σ s _)
    have F12 (j : Fin 24) (hj : j = 1 ∨ j = 2) :
        F (pts u (b * u) (c * u) j) = pts u (b * u) (c * u) j := by
      obtain ⟨i, hi⟩ : F (pts u (b * u) (c * u) j) ∈ Set.range (pts u (b * u) (c * u)) :=
        rot_mem hs.inv (hU ⟨j, rfl⟩)
      have e := F_inner (pts u (b * u) (c * u) j) (pts u (b * u) (c * u) 0)
      rw [F0, ← hi] at e
      rw [← hi, eq_of_inner hu hb hc hj e]
    have F_id (p : Point) : F p = p := by
      refine eq_of_inner_three hu hv hw fun j hj => ?_
      have Fj : F (pts u (b * u) (c * u) j) = pts u (b * u) (c * u) j := by
        rcases hj with rfl | hj
        · exact F0
        · exact F12 j hj
      have e := F_inner p (pts u (b * u) (c * u) j)
      rwa [Fj] at e
    intro p
    rw [← rot_rotInv σ s (U p)]
    exact congrArg (rot σ s) (F_id p)
  · rintro ⟨σ, s, hs, hU⟩
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      rw [hU]
      exact rot_mem hs hp
    · intro p hp
      exact ⟨rotInv σ s p, rot_mem hs.inv hp, by rw [hU, rot_rotInv]⟩

end P24.Shape

