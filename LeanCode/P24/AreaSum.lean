import P24.AreaTri
import P24.AreaTab
import P24.PlanSquare
import P24.GoodMain

/-! # The areas of the faces of a labelled minimizer have the sum `4π`

The angles at a point have the sum `2π` (`angle_sum2`); `girard` gives the areas; at the corners of the six quadrilaterals the angles add up
(`quad`), so both diagonals of a quadrilateral give the same area. -/
namespace P24.Area
open Finset CaseGeometry P24.Plan P24.Term P24.Good
open scoped RealInnerProductSpace
noncomputable section

/-- the angle at `i` between the directions to `j` and `k` -/
def a3 (Y : Config) (i j k : Label) : ℝ := angle (prod Y j k) (prod Y i j) (prod Y i k)
theorem a3_comm (Y : Config) (i j k : Label) : a3 Y i j k = a3 Y i k j := by
  unfold a3; rw [angle_comm, Plan.prod_comm Y j k]
def ar (Y : Config) (i j k : Label) : ℝ := Om (prod Y i j) (prod Y i k) (prod Y j k)

theorem gir {Y : Config} {i j k : Label} (D : 0 < 1 + 2 * prod Y i j * prod Y i k * prod Y j k - prod Y i j ^ 2 - prod Y i k ^ 2 - prod Y j k ^ 2)
    (h1 : 0 < 1 - prod Y i j ^ 2) (h2 : 0 < 1 - prod Y i k ^ 2) (h3 : 0 < 1 - prod Y j k ^ 2)
    (q : 0 < 1 + prod Y i j + prod Y i k + prod Y j k) : ar Y i j k = a3 Y i j k + a3 Y j i k + a3 Y k i j - Real.pi := by
  unfold ar a3
  rw [girard D h1 h2 h3 q, Plan.prod_comm Y k i, Plan.prod_comm Y k j, Plan.prod_comm Y j i]; ring

section
variable {Y : Config} {A : Faceted Y} (K : Known A)
include K

theorem sq1 {i j : Label} (e : A.tab i j = true) : 0 < 1 - prod Y i j ^ 2 := by
  have h1 := K.low _ _ e
  have h2 := K.sep _ _ (K.ne e)
  nlinarith

/-- the four corners, `a, k, b` in positive order around `i` -/
theorem core {i a k b : Label} (ia : A.tab i a = true) (ik : A.tab i k = true) (ib : A.tab i b = true) (ka : A.tab k a = true) (kb : A.tab k b = true)
    (hab : 0 < 1 - prod Y a b ^ 2) (s1 : 0 < sideMap (Y i) (Y a) (Y k)) (s2 : 0 < sideMap (Y i) (Y k) (Y b))
    (c1 : a3 Y i a k + a3 Y i k b < Real.pi) (c2 : a3 Y k b i + a3 Y k i a < Real.pi) :
    (a3 Y i a b = a3 Y i a k + a3 Y i k b ∧ a3 Y k b a = a3 Y k b i + a3 Y k i a ∧
      a3 Y a k i = a3 Y a k b + a3 Y a b i ∧ a3 Y b i k = a3 Y b i a + a3 Y b a k) ∧
    0 < sideMap (Y i) (Y a) (Y b) ∧ 0 < sideMap (Y k) (Y b) (Y a) := by
  have q {x y : Label} (e : A.tab x y = true) := sq1 K e
  have q' {x y : Label} (e : A.tab x y = true) := sq1 K (K.sym e)
  have hba : 0 < 1 - prod Y b a ^ 2 := by rw [Plan.prod_comm]; exact hab
  have t1 : 0 < sideMap (Y k) (Y b) (Y i) := by rw [side_cyclic]; exact s2
  have t2 : 0 < sideMap (Y k) (Y i) (Y a) := by rw [← side_cyclic]; exact s1
  have s3 := wide K.hy (q ia) (q ik) (q ib) s1 s2 c1
  have s4 := wide K.hy (q kb) (q' ik) (q ka) t1 t2 c2
  refine ⟨⟨add_angle K.hy (q ia) (q ik) (q ib) s1 s2 s3, add_angle K.hy (q kb) (q' ik) (q ka) t1 t2 s4,
    add_angle K.hy (q' ka) hab (q' ia) ?_ ?_ ?_, add_angle K.hy (q' ib) hba (q' kb) ?_ ?_ ?_⟩, s3, s4⟩
  · rw [← side_cyclic]; exact s4
  · rw [side_cyclic]; exact s3
  · rw [side_cyclic]; exact s1
  · rw [← side_cyclic]; exact s3
  · rw [side_cyclic]; exact s4
  · rw [← side_cyclic]; exact s2

theorem D_of_side {i a b : Label} (s : 0 < sideMap (Y i) (Y a) (Y b)) :
    0 < 1 + 2 * prod Y i a * prod Y i b * prod Y a b - prod Y i a ^ 2 - prod Y i b ^ 2 - prod Y a b ^ 2 := by
  have h := PhysicalFace.oriented_sq (Y i) (Y a) (Y b) (K.hy.2 i) (K.hy.2 a) (K.hy.2 b)
  change sideMap (Y i) (Y a) (Y b) ^ 2 = _ at h
  have p : 0 < sideMap (Y i) (Y a) (Y b) ^ 2 := by positivity
  rw [h] at p
  change 0 < 1 - prod Y i a ^ 2 - prod Y i b ^ 2 - prod Y a b ^ 2 + 2 * prod Y i a * prod Y i b * prod Y a b at p
  linarith

theorem D_face {i j k : Label} (ij : A.tab i j = true) (jk : A.tab j k = true) (ik : A.tab i k = true) :
    0 < 1 + 2 * prod Y i j * prod Y i k * prod Y j k - prod Y i j ^ 2 - prod Y i k ^ 2 - prod Y j k ^ 2 := by
  have t : Tri A i j k := (tri_iff A K.fac ..).mpr ⟨K.ne ij, K.ne jk, (K.ne ik).symm, ij, jk, K.sym ik⟩
  have := (K.sup i j k t).1
  unfold gram3 at this; linarith

theorem gir_face {i j k : Label} (ij : A.tab i j = true) (jk : A.tab j k = true) (ik : A.tab i k = true) :
    ar Y i j k = a3 Y i j k + a3 Y j i k + a3 Y k i j - Real.pi :=
  gir (D_face K ij jk ik) (sq1 K ij) (sq1 K ik) (sq1 K jk) (by linarith [K.low _ _ ij, K.low _ _ jk, K.low _ _ ik])

theorem gir_side {i a b : Label} (ia : A.tab i a = true) (ib : A.tab i b = true) (hab : 0 < 1 - prod Y a b ^ 2) (s : 0 < sideMap (Y i) (Y a) (Y b)) :
    ar Y i a b = a3 Y i a b + a3 Y a i b + a3 Y b i a - Real.pi :=
  gir (D_of_side K s) (sq1 K ia) (sq1 K ib) hab (by nlinarith [K.low _ _ ia, K.low _ _ ib])

/-- both diagonals of a quadrilateral -/
theorem quad_core {i a k b : Label} (ia : A.tab i a = true) (ik : A.tab i k = true) (ib : A.tab i b = true) (ka : A.tab k a = true) (kb : A.tab k b = true)
    (hab : 0 < 1 - prod Y a b ^ 2) (s1 : 0 < sideMap (Y i) (Y a) (Y k)) (s2 : 0 < sideMap (Y i) (Y k) (Y b))
    (c1 : a3 Y i a k + a3 Y i k b < Real.pi) (c2 : a3 Y k b i + a3 Y k i a < Real.pi) :
    a3 Y i a b = a3 Y i a k + a3 Y i k b ∧
    ar Y i a b + ar Y k b a = a3 Y i a b + a3 Y k b a + a3 Y a k i + a3 Y b i k - 2 * Real.pi ∧
    ar Y a k i + ar Y b i k = a3 Y i a b + a3 Y k b a + a3 Y a k i + a3 Y b i k - 2 * Real.pi := by
  obtain ⟨⟨e1, e2, e3, e4⟩, s3, s4⟩ := core K ia ik ib ka kb hab s1 s2 c1 c2
  have hba : 0 < 1 - prod Y b a ^ 2 := by rw [Plan.prod_comm]; exact hab
  refine ⟨e1, ?_, ?_⟩
  · rw [gir_side K ia ib hab s3, gir_side K kb ka hba s4, a3_comm Y a i b, a3_comm Y b k a]; linarith
  · rw [gir_face K (K.sym ka) (K.sym ik) (K.sym ia), gir_face K (K.sym ib) ik (K.sym kb), a3_comm Y k a i, a3_comm Y i b k]; linarith

theorem quad_all {i a k b : Label} (ia : A.tab i a = true) (ik : A.tab i k = true) (ib : A.tab i b = true) (ka : A.tab k a = true) (kb : A.tab k b = true)
    (hab : 0 < 1 - prod Y a b ^ 2) (only : ∀ l, A.tab i l = true → A.tab k l = true → l = a ∨ l = b)
    (cv : Convex4 Y i a k b) :
    a3 Y i a b = a3 Y i a k + a3 Y i k b ∧
    ar Y i a b + ar Y k b a = a3 Y i a b + a3 Y k b a + a3 Y a k i + a3 Y b i k - 2 * Real.pi ∧
    ar Y a k i + ar Y b i k = a3 Y i a b + a3 Y k b a + a3 Y a k i + a3 Y b i k - 2 * Real.pi := by
  have cv1 : a3 Y i a k + a3 Y i b k < 2.68 := cv.1
  have cv2 : a3 Y k a i + a3 Y k b i < 2.68 := cv.2
  have pi3 := Real.pi_gt_three
  obtain ⟨y, hy, -⟩ := K.nx_ex ik
  obtain ⟨x, hx, -⟩ := K.px_ex ik
  have xy : x ≠ y := by
    rintro rfl
    have h1 := hx.2; have h2 := hy.2
    rw [← side_cyclic, side_reverse] at h2; linarith
  have xs := only x (K.nx_e hx).1 (K.sym (K.nx_e hx).2.1)
  have ys := only y (K.nx_e hy).2.2 (K.nx_e hy).2.1
  have hba : 0 < 1 - prod Y b a ^ 2 := by rw [Plan.prod_comm]; exact hab
  have sab : ar Y i a b = ar Y i b a := by unfold ar Om; rw [Plan.prod_comm Y a b]; congr 3 <;> ring_nf
  have sw (p q r : Label) : ar Y p q r = ar Y p r q := by unfold ar Om; rw [Plan.prod_comm Y q r]; congr 3 <;> ring_nf
  rcases xs with rfl | rfl <;> rcases ys with rfl | rfl
  · exact absurd rfl xy
  · exact quad_core K ia ik ib ka kb hab hx.2 hy.2 (by rw [a3_comm Y i k]; linarith) (by rw [a3_comm Y k i]; linarith)
  · obtain ⟨e1, e2, e3⟩ := quad_core K ib ik ia kb ka hba hx.2 hy.2 (by rw [a3_comm Y i k]; linarith) (by rw [a3_comm Y k i]; linarith)
    refine ⟨by rw [a3_comm, e1, a3_comm Y i k, a3_comm Y i _ k]; ring, ?_, ?_⟩
    · rw [sw i, sw k, e2, a3_comm Y i x y, a3_comm Y k y x, a3_comm Y x k i, a3_comm Y y i k]; ring
    · rw [sw y, sw x, add_comm, e3, a3_comm Y i x y, a3_comm Y k y x, a3_comm Y x k i, a3_comm Y y i k]; ring
  · exact absurd rfl xy
end

theorem shift (a : Label) (f : Label → ℝ) : (∑ g, f (mu g a)) = ∑ g, f g := by
  have inj : Function.Injective fun g => mu g a := fun x y e => mu_right_inj _ _ _ e
  exact (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)).sum_comp f

section
variable {Y : Config} {A : Faceted Y} (K : Known A) {σ : Equiv.Perm Label} (L : Labelled A σ)
include K L

/-- the angle at `g` between the points `a` and `b` -/
theorem at_vertex (g : Label) : (∑ p ∈ if on A σ g = true then L1 else L0, a3 Y (σ g) (σ (mu g p.1)) (σ (mu g p.2))) = 4 * Real.pi := by
  have h := angle_sum2 (A := A) K.hy K.cap K.fac (σ g)
  have inj : Function.Injective fun a => σ (mu g a) := fun x y e => mu_left_inj _ _ _ (σ.injective e)
  let e : Label ≃ Label := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp inj)
  rw [← e.sum_comp] at h
  simp_rw [← e.sum_comp (fun b => (T3 A (σ g) (e _) b : ℝ) * _)] at h
  rw [← h, ← sum_product', univ_product_univ, ← sum_filter_add_sum_filter_not univ (fun p : Label × Label => p ∈ if on A σ g = true then L1 else L0)]
  have mem (p : Label × Label) : triangle A.mask (σ g) (e p.1) (e p.2) ↔ p ∈ if on A σ g = true then L1 else L0 := by
    have e1 : A.tab (σ g) (e p.1) = E (on A σ g) p.1 := edge L.assigned g p.1
    have e2 : A.tab (σ g) (e p.2) = E (on A σ g) p.2 := edge L.assigned g p.2
    have e3 : A.tab (e p.1) (e p.2) = E (on A σ (mu g p.1)) (mu (iv p.1) p.2) := edge_via L.assigned g p.1 p.2
    have f4 := on_four L.assigned g
    have f5 : on A σ (mu g 5) = !on A σ g := by
      have := on_four L.assigned (mu g 5); rw [m54] at this; rw [this, Bool.not_not]
    have f1 : on A σ (mu g 1) = on A σ g := by
      have := on_four L.assigned (mu g 4); rw [m44, f4, Bool.not_not] at this; exact this
    have t : triangle A.mask (σ g) (e p.1) (e p.2) ↔ (E (on A σ g) p.1 && E (on A σ (mu g p.1)) (mu (iv p.1) p.2) && E (on A σ g) p.2) = true := by
      rw [← e1, ← e2, ← e3, Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨fun t => ⟨⟨t.2.2.2.1, t.2.2.2.2.1⟩, K.sym t.2.2.2.2.2⟩, fun t => ⟨K.ne t.1.1, K.ne t.1.2, (K.ne t.2).symm, t.1.1, t.1.2, K.sym t.2⟩⟩
    rw [t]
    cases o : on A σ g
    · rw [if_neg (by decide)]
      refine tab0 p _ fun h => ?_
      rcases h with h | h <;> rw [h]
      · rw [f4, o]; rfl
      · rw [f5, o]; rfl
    · rw [if_pos rfl]
      refine tab1 p _ (fun h => ?_) fun h => ?_
      · rcases h with h | h <;> rw [h]
        · rw [f4, o]; rfl
        · rw [f5, o]; rfl
      · rw [h, f1, o]
  have z : (∑ p ∈ univ.filter (fun p : Label × Label => ¬p ∈ if on A σ g = true then L1 else L0),
      (T3 A (σ g) (e p.1) (e p.2) : ℝ) * angle (prod Y (e p.1) (e p.2)) (prod Y (σ g) (e p.1)) (prod Y (σ g) (e p.2))) = 0 := by
    refine sum_eq_zero fun p hp => ?_
    have : T3 A (σ g) (e p.1) (e p.2) = 0 := if_neg (mt (mem p).mp (mem_filter.mp hp).2)
    rw [this, Nat.cast_zero, zero_mul]
  rw [z, add_zero, filter_mem_eq_inter, univ_inter]
  refine sum_congr rfl fun p hp => ?_
  have : T3 A (σ g) (e p.1) (e p.2) = 1 := if_pos ((mem p).mpr hp)
  rw [this, Nat.cast_one, one_mul]; rfl
end
end
end P24.Area
