import P24.Harmonic
import P24.Stationary
import P24.ZonalFeatures
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A lower bound of the energy by the values of a function on the triples of points. -/
noncomputable section
namespace P24.Sep
open Finset
open scoped RealInnerProductSpace

theorem exists_frame {p : V} (hp : ‖p‖ = 1) : ∃ R : V ≃ₗᵢ[ℝ] V, ∀ x, (R x) 2 = ⟪p, x⟫ := by
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := V) (ι := Fin 3)
    (by simp) (v := fun _ => p) (s := {2}) (by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      obtain rfl := Set.mem_singleton_iff.mp hi
      obtain rfl := Set.mem_singleton_iff.mp hj
      simp [hp])
  refine ⟨b.repr, fun x => ?_⟩
  rw [OrthonormalBasis.repr_apply_apply, hb 2 rfl]

/-- The kernels at an arbitrary pole. -/
theorem Q_pole {ι : Type} [Fintype ι] {p : V} (hp : ‖p‖ = 1) {X : ι → V} (hx : ∀ i, ‖X i‖ = 1) (k : ℕ) (g : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, g i * g j * Zonal.Q k ⟪p, X i⟫ ⟪p, X j⟫ ⟪X i, X j⟫ := by
  obtain ⟨R, hR⟩ := exists_frame hp
  have h : ∀ i j, Zonal.Q k ⟪p, X i⟫ ⟪p, X j⟫ ⟪X i, X j⟫ =
      (Zonal.az (R (X i)) ^ k).re * (Zonal.az (R (X j)) ^ k).re + (Zonal.az (R (X i)) ^ k).im * (Zonal.az (R (X j)) ^ k).im := fun i j => by
    rw [← hR, ← hR, ← R.inner_map_map (X i) (X j)]
    exact Zonal.Q_point k (by rw [R.norm_map, hx]) (by rw [R.norm_map, hx])
  have e : ∑ i, ∑ j, g i * g j * Zonal.Q k ⟪p, X i⟫ ⟪p, X j⟫ ⟪X i, X j⟫ =
      (∑ i, g i * (Zonal.az (R (X i)) ^ k).re) ^ 2 + (∑ i, g i * (Zonal.az (R (X i)) ^ k).im) ^ 2 := by
    rw [sq, sq, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [h]; ring
  rw [e]; positivity

variable {N : ℕ}

/-- Sums over ordered pairs and triples of different indices. -/
def S2 (g : Fin N → Fin N → ℝ) : ℝ := ∑ i, ∑ j, if i ≠ j then g i j else 0
def S3 (g : Fin N → Fin N → Fin N → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, if i ≠ j ∧ j ≠ k ∧ k ≠ i then g i j k else 0

theorem S2_add (g h : Fin N → Fin N → ℝ) : S2 (fun i j => g i j + h i j) = S2 g + S2 h := by
  simp only [S2, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp
theorem S2_mul (c : ℝ) (g : Fin N → Fin N → ℝ) : S2 (fun i j => c * g i j) = c * S2 g := by
  simp only [S2, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp
theorem S2_mono {g h : Fin N → Fin N → ℝ} (k : ∀ i j, i ≠ j → g i j ≤ h i j) : S2 g ≤ S2 h :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => by
    split_ifs with e
    · exact k i j e
    · exact le_rfl
theorem S2_flip (g : Fin N → Fin N → ℝ) : S2 (fun i j => g j i) = S2 g := by
  unfold S2
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [ne_comm]
theorem S3_add (g h : Fin N → Fin N → Fin N → ℝ) : S3 (fun i j k => g i j k + h i j k) = S3 g + S3 h := by
  simp only [S3, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by split_ifs <;> simp
theorem S3_mul (c : ℝ) (g : Fin N → Fin N → Fin N → ℝ) : S3 (fun i j k => c * g i j k) = c * S3 g := by
  simp only [S3, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => by split_ifs <;> simp
theorem S3_mono {g h : Fin N → Fin N → Fin N → ℝ} (e : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → g i j k ≤ h i j k) : S3 g ≤ S3 h :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ => by
    split_ifs with a
    · exact e i j k a.1 a.2.1 a.2.2
    · exact le_rfl
theorem S3_rot (g : Fin N → Fin N → Fin N → ℝ) : S3 (fun i j k => g j k i) = S3 g := by
  unfold S3
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => ?_
  exact if_congr ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩ rfl rfl

/-- The sum over the third index. -/
def T1 (g : Fin N → ℝ) (i j : Fin N) : ℝ := ∑ k, if k ≠ i ∧ k ≠ j then g k else 0

theorem S3_pairs (g : Fin N → Fin N → Fin N → ℝ) : S3 g = S2 (fun i j => T1 (g i j) i j) := by
  unfold S3 S2 T1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [h]
  · rw [if_pos h]
    refine sum_congr rfl fun k _ => if_congr ?_ rfl rfl
    constructor
    · exact fun a => ⟨a.2.2, Ne.symm a.2.1⟩
    · exact fun a => ⟨h, Ne.symm a.2, a.1⟩

/-- A sum over all arms at a root: the terms with one arm and the others. -/
theorem S3_arms (g : Fin N → Fin N → Fin N → ℝ) :
    ∑ i, ∑ j, ∑ k, (if j ≠ i ∧ k ≠ i then g i j k else 0) = S3 g + S2 (fun i j => g i j j) := by
  unfold S3 S2
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have e : ∀ k, (if j ≠ i ∧ k ≠ i then g i j k else 0) =
      (if i ≠ j ∧ j ≠ k ∧ k ≠ i then g i j k else 0) + (if k = j then (if i ≠ j then g i j j else 0) else 0) := fun k => by
    by_cases h1 : i = j
    · subst h1; simp
    · by_cases h2 : k = j
      · subst h2; simp [h1, Ne.symm h1]
      · by_cases h3 : k = i
        · subst h3; simp [h2]
        · simp [h1, h2, h3, Ne.symm h1, Ne.symm h2]
  rw [sum_congr rfl fun k _ => e k, sum_add_distrib, sum_ite_eq' univ j]
  simp

/-! ### The estimate -/
section
variable (Y : Config)

abbrev tt (i j : Fin 24) : ℝ := ⟪Y i, Y j⟫
abbrev ff (i j : Fin 24) : ℝ := ‖Y i - Y j‖⁻¹

def kern (K R : ℕ) (Ψ : ℕ → ℕ → Fin 24 → Fin 24 → ℝ) (i j k : Fin 24) : ℝ :=
  ∑ l ∈ range K, ∑ r ∈ range R, Ψ l r i j * Ψ l r i k * Zonal.Q l (tt Y i j) (tt Y i k) (tt Y j k)

def frc (Fr : Fin 24 → Fin 24 → ℝ) (i j k : Fin 24) : ℝ :=
  (tt Y j k - tt Y i j * tt Y i k) * (Fr i j * ff Y i k ^ 3 + Fr i k * ff Y i j ^ 3)

variable {Y}

theorem ff_symm (i j : Fin 24) : ff Y i j = ff Y j i := by simp only [ff, norm_sub_rev]
theorem tt_symm (i j : Fin 24) : tt Y i j = tt Y j i := real_inner_comm _ _

theorem ff_id (ha : admissible Y) {i j : Fin 24} (h : i ≠ j) : (1 - tt Y i j ^ 2) * ff Y i j ^ 3 = (1 + tt Y i j) * ff Y i j / 2 := by
  have h0 : ‖Y i - Y j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun e => h (ha.1 e))
  have h1 := inner_eq_chord ha.2 i j
  have h2 : 1 - tt Y i j = ‖Y i - Y j‖ ^ 2 / 2 := by simp only [tt]; linarith
  have : (1 - tt Y i j ^ 2) = (1 + tt Y i j) * (‖Y i - Y j‖ ^ 2 / 2) := by rw [← h2]; ring
  rw [this]
  simp only [ff]
  field_simp

theorem energy_S2 (Y : Config) : 2 * energy Y = S2 (ff Y) := by
  have e := sum_eq_diag_pairs (fun i j => if i ≠ j then ff Y i j else 0) (fun i j => by simp only [ne_comm, ff_symm])
  simp only [ne_eq, not_true_eq_false, if_false, sum_const_zero, zero_add] at e
  unfold S2
  simp only [ne_eq]
  rw [e, energy_eq_pairs]
  unfold pairs
  congr 1

theorem kern_sum (ha : admissible Y) (K R : ℕ) (Ψ) : -S2 (fun i j => kern Y K R Ψ i j j) ≤ S3 (kern Y K R Ψ) := by
  have h : 0 ≤ ∑ i, ∑ j, ∑ k, (if j ≠ i ∧ k ≠ i then kern Y K R Ψ i j k else 0) := by
    refine sum_nonneg fun i _ => ?_
    have e : ∑ j, ∑ k, (if j ≠ i ∧ k ≠ i then kern Y K R Ψ i j k else 0) =
        ∑ l ∈ range K, ∑ r ∈ range R, ∑ j, ∑ k, (if j ≠ i then Ψ l r i j else 0) * (if k ≠ i then Ψ l r i k else 0) *
          Zonal.Q l ⟪Y i, Y j⟫ ⟪Y i, Y k⟫ ⟪Y j, Y k⟫ := by
      have : ∀ j k, (if j ≠ i ∧ k ≠ i then kern Y K R Ψ i j k else 0) = ∑ l ∈ range K, ∑ r ∈ range R,
          (if j ≠ i then Ψ l r i j else 0) * (if k ≠ i then Ψ l r i k else 0) * Zonal.Q l ⟪Y i, Y j⟫ ⟪Y i, Y k⟫ ⟪Y j, Y k⟫ := fun j k => by
        by_cases h1 : j = i <;> by_cases h2 : k = i <;> simp [h1, h2, kern]
      simp only [this]
      rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [sum_congr rfl fun j _ => sum_comm, sum_comm]
    rw [e]
    exact sum_nonneg fun l _ => sum_nonneg fun r _ => Q_pole (ha.2 i) ha.2 l _
  rw [S3_arms] at h
  linarith

theorem frc_sum (ha : admissible Y) (hs : stationary Y) (Fr : Fin 24 → Fin 24 → ℝ) :
    S3 (frc Y Fr) = -S2 (fun i j => (1 + tt Y i j) * ff Y i j * Fr i j) := by
  have h : ∑ i, ∑ j, ∑ k, (if j ≠ i ∧ k ≠ i then frc Y Fr i j k else 0) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    let A : Fin 24 → ℝ := fun j => if j ≠ i then Fr i j else 0
    let G : Fin 24 → Fin 24 → ℝ := fun j k => A j * (ff Y i k ^ 3 * (tt Y j k - tt Y i j * tt Y i k))
    have g0 : ∀ j, ∑ k, G j k = 0 := fun j => by
      have := congrArg (fun v => ⟪Y j, v⟫) (hs i)
      simp only [inner_sum, real_inner_smul_right, inner_sub_right, inner_zero_right] at this
      simp only [G, ← mul_sum]
      rw [show ∑ k, ff Y i k ^ 3 * (tt Y j k - tt Y i j * tt Y i k) = 0 from by
        rw [← this]
        exact sum_congr rfl fun k _ => by simp only [tt, ff]; rw [real_inner_comm (Y j) (Y i)]; ring]
      ring
    have e : ∀ j k, (if j ≠ i ∧ k ≠ i then frc Y Fr i j k else 0) = G j k + G k j := fun j k => by
      by_cases h1 : j = i
      · subst h1
        by_cases h2 : k = j
        · simp [h2, G, A]
        · simp [G, A, h2, ff]
      · by_cases h2 : k = i
        · subst h2; simp [G, A, h1, ff]
        · simp only [h1, h2, ne_eq, not_false_eq_true, and_self, if_true, G, A, frc]
          rw [tt_symm k j]; ring
    simp only [e, sum_add_distrib]
    rw [sum_eq_zero fun j _ => g0 j, sum_comm, sum_eq_zero fun j _ => g0 j, add_zero]
  rw [S3_arms] at h
  have k : S2 (fun i j => frc Y Fr i j j) = S2 (fun i j => (1 + tt Y i j) * ff Y i j * Fr i j) := by
    unfold S2
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · have h1 := ff_id ha hij
      have h2 : tt Y j j = 1 := by simp [tt, ha.2]
      simp only [frc, h2]
      linear_combination 2 * Fr i j * h1
    · rfl
  linarith

/-- The estimate. `a i j k` is the share of the pair `i, j` in the triple, `Z` the zonal part, `sh` the
part which is known to be nonnegative. -/
theorem three_point (ha : admissible Y) (hs : stationary Y) (K R : ℕ) (Ψ : ℕ → ℕ → Fin 24 → Fin 24 → ℝ)
    (Fr Z sh : Fin 24 → Fin 24 → ℝ) (a c : Fin 24 → Fin 24 → Fin 24 → ℝ)
    (hZ : 0 ≤ ∑ i, ∑ j, Z i j)
    (hcell : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → c i j k ≤ (a i j k + a j k i + a k i j) -
      (kern Y K R Ψ i j k + kern Y K R Ψ j k i + kern Y K R Ψ k i j) + (frc Y Fr i j k + frc Y Fr j k i + frc Y Fr k i j))
    (hpair : ∀ i j, i ≠ j → T1 (a i j) i j ≤ ff Y i j + (1 + tt Y i j) * ff Y i j * (Fr i j + Fr j i) / 2 -
      (kern Y K R Ψ i j j + kern Y K R Ψ j i i) / 2 - Z i j - sh i j) :
    S3 c - 3 * ∑ i, Z i i + 3 * S2 sh ≤ 6 * energy Y := by
  have h1 := S3_mono hcell
  have e1 : S3 (fun i j k => (a i j k + a j k i + a k i j) -
      (kern Y K R Ψ i j k + kern Y K R Ψ j k i + kern Y K R Ψ k i j) + (frc Y Fr i j k + frc Y Fr j k i + frc Y Fr k i j)) =
      3 * S3 a - 3 * S3 (kern Y K R Ψ) + 3 * S3 (frc Y Fr) := by
    have r : ∀ g : Fin 24 → Fin 24 → Fin 24 → ℝ, S3 (fun i j k => g i j k + g j k i + g k i j) = 3 * S3 g := fun g => by
      rw [S3_add, S3_add, S3_rot g, S3_rot (fun i j k => g j k i), S3_rot g]; ring
    have m : ∀ g h : Fin 24 → Fin 24 → Fin 24 → ℝ, S3 (fun i j k => g i j k - h i j k) = S3 g - S3 h := fun g h => by
      have := S3_add g (fun i j k => (-1) * h i j k)
      rw [S3_mul] at this
      simp only [sub_eq_add_neg, neg_one_mul] at this ⊢
      linarith
    rw [S3_add (fun i j k => (a i j k + a j k i + a k i j) - (kern Y K R Ψ i j k + kern Y K R Ψ j k i + kern Y K R Ψ k i j)), m, r, r, r]
  rw [e1, S3_pairs a] at h1
  have h2 := S2_mono hpair
  have e2 : S2 (fun i j => ff Y i j + (1 + tt Y i j) * ff Y i j * (Fr i j + Fr j i) / 2 -
      (kern Y K R Ψ i j j + kern Y K R Ψ j i i) / 2 - Z i j - sh i j) =
      2 * energy Y + S2 (fun i j => (1 + tt Y i j) * ff Y i j * Fr i j) - S2 (fun i j => kern Y K R Ψ i j j) - S2 Z - S2 sh := by
    have f1 : S2 (fun i j => (1 + tt Y i j) * ff Y i j * Fr j i) = S2 (fun i j => (1 + tt Y i j) * ff Y i j * Fr i j) := by
      rw [← S2_flip]; simp only [tt_symm, ff_symm]
    have f2 : S2 (fun i j => kern Y K R Ψ j i i) = S2 (fun i j => kern Y K R Ψ i j j) := S2_flip (fun i j => kern Y K R Ψ i j j)
    have : (fun i j => ff Y i j + (1 + tt Y i j) * ff Y i j * (Fr i j + Fr j i) / 2 -
      (kern Y K R Ψ i j j + kern Y K R Ψ j i i) / 2 - Z i j - sh i j) = (fun i j => ((((ff Y i j +
        (1/2) * ((1 + tt Y i j) * ff Y i j * Fr i j)) + (1/2) * ((1 + tt Y i j) * ff Y i j * Fr j i)) +
        (-1/2) * kern Y K R Ψ i j j) + (-1/2) * kern Y K R Ψ j i i) + (-1) * Z i j + (-1) * sh i j) := by
      funext i j; ring
    rw [this]
    simp only [S2_add, S2_mul]
    rw [f1, f2, energy_S2]; ring
  have h3 := kern_sum ha K R Ψ
  have h4 := frc_sum ha hs Fr
  have h5 : ∑ i, ∑ j, Z i j = ∑ i, Z i i + S2 Z := by
    unfold S2
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : ∀ j, Z i j = (if j = i then Z i i else 0) + (if i ≠ j then Z i j else 0) := fun j => by
      by_cases h : j = i
      · subst h; simp
      · simp [h, Ne.symm h]
    rw [sum_congr rfl fun j _ => this j, sum_add_distrib, sum_ite_eq' univ i]
    simp
  rw [h5] at hZ
  rw [e2] at h2
  rw [h4] at h1
  linarith

end
end P24.Sep
