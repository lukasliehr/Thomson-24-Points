import P24.TermRoot
import P24.Interface
import CAP.Wsos.TypedSum

/-! # The sum over the configuration

Inequalities for all triples and all pairs, with shares and constants which may depend on the configuration, give the
penalized energy bound (`compare`). -/

noncomputable section
namespace P24.Term
open Finset CAP.Wsos CAP.ThreePoint
open scoped RealInnerProductSpace

/-- the label of `j` seen from `i` -/
def rel (i j : Label) : Label := mu (iv i) j

theorem iv_mu : ∀ g, mu (iv g) g = 0 := by decide +kernel
theorem iv_iv : ∀ g, iv (iv g) = g := by decide +kernel
theorem mu_rel (i j : Label) : mu i (rel i j) = j := by unfold rel; rw [← mu_assoc, mu_iv, zero_mu]
theorem rel_mu (i a : Label) : rel i (mu i a) = a := by unfold rel; rw [← mu_assoc, iv_mu, zero_mu]
theorem rel_self (i : Label) : rel i i = 0 := iv_mu i
theorem rel_ne {i j : Label} (h : i ≠ j) : rel i j ≠ 0 := fun h0 => h (by rw [← mu_rel i j, h0, mu_zero])
theorem iv_mul : ∀ a b, iv (mu a b) = mu (iv b) (iv a) := by decide +kernel
theorem rel_swap (i j : Label) : rel j i = iv (rel i j) := by unfold rel; rw [iv_mul, iv_iv]
theorem rel_rel (i j k : Label) : rel j k = mu (iv (rel i j)) (rel i k) := by
  unfold rel; rw [iv_mul, iv_iv, mu_assoc, ← mu_assoc i, mu_iv, zero_mu]

/-- the labels seen from `i` -/
def relE (i : Label) : Label ≃ Label := ⟨mu i, rel i, rel_mu i, mu_rel i⟩
/-- translation from the right -/
def rightE (a : Label) : Label ≃ Label :=
  ⟨fun g => mu g a, fun g => mu g (iv a), fun g => by simp only [mu_assoc, mu_iv, mu_zero], fun g => by simp only [mu_assoc, iv_mu, mu_zero]⟩

theorem sum_rel (i : Label) (f : Label → ℝ) : ∑ j, f j = ∑ a, f (mu i a) := ((relE i).sum_comp f).symm
theorem sum_right (a : Label) (f : Label → ℝ) : ∑ g, f (mu g a) = ∑ g, f g := (rightE a).sum_comp f

def off (f : Label → Label → ℝ) : ℝ := ∑ i, ∑ j, if i ≠ j then f i j else 0

theorem off_add (f g : Label → Label → ℝ) : off (fun i j => f i j + g i j) = off f + off g := by
  simp only [off, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp
theorem off_mul (c : ℝ) (f : Label → Label → ℝ) : off (fun i j => c * f i j) = c * off f := by
  simp only [off, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs <;> simp
theorem off_le {f g : Label → Label → ℝ} (h : ∀ i j, i ≠ j → f i j ≤ g i j) : off f ≤ off g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => by
    split_ifs with e
    · exact h i j e
    · exact le_rfl
theorem off_rel (f : Label → Label → ℝ) : off f = ∑ a, if a ≠ 0 then ∑ g, f g (mu g a) else 0 := by
  unfold off
  rw [sum_congr rfl fun i _ => sum_rel i _, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  split_ifs with h
  · refine sum_congr rfl fun g _ => if_pos fun h0 => h ?_
    have := congrArg (rel g) h0
    rwa [rel_mu, rel_self, eq_comm] at this
  · rw [not_not.mp h]
    exact sum_eq_zero fun g _ => by rw [mu_zero]; simp
theorem off_energy (X : Config) : off (fun i j => ‖X i - X j‖⁻¹) = 2 * energy X := by
  rw [energy_eq_pairs]
  have h := sum_eq_diag_pairs (fun i j => ‖X i - X j‖⁻¹) fun i j => by rw [norm_sub_rev]
  have h0 : ∑ i, ‖X i - X i‖⁻¹ = 0 := by simp
  rw [h0, zero_add] at h
  rw [← h]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs with e
  · rfl
  · rw [not_not.mp e]; simp
theorem off_gram2 (X : Config) (t : Label → Label → ℝ) (ht : ∀ i j, t i j = t j i) :
    off (fun i j => (⟪X i, X j⟫ - t i j) ^ 2) = 2 * gram2 (fun i j => ⟪X i, X j⟫) t := by
  let f : Label → Label → ℝ := fun i j => if i ≠ j then (⟪X i, X j⟫ - t i j) ^ 2 else 0
  have h := sum_eq_diag_pairs f fun i j => by
    simp only [f]
    rw [real_inner_comm, ht i j]
    exact if_congr ne_comm rfl rfl
  have h0 : ∑ i, f i i = 0 := by simp [f]
  rw [h0, zero_add] at h
  refine h.trans ?_
  unfold gram2 pairs
  congr 1

/-- the rooted form at a repeated point -/
def diag (s : Label → Label → Label → ℝ) (i j : Label) : ℝ := s i i j + s i j i + s i j j + s j j i + s j i j + s j i i

/-- **The comparison.** All numbers have the unit `1 / κ`. -/
theorem compare {X : Config} {s sh : Label → Label → Label → ℝ} {z t l : Label → Label → ℝ} {κ p : ℝ}
    (ht : ∀ i j, t i j = t j i) (hs : ∀ i, 0 ≤ ∑ j, ∑ k, s i j k) (hz : 0 ≤ ∑ i, ∑ j, z i j)
    (hT : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 2 * (s i j k + s j i k + s k i j) ≤ sh i j k + sh i k j + sh j k i)
    (hH : ∀ i j, i ≠ j → (∑ k, if i ≠ k ∧ j ≠ k then sh i j k else 0) + diag s i j + 2 * z i j +
      κ * p * (⟪X i, X j⟫ - t i j) ^ 2 ≤ κ * ‖X i - X j‖⁻¹ + l i j) :
    κ * p * gram2 (fun i j => ⟪X i, X j⟫) t - off l / 2 - ∑ i, s i i i - ∑ i, z i i ≤ κ * energy X := by
  let H : Label → Label → ℝ := fun i j => (∑ k, if i ≠ k ∧ j ≠ k then sh i j k else 0) + diag s i j
  have h1 := typed_sum s sh (fun _ _ _ => 0) H hs (fun i j _ => by simp only [H, diag]; ring)
    (fun i j k ⟨a, b, c⟩ => by have := hT i j k a b c; linarith)
  have h2 : dsum3 (ι := Label) (fun _ _ _ => 0) = 0 := by simp [dsum3, sum3]
  rw [h2] at h1
  change 0 ≤ 3 * off H + _ at h1
  have h3 : 0 ≤ off z + ∑ i, z i i := by
    refine hz.trans_eq ?_
    unfold off
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_erase_add univ _ (mem_univ i), ← sum_erase_add univ (fun j => if i ≠ j then z i j else 0) (mem_univ i)]
    simp only [ne_eq, not_true_eq_false, if_false, add_zero]
    congr 1
    exact sum_congr rfl fun j hj => (if_pos (ne_of_mem_erase hj).symm).symm
  have h4 := off_le hH
  have h5 : off (fun i j => (∑ k, if i ≠ k ∧ j ≠ k then sh i j k else 0) + diag s i j + 2 * z i j +
      κ * p * (⟪X i, X j⟫ - t i j) ^ 2) = off H + 2 * off z + κ * p * (2 * gram2 (fun i j => ⟪X i, X j⟫) t) := by
    rw [← off_gram2 X t ht, ← off_mul, ← off_mul, ← off_add, ← off_add]
  have h6 : off (fun i j => κ * ‖X i - X j‖⁻¹ + l i j) = κ * (2 * energy X) + off l := by
    rw [off_add, off_mul, off_energy]
  rw [h5, h6] at h4
  linarith

/-- the comparison with a constant for the sum of the rooted forms -/
theorem compare' {X : Config} {s sh : Label → Label → Label → ℝ} {z t l : Label → Label → ℝ} {κ p c : ℝ}
    (ht : ∀ i j, t i j = t j i) (hs : 0 ≤ (∑ i, ∑ j, ∑ k, s i j k) + c) (hz : 0 ≤ ∑ i, ∑ j, z i j)
    (hT : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 2 * (s i j k + s j i k + s k i j) ≤ sh i j k + sh i k j + sh j k i)
    (hH : ∀ i j, i ≠ j → (∑ k, if i ≠ k ∧ j ≠ k then sh i j k else 0) + diag s i j + 2 * z i j +
      κ * p * (⟪X i, X j⟫ - t i j) ^ 2 ≤ κ * ‖X i - X j‖⁻¹ + l i j) :
    κ * p * gram2 (fun i j => ⟪X i, X j⟫) t - off l / 2 - ∑ i, s i i i - ∑ i, z i i - c ≤ κ * energy X := by
  let e : Label → ℝ := fun i => ∑ j, ∑ k, s i j k
  let s2 : Label → Label → Label → ℝ := fun i j k => s i j k - if j = i then (if k = i then e i else 0) else 0
  have n : ∀ i j k, ¬(j = i ∧ k = i) → s2 i j k = s i j k := by
    intro i j k h
    simp only [s2]
    by_cases a : j = i
    · rw [if_pos a, if_neg fun b => h ⟨a, b⟩, sub_zero]
    · rw [if_neg a, sub_zero]
  have h := compare (X := X) (s := s2) (sh := sh) (z := z) (t := t) (l := l) (κ := κ) (p := p) ht (fun i => le_of_eq ?_) hz
    (fun i j k a b d => by
      rw [n i j k fun h => a h.1.symm, n j i k fun h => a h.1, n k i j fun h => b h.1]
      exact hT i j k a b d) fun i j a => by
    have : diag s2 i j = diag s i j := by
      unfold diag
      rw [n i i j fun h => a h.2.symm, n i j i fun h => a h.1.symm, n i j j fun h => a h.1.symm, n j j i fun h => a h.2,
        n j i j fun h => a h.1, n j i i fun h => a h.1]
    rw [this]; exact hH i j a
  · have : ∑ i, s2 i i i = ∑ i, s i i i - ∑ i, e i := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by simp only [s2, if_true]
    rw [this] at h
    simp only [e] at h
    linarith
  · have h : ∀ j, ∑ k, s2 i j k = ∑ k, s i j k - if j = i then e i else 0 := by
      intro j
      simp only [s2, sum_sub_distrib]
      congr 1
      by_cases a : j = i <;> simp [a]
    simp only [h, sum_sub_distrib]
    rw [sum_ite_eq' univ i fun _ => e i, if_pos (mem_univ i)]
    simp only [e, sub_self]

/-- Triples up to the group and up to the order. -/
theorem triples {T : Label → Label → Label → Prop} (h12 : ∀ i j k, T i j k → T j i k) (h23 : ∀ i j k, T i j k → T i k j)
    {N : ℕ} {A B : ℕ → Label} (cov : Label → Label → ℕ × Label × ℕ)
    (hcov : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → (cov a b).1 < N ∧
      match (cov a b).2.2 with
      | 0 => (cov a b).2.1 = 0 ∧ a = A (cov a b).1 ∧ b = B (cov a b).1
      | 1 => (cov a b).2.1 = 0 ∧ b = A (cov a b).1 ∧ a = B (cov a b).1
      | 2 => (cov a b).2.1 = a ∧ mu a (A (cov a b).1) = 0 ∧ mu a (B (cov a b).1) = b
      | 3 => (cov a b).2.1 = a ∧ mu a (A (cov a b).1) = b ∧ mu a (B (cov a b).1) = 0
      | 4 => (cov a b).2.1 = b ∧ mu b (A (cov a b).1) = 0 ∧ mu b (B (cov a b).1) = a
      | _ => (cov a b).2.1 = b ∧ mu b (A (cov a b).1) = a ∧ mu b (B (cov a b).1) = 0)
    (h : ∀ c < N, ∀ g, T g (mu g (A c)) (mu g (B c))) :
    ∀ i j k, i ≠ j → i ≠ k → j ≠ k → T i j k := by
  intro i j k hij hik hjk
  have hab : rel i j ≠ rel i k := fun e => hjk (by rw [← mu_rel i j, e, mu_rel])
  obtain ⟨hc, hm⟩ := hcov (rel i j) (rel i k) (rel_ne hij) (rel_ne hik) hab
  have hj := mu_rel i j
  have hk := mu_rel i k
  generalize rel i j = a at hc hm hj
  generalize rel i k = b at hc hm hk
  generalize cov a b = w at hc hm
  obtain ⟨c, x, π⟩ := w
  simp only at hc hm
  split at hm
  · obtain ⟨-, h1, h2⟩ := hm
    have := h c hc i
    rwa [← h1, ← h2, hj, hk] at this
  · obtain ⟨-, h1, h2⟩ := hm
    have := h c hc i
    rw [← h1, ← h2, hj, hk] at this
    exact h23 _ _ _ this
  · obtain ⟨-, h1, h2⟩ := hm
    have := h c hc (mu i a)
    rw [mu_assoc, mu_assoc, h1, h2, mu_zero, hj, hk] at this
    exact h12 _ _ _ this
  · obtain ⟨-, h1, h2⟩ := hm
    have := h c hc (mu i a)
    rw [mu_assoc, mu_assoc, h1, h2, mu_zero, hj, hk] at this
    exact h12 _ _ _ (h23 _ _ _ this)
  · obtain ⟨-, h1, h2⟩ := hm
    have := h c hc (mu i b)
    rw [mu_assoc, mu_assoc, h1, h2, mu_zero, hj, hk] at this
    exact h23 _ _ _ (h12 _ _ _ this)
  · obtain ⟨-, h1, h2⟩ := hm
    have := h c hc (mu i b)
    rw [mu_assoc, mu_assoc, h1, h2, mu_zero, hj, hk] at this
    exact h12 _ _ _ (h23 _ _ _ (h12 _ _ _ this)) 

/-- Pairs up to the group and up to the order. -/
theorem pairsRel {T : Label → Label → Prop} (h12 : ∀ i j, T i j → T j i) {S : Label → Prop}
    (hS : ∀ a, a ≠ 0 → S a ∨ S (iv a)) (h : ∀ a, S a → ∀ g, T g (mu g a)) : ∀ i j, i ≠ j → T i j := by
  intro i j hij
  rcases hS (rel i j) (rel_ne hij) with e | e
  · have := h _ e i
    rwa [mu_rel] at this
  · rw [← rel_swap] at e
    have := h _ e j
    rw [mu_rel] at this
    exact h12 _ _ this

/-! ## Zonal terms -/

/-- the autocorrelation of `y` -/
def corr (y : Label → ℝ) (a : Label) : ℝ := ∑ h, y h * y (mu h a)

theorem corr_iv (y : Label → ℝ) (a : Label) : corr y (iv a) = corr y a := by
  unfold corr
  rw [← sum_right a]
  refine sum_congr rfl fun g _ => ?_
  rw [mu_assoc, mu_iv, mu_zero, mul_comm]

theorem corr_nonneg (y : Label → ℝ) {X : Config} (hx : ∀ i, ‖X i‖ = 1) (l : ℕ) :
    0 ≤ ∑ i, ∑ j, corr y (rel i j) * Zonal.P l ⟪X i, X j⟫ := by
  have e : ∀ i j, corr y (rel i j) = ∑ g, y (mu g i) * y (mu g j) := by
    intro i j
    unfold corr
    rw [← sum_right i]
    exact sum_congr rfl fun g _ => by rw [mu_assoc, mu_rel]
  have h : ∑ i, ∑ j, corr y (rel i j) * Zonal.P l ⟪X i, X j⟫ =
      ∑ g, ∑ i, ∑ j, y (mu g i) * y (mu g j) * Zonal.P l ⟪X i, X j⟫ := by
    simp only [e, sum_mul]
    exact (sum_congr rfl fun i _ => sum_comm).trans sum_comm
  rw [h]
  exact sum_nonneg fun g _ => zonal_weights (fun i => y (mu g i)) hx l

end P24.Term
