import P24.TermMain
import P24.TermForce
import P24.TermCondForce

/-! # The energy bound of a valid certificate -/

noncomputable section
namespace P24.Term
open Finset
open scoped RealInnerProductSpace

theorem list_filter_sum {α : Type*} (L : List α) (p : α → Prop) [DecidablePred p] (f : α → ℝ) :
    ((L.filter fun b => p b).map f).sum = (L.map fun b => if p b then f b else 0).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : p a
    · rw [List.filter_cons_of_pos (by simpa using h), List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, if_pos h]
    · rw [List.filter_cons_of_neg (by simpa using h), ih, List.map_cons, List.sum_cons, if_neg h, zero_add]

/-- The conditional forces: the stationarity at `i`, projected on `g`, with the weights `cl m`, as a sum over all pairs. -/
theorem cond_sum {X : Config} (hx : ∀ i, ‖X i‖ = 1) (hinj : Function.Injective X) (hs : stationary X) (i g : Label) (hg : g ≠ i) {c : ℝ} (hc : 0 ≤ c)
    {cl H : Fin 3 → ℝ} (hcl : ∀ m, 0 ≤ cl m) (hH : ∀ m, |H m| ≤ 1) {P E : Fin 3 → Label → ℝ}
    (hE : ∀ m j, j ≠ i → j ≠ g → |P m j - c * ‖X i - X j‖⁻¹ ^ 3| ≤ E m j)
    (hy : ∀ m, c * H m * (1 + ⟪X i, X g⟫) / (2 * ‖X i - X g‖) ≤ E m g) {Q : Label → ℝ}
    (hQ : ∀ j, Q j = if j = i ∨ j = g then 0 else ∑ m, cl m * (H m * P m j)) :
    -(2 * ∑ j, if j ≠ i then ∑ m, cl m * E m j else 0) ≤
      ∑ j, ∑ h, (⟪X j, X h⟫ - ⟪X i, X j⟫ * ⟪X i, X h⟫) * ((if h = g then Q j else 0) + if j = g then Q h else 0) := by
  let A : Label → ℝ := fun j => ⟪X j, X g⟫ - ⟪X i, X j⟫ * ⟪X i, X g⟫
  have h1 : ∑ j, ∑ h, (⟪X j, X h⟫ - ⟪X i, X j⟫ * ⟪X i, X h⟫) * ((if h = g then Q j else 0) + if j = g then Q h else 0) = 2 * ∑ j, A j * Q j := by
    simp only [mul_add, sum_add_distrib]
    have a1 : ∑ j, ∑ h, (⟪X j, X h⟫ - ⟪X i, X j⟫ * ⟪X i, X h⟫) * (if h = g then Q j else 0) = ∑ j, A j * Q j := by
      refine sum_congr rfl fun j _ => ?_
      simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, A]
    have a2 : ∑ j, ∑ h, (⟪X j, X h⟫ - ⟪X i, X j⟫ * ⟪X i, X h⟫) * (if j = g then Q h else 0) = ∑ j, A j * Q j := by
      rw [sum_comm, ← a1]
      refine sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_
      rw [real_inner_comm (X h) (X j), mul_comm ⟪X i, X h⟫ ⟪X i, X j⟫]
    rw [a1, a2, two_mul]
  have h2 : 0 ≤ ∑ m, cl m * (E m g + ∑ j, if j ≠ i ∧ j ≠ g then E m j + H m * P m j * A j else 0) :=
    sum_nonneg fun m _ => mul_nonneg (hcl m) (cond_force hx hinj hs i g hg hc (hH m) (hE m) (hy m))
  have h3 : ∑ m, cl m * (E m g + ∑ j, if j ≠ i ∧ j ≠ g then E m j + H m * P m j * A j else 0) =
      ∑ j, (if j ≠ i then ∑ m, cl m * E m j else 0) + ∑ j, A j * Q j := by
    have b1 : ∀ m, cl m * (E m g + ∑ j, if j ≠ i ∧ j ≠ g then E m j + H m * P m j * A j else 0) =
        ∑ j, cl m * ((if j = g then E m j else 0) + if j ≠ i ∧ j ≠ g then E m j + H m * P m j * A j else 0) := by
      intro m
      rw [← mul_sum, sum_add_distrib, sum_ite_eq' univ g, if_pos (mem_univ g)]
    rw [sum_congr rfl fun m _ => b1 m, sum_comm, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [hQ j]
    by_cases e1 : j = i
    · have e2 : j ≠ g := fun h => hg (h.symm.trans e1)
      simp [e1, Ne.symm hg]
    · by_cases e2 : j = g
      · simp [e2, hg]
      · simp only [e1, e2, ne_eq, not_false_eq_true, and_self, if_true, if_false, or_self, zero_add]
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun m _ => by ring
  rw [h1]
  linarith [h3 ▸ h2]

theorem R_base (D : Dat) (h : D.cp 0 = 0 ∧ D.cn 0 = 0 ∧ D.s 0 = D.m) :
    D.R 0 0 1 1 1 = ∑ q ∈ range 6, ∑ p ∈ range 6, D.g 0 0 p 0 q := by
  have hf : D.f 0 1 = 1 := by unfold Dat.f; rw [h.1, h.2.1, h.2.2]; simp
  rw [Dat.R_eq, one_mul, sub_self, zero_mul, add_zero]
  unfold Dat.R0
  rw [Dat.sum6]
  simp [hf, Zonal.Q]

/-- the weight of the area at a corner -/
def W (q : Role) (a b : Label) : ℝ := (Wn q a b : ℝ) / 12
theorem W_symm (q : Role) (a b : Label) : W q a b = W q b a := by
  have : ∀ q a b, Wn q a b = Wn q b a := by decide +kernel
  unfold W; rw [this]
theorem W_self (q : Role) (a : Label) : W q a a = 0 := by
  have : ∀ q a, Wn q a a = 0 := by decide +kernel
  unfold W; rw [this]; simp
theorem W_zero (q : Role) (a : Label) : W q 0 a = 0 := by
  have : ∀ q a, Wn q 0 a = 0 := by decide +kernel
  unfold W; rw [this]; simp
theorem W_zero' (q : Role) (a : Label) : W q a 0 = 0 := by rw [W_symm, W_zero]
theorem W_role {q q' : Role} {a : Label} (h : a = 4 ∨ a = 5 → q' = flp q) (b : Label) : W q' (iv a) b = W (rl q a) (iv a) b := by
  unfold rl
  by_cases c : a = 4 ∨ a = 5
  · rw [if_pos c, h c]
  · rw [if_neg c]
    have : ∀ q q' : Role, ∀ a b : Label, ¬(a = 4 ∨ a = 5) → Wn q' (iv a) b = Wn q (iv a) b := by decide +kernel
    unfold W; rw [this q q' a b c]
theorem rl_flp (q : Role) (a : Label) : rl (flp q) a = flp (rl q a) := by unfold rl; split_ifs <;> rfl
/-- the weight of the area at a corner when both diagonals are used -/
def W2 (C : Cert) (q : Role) (a b : Label) : ℝ := C.uL * W q a b + C.uS * W (flp q) a b
theorem W2_symm (C : Cert) (q : Role) (a b : Label) : W2 C q a b = W2 C q b a := by unfold W2; rw [W_symm q, W_symm (flp q)]
theorem W2_self (C : Cert) (q : Role) (a : Label) : W2 C q a a = 0 := by unfold W2; rw [W_self, W_self]; ring
theorem W2_zero (C : Cert) (q : Role) (a : Label) : W2 C q 0 a = 0 := by unfold W2; rw [W_zero, W_zero]; ring
theorem W2_zero' (C : Cert) (q : Role) (a : Label) : W2 C q a 0 = 0 := by rw [W2_symm, W2_zero]
theorem W2_role (C : Cert) {q q' : Role} {a : Label} (h : a = 4 ∨ a = 5 → q' = flp q) (b : Label) : W2 C q' (iv a) b = W2 C (rl q a) (iv a) b := by
  unfold W2
  rw [W_role h, W_role (q := flp q) (q' := flp q') (fun c => by rw [h c]), rl_flp]
/-- the weights at the three corners of a triangle -/
theorem W2_three (C : Cert) (q : Role) (a b : Label) :
    W2 C q a b + W2 C (rl q a) (iv a) (mu (iv a) b) + W2 C (rl q b) (iv b) (mu (iv b) a) = C.uL * ((W3 q a b : ℕ) / 12) + C.uS * ((W3 (flp q) a b : ℕ) / 12) := by
  unfold W2 W3 W
  rw [rl_flp, rl_flp]; push_cast; ring
/-- the sum of the weighted areas at a corner -/
theorem W_sum (q : Role) (f : Label → Label → ℝ) (h : ∀ a b, f a b = f b a) :
    ∑ a, ∑ b, W q a b * f a b = f 4 12 + f 12 16 / 3 + (wq q : ℝ) / 6 * f 4 5 := by
  have e : ∀ a b, W q a b * f a b = (if a = 4 then if b = 12 then f 4 12 / 2 else 0 else 0) +
      (if a = 12 then if b = 4 then f 4 12 / 2 else 0 else 0) + (if a = 12 then if b = 16 then f 12 16 / 6 else 0 else 0) +
      (if a = 16 then if b = 12 then f 12 16 / 6 else 0 else 0) + (if a = 4 then if b = 5 then (wq q : ℝ) / 12 * f 4 5 else 0 else 0) +
      (if a = 5 then if b = 4 then (wq q : ℝ) / 12 * f 4 5 else 0 else 0) := by
    intro a b
    unfold W Wn
    push_cast
    rw [add_div, add_div, add_div, add_div, add_div, add_mul, add_mul, add_mul, add_mul, add_mul]
    have g : ∀ (x y : Label) (c d : ℝ), (c / 12 * f x y = d) →
        (if a = x then if b = y then c else 0 else 0) / 12 * f a b = if a = x then if b = y then d else 0 else 0 := by
      intro x y c d h
      by_cases h1 : a = x
      · by_cases h2 : b = y
        · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2, h1, h2, h]
        · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2]; simp
      · rw [if_neg h1, if_neg h1]; simp
    rw [g 4 12 6 (f 4 12 / 2) (by ring), g 12 4 6 (f 4 12 / 2) (by rw [h 12 4]; ring), g 12 16 2 (f 12 16 / 6) (by ring),
      g 16 12 2 (f 12 16 / 6) (by rw [h 16 12]; ring), g 4 5 (wq q) ((wq q : ℝ) / 12 * f 4 5) rfl,
      g 5 4 (wq q) ((wq q : ℝ) / 12 * f 4 5) (by rw [h 5 4])]
  have g : ∀ (x y : Label) (d : ℝ), ∑ a, ∑ b, (if a = x then if b = y then d else 0 else 0) = d := by
    intro x y d
    rw [sum_eq_single x (fun a _ h => by simp [h]) (fun h => absurd (mem_univ x) h)]
    simp
  simp only [e, sum_add_distrib, g]
  ring
/-- the longer diagonal can be used in every quadrilateral -/
theorem quad_sum {r : Label → Role} (r1 : ∀ g, r (mu g 1) = r g) (r4 : ∀ g, r (mu g 4) = flp (r g)) (r5 : ∀ g, r (mu g 5) = flp (r g))
    (h : Label → ℝ) (hq : ∀ g, h g + h (mu g 1) = h (mu g 4) + h (mu g 5)) :
    ∑ g, (wq (r g) : ℝ) / 6 * h g = ∑ g, h g / 2 := by
  have fl : ∀ q, (wq (flp q) : ℝ) / 6 = 1 - (wq q : ℝ) / 6 := by
    have : ∀ q, wq (flp q) + wq q = 6 := by decide +kernel
    intro q
    have h := this q
    have h' : (wq (flp q) : ℝ) + wq q = 6 := by exact_mod_cast h
    linarith
  let e : Label → ℝ := fun g => ((wq (r g) : ℝ) / 6 - 1 / 2) * h g
  have s : ∑ g, e g = 0 := by
    have a1 := sum_right 1 e
    have a4 := sum_right 4 e
    have a5 := sum_right 5 e
    have z : ∑ g, (e g + e (mu g 1) + e (mu g 4) + e (mu g 5)) = 0 := by
      refine sum_eq_zero fun g _ => ?_
      simp only [e]
      rw [r1, r4, r5, fl]
      linear_combination ((wq (r g) : ℝ) / 6 - 1 / 2) * hq g
    simp only [sum_add_distrib] at z
    rw [a1, a4, a5] at z
    linarith
  have : ∀ g, (wq (r g) : ℝ) / 6 * h g = e g + h g / 2 := by intro g; simp only [e]; ring
  simp only [this, sum_add_distrib, s, zero_add]

namespace Cert
variable {C : Cert} {N : ℤ}

/-- the reference products -/
def ref (C : Cert) (i j : Label) : ℝ := (C.g.τ (rel i j).val : ℝ) / 2 ^ C.g.θ

theorem ray_cell {Ω : ℝ → ℝ → ℝ → ℝ} {Z : Config} (hE : Extra2 Ω C Z) (g A B : Label) (h : iv B = 5 ∧ mu (iv B) A = 4) :
    ⟪Z g, Z (mu g B)⟫ * ⟪Z (mu g A), Z (mu g B)⟫ - ⟪Z g, Z (mu g A)⟫ ≤
      0.905 / 2 * (2 - ⟪Z g, Z (mu g B)⟫ ^ 2 - ⟪Z (mu g A), Z (mu g B)⟫ ^ 2) := by
  obtain ⟨e1, e2⟩ := h
  have h := hE.ray (mu g B)
  have q2 : mu (mu g B) 5 = g := by rw [← e1, mu_assoc, mu_iv, mu_zero]
  have q4 : mu (mu g B) 4 = mu g A := by rw [← e2, mu_assoc, ← mu_assoc B, mu_iv, zero_mu]
  rw [q2, q4, real_inner_comm (Z (mu g A)) (Z (mu g B)), real_inner_comm (Z g) (Z (mu g B)), real_inner_comm (Z g) (Z (mu g A))] at h
  linarith

theorem wok_cell {Ω : ℝ → ℝ → ℝ → ℝ} {Z : Config} (hE : Extra2 Ω C Z) (g A B : Label) (T : Tri) (wf : WFit T.wt A B) :
    T.WOk ⟪Z g, Z (mu g A)⟫ ⟪Z g, Z (mu g B)⟫ ⟪Z (mu g A), Z (mu g B)⟫ := by
  have hsp : ∀ a b, Spq a b ∨ Spq b a → ∀ g, ⟪Z (mu g a), Z (mu g b)⟫ - ⟪Z g, Z (mu g a)⟫ * ⟪Z g, Z (mu g b)⟫ ≤
      0.15 / 2 * (2 - ⟪Z g, Z (mu g a)⟫ ^ 2 - ⟪Z g, Z (mu g b)⟫ ^ 2) := by
    intro a b h g
    rcases h with h | h
    · exact hE.spoke g (a, b) h.mem
    · have h := hE.spoke g (b, a) h.mem
      dsimp only at h
      rw [real_inner_comm (Z (mu g a)) (Z (mu g b))] at h
      linarith
  obtain ⟨w1, w2, w3⟩ := wf
  unfold Tri.WOk
  split
  · exact hsp _ _ (w1 (by assumption)) g
  · have h := hsp _ _ (w2 (by assumption)) (mu g A)
    have q1 : mu (mu g A) (iv A) = g := by rw [mu_assoc, mu_iv, mu_zero]
    have q3 : mu (mu g A) (mu (iv A) B) = mu g B := by rw [mu_assoc, ← mu_assoc A, mu_iv, zero_mu]
    rw [q1, q3, real_inner_comm (Z g) (Z (mu g A))] at h
    exact h
  · exact ray_cell hE g A B (w3 (by assumption))
  · trivial

theorem area_cell {Ω : ℝ → ℝ → ℝ → ℝ} {Z : Config} (hE : Extra2 Ω C Z) {q : Role} {ar : ℕ} {A B : Label} (af : AFit q ar A B) {u v w : ℝ}
    (hu : (lo1 q A : ℝ) / 10000 ≤ u) (hu' : u ≤ (hi1 q A : ℝ) / 10000) (hv : (lo1 q B : ℝ) / 10000 ≤ v) (hv' : v ≤ (hi1 q B : ℝ) / 10000)
    (hw : (loT (mu (iv A) B) : ℝ) / 10000 ≤ w) (hw' : w ≤ (hiT (mu (iv A) B) : ℝ) / 10000)
    (ry : iv B = 5 ∧ mu (iv B) A = 4 → v * w - u ≤ 0.905 / 2 * (2 - v ^ 2 - w ^ 2)) :
    (C.D.lA : ℝ) * Ex.polR (C.D.aL ar) v w u ≤
      2 * (C.D.lA : ℝ) * ((W2 C q A B + W2 C (rl q A) (iv A) (mu (iv A) B) + W2 C (rl q B) (iv B) (mu (iv B) A)) * Ω u v w) := by
  have hl : (0 : ℝ) ≤ C.D.lA := Nat.cast_nonneg _
  have low : ∀ (a c : ℤ) (x : ℝ), c ≤ a → (a : ℝ) / 10000 ≤ x → (c : ℝ) / 10000 ≤ x := by
    intro a c x h h'
    have : (c : ℝ) ≤ a := by exact_mod_cast h
    linarith
  have upp : ∀ (a c : ℤ) (x : ℝ), a ≤ c → x ≤ (a : ℝ) / 10000 → x ≤ (c : ℝ) / 10000 := by
    intro a c x h h'
    have : (a : ℝ) ≤ c := by exact_mod_cast h
    linarith
  have ho : Ω v w u = Ω u v w := by rw [hE.sw2, hE.sw1]
  have sp : (C.ua : ℝ) = C.uL + C.uS := by exact_mod_cast hE.split
  rw [W2_three]
  rcases af with ⟨e, e1, e2⟩ | ⟨e, ⟨e1, e2⟩, ⟨l1, l2⟩, ⟨l3, l4⟩, l5, l6⟩ | ⟨e, ⟨e1, e2⟩, ⟨l1, l2⟩, ⟨l3, l4⟩, l5, l6⟩ |
    ⟨e, ⟨e1, e2⟩, r, ⟨l1, l2⟩, ⟨l3, l4⟩, l5, l6⟩ <;> rw [e1, e2]
  · rw [e, hE.low0]; simp [Ex.polR]
  · have c1 := low _ 5700 _ l1 hu
    have c2 := upp _ 8110 _ l2 hu'
    have c3 := low _ 5700 _ l3 hv
    have c4 := upp _ 8110 _ l4 hv'
    have c5 := low _ 5700 _ l5 hw
    have c6 := upp _ 8110 _ l6 hw'
    push_cast at c1 c2 c3 c4 c5 c6
    have h := mul_le_mul_of_nonneg_left (hE.low1 v w u (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)) hl
    rw [ho, sp] at h
    rw [e]
    push_cast
    linarith
  · have c1 := low _ _ _ l1 hu
    have c2 := upp _ _ _ l2 hu'
    have c3 := low _ 6000 _ l3 hv
    have c4 := upp _ 8110 _ l4 hv'
    have c5 := low _ 6000 _ l5 hw
    have c6 := upp _ 8110 _ l6 hw'
    push_cast at c3 c4 c5 c6
    have h := mul_le_mul_of_nonneg_left (hE.low2 ar e v w u (by linarith) (by linarith) (by linarith) (by linarith) c1 c2) hl
    rw [ho] at h
    push_cast
    linarith
  · have c1 := low _ (-2049) _ l1 hu
    have c2 := upp _ 5210 _ l2 hu'
    have c3 := low _ 6000 _ l3 hv
    have c4 := upp _ 8110 _ l4 hv'
    have c5 := low _ 6000 _ l5 hw
    have c6 := upp _ 8110 _ l6 hw'
    push_cast at c1 c2 c3 c4 c5 c6
    have h := mul_le_mul_of_nonneg_left (hE.lowS v w u (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (ry r)) hl
    rw [ho] at h
    rw [e]
    push_cast
    linarith

theorem f_iv (hC : C.Valid N) (a : Label) (u : ℝ) : C.D.f (iv a).val u = C.D.f a.val u := by
  obtain ⟨h1, h2, h3⟩ := hC.feat a
  unfold Dat.f; rw [h1, h2, h3]
theorem P_iv (hC : C.Valid N) (e : ℕ) (a : Label) (u : ℝ) : C.D.P e (iv a).val u = C.D.P e a.val u := by
  unfold Dat.P; rw [f_iv hC]

/-- the zonal polynomial of a pair -/
theorem zonal_sum (hC : C.Valid N) (a : Label) (u : ℝ) :
    ∑ l ∈ range C.g.Lz, (C.cor l a : ℝ) * Zonal.P (l + 1) u =
      (∑ j ∈ range (C.g.Lz + 1), (C.g.zc a.val j : ℝ) * (1 - u) ^ j) / 2 ^ C.g.Lz := by
  have h : ∀ l ∈ range C.g.Lz, Zonal.P (l + 1) u =
      ∑ j ∈ range (C.g.Lz + 1), (-1) ^ j * (lb (l + 1) j : ℝ) / 2 ^ j * (1 - u) ^ j := by
    intro l hl
    rw [P_expand]
    refine sum_subset (range_subset_range.mpr (by have := mem_range.mp hl; omega)) fun j _ hj => ?_
    rw [lb_zero (by have := mem_range.not.mp hj; omega)]; simp
  rw [sum_congr rfl fun l hl => by rw [h l hl, mul_sum], sum_comm, sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [hC.zc a j hj]
  push_cast
  rw [sum_mul, sum_div]
  refine sum_congr rfl fun l _ => ?_
  have e : (2 : ℝ) ^ C.g.Lz = 2 ^ (C.g.Lz - j) * 2 ^ j := by
    rw [← pow_add]; congr 1; have := mem_range.mp hj; omega
  rw [e]
  field_simp

theorem loss_sum (hC : C.Valid N) {st : Label → St} (r4 : ∀ g, (st (mu g 4)).1 = flp (st g).1)
    (e1 : ∀ d : ℝ, ∑ g, (if (st g).2.1 = true then d else -d) = 0)
    (e2 : ∀ d : ℝ, ∑ g, (if (st g).2.2.1 = true then d else -d) = 0)
    (e3 : ∀ d : ℝ, ∑ g, (if (st g).2.2.2 = true then d else -d) = 0) :
    ∑ g, ∑ a : Label, (if a ≠ 0 then ((C.pr (C.pv (st g) a)).l : ℝ) else 0) ≤ 12 * C.K := by
  have h : ∀ g, 2 * ∑ a : Label, (if a ≠ 0 then ((C.pr (C.pv (st g) a)).l : ℝ) else 0) ≤ C.K + C.w (st g).1 +
      (if (st g).2.1 = true then (C.d1 : ℝ) else -C.d1) + (if (st g).2.2.1 = true then (C.d2 : ℝ) else -C.d2) +
      (if (st g).2.2.2 = true then (C.d3 : ℝ) else -C.d3) := by
    intro g
    have := hC.loss (st g)
    exact_mod_cast this
  have hw : ∑ g, (C.w (st g).1 : ℝ) ≤ 0 := by
    have e : ∑ g, (C.w (st g).1 : ℝ) = ∑ g, (C.w (flp (st g).1) : ℝ) := by
      rw [← sum_right 4]; exact sum_congr rfl fun g _ => by rw [r4]
    have : ∑ g, ((C.w (st g).1 : ℝ) + C.w (flp (st g).1)) ≤ 0 :=
      sum_nonpos fun g _ => by exact_mod_cast hC.wflp (st g).1
    rw [sum_add_distrib, ← e] at this
    linarith
  have hs := sum_le_sum fun g (_ : g ∈ univ) => h g
  rw [← mul_sum] at hs
  simp only [sum_add_distrib, e1, e2, e3] at hs
  rw [sum_const, card_univ, Fintype.card_fin] at hs
  simp only [nsmul_eq_mul] at hs
  push_cast at hs
  linarith

set_option maxHeartbeats 1000000 in
/-- **The penalized energy bound.** -/
theorem bound (hC : C.Valid N) {Z : Config} (hZ : Good Z) {Ω : ℝ → ℝ → ℝ → ℝ} (hE : Extra2 Ω C Z) :
    (N : ℝ) + C.g.kp * gram2 (fun i j => ⟪Z i, Z j⟫) C.ref ≤ C.g.κ * energy Z := by
  obtain ⟨st, h1, h2, r1, r4, r5, e1, e2, e3⟩ := states hZ
  have hx : ∀ i, ‖Z i‖ = 1 := hZ.adm.2
  have hinj := hZ.adm.1
  let s : Label → Label → Label → ℝ := fun i j k =>
    C.D.R (rel i j).val (rel i k).val ⟪Z i, Z j⟫ ⟪Z i, Z k⟫ ⟪Z j, Z k⟫
  let sh : Label → Label → Label → ℝ := fun i j k =>
    C.D.P (C.sn (st i).1 (rel i j) (rel i k)) (rel i j).val ⟪Z i, Z j⟫
  let er : Label → Label → ℝ := fun i j => C.D.P (C.qe (rel i j)) (rel i j).val ⟪Z i, Z j⟫
  let s' : Label → Label → Label → ℝ := fun i j k => s i j k + if j = k ∧ i ≠ j then er i j / 2 else 0
  let Λ : ℝ := (C.D.lA : ℝ)
  let ar : Label → Label → Label → ℝ := fun i j k => W2 C (st i).1 (rel i j) (rel i k) * Ω ⟪Z i, Z j⟫ ⟪Z i, Z k⟫ ⟪Z j, Z k⟫
  let s'' : Label → Label → Label → ℝ := fun i j k => s' i j k - Λ * ar i j k
  let z : Label → Label → ℝ := fun i j =>
    ∑ l ∈ range C.g.Lz, (C.cor l (rel i j) : ℝ) * Zonal.P (l + 1) ⟪Z i, Z j⟫
  let L' : St → Label → ℝ := fun σ a => ((C.pr (C.pix σ a)).l : ℝ)
  let l : Label → Label → ℝ := fun i j => if C.S (rel i j) = true then L' (st i) (rel i j) else L' (st j) (rel j i)
  have hnb : ∀ i j, Nb (rel i j) (st i).1 (st j).1 := by
    intro i j
    have hj := mu_rel i j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h] at hj; rw [← hj, r1]
    · rcases h with h | h
      · rw [h] at hj; rw [← hj, r4]
      · rw [h] at hj; rw [← hj, r5]
  have ssym : ∀ i j k, s i j k = s i k j := by
    intro i j k
    simp only [s]
    rw [real_inner_comm (Z k) (Z j)]
    exact Dat.R_symm hC.psd (rel i j).isLt (rel i k).isLt _ _ _
  have arsym : ∀ i j k, ar i j k = ar i k j := by
    intro i j k
    simp only [ar]
    rw [W2_symm, real_inner_comm (Z k) (Z j), hE.sw1]
  have ar0 : ∀ i j k, i = j ∨ i = k ∨ j = k → ar i j k = 0 := by
    intro i j k h
    simp only [ar]
    rcases h with h | h | h <;> rw [h]
    · rw [rel_self, W2_zero, zero_mul]
    · rw [rel_self, W2_zero', zero_mul]
    · rw [W2_self, zero_mul]
  have arsum : ∑ i, ∑ j, ∑ k, ar i j k = C.ua * (4 * Real.pi) := by
    have one : ∀ r : Label → Role, (∀ g, r (mu g 1) = r g) → (∀ g, r (mu g 4) = flp (r g)) → (∀ g, r (mu g 5) = flp (r g)) →
        ∑ i, ∑ j, ∑ k, W (r i) (rel i j) (rel i k) * Ω ⟪Z i, Z j⟫ ⟪Z i, Z k⟫ ⟪Z j, Z k⟫ = 4 * Real.pi := by
      intro r r1 r4 r5
      have hq := quad_sum r1 r4 r5 (fun g => Ω ⟪Z g, Z (mu g 4)⟫ ⟪Z g, Z (mu g 5)⟫ ⟪Z (mu g 4), Z (mu g 5)⟫) hE.quad
      rw [← hE.area, sum_add_distrib, ← hq, ← sum_add_distrib]
      refine sum_congr rfl fun g _ => ?_
      rw [sum_rel g, sum_congr rfl fun a _ => sum_rel g _]
      simp only [rel_mu]
      exact W_sum (r g) (fun a b => Ω ⟪Z g, Z (mu g a)⟫ ⟪Z g, Z (mu g b)⟫ ⟪Z (mu g a), Z (mu g b)⟫) fun a b => by
        rw [real_inner_comm (Z (mu g b)) (Z (mu g a)), hE.sw1]
    have o1 := one (fun g => (st g).1) r1 r4 r5
    have o2 := one (fun g => flp (st g).1) (fun g => by simp only [r1]) (fun g => by simp only [r4]) (fun g => by simp only [r5])
    have sp : (C.ua : ℝ) = C.uL + C.uS := by exact_mod_cast hE.split
    rw [sp, add_mul]
    nth_rw 1 [← o1]
    rw [← o2]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [ar, W2]; ring
  have ersym : ∀ i j, er i j = er j i := by
    intro i j
    simp only [er]
    rw [rel_swap i j, hC.qinv, P_iv hC, real_inner_comm]
  have dist : ∀ i j, i ≠ j → 0 < ‖Z i - Z j‖ := fun i j h => norm_pos_iff.mpr (sub_ne_zero.mpr fun h' => h (hinj h'))
  have dsq : ∀ i j, 1 - ‖Z i - Z j‖ ^ 2 / 2 = ⟪Z i, Z j⟫ := by
    intro i j; rw [norm_sub_sq_real, hx, hx]; ring
  have hs' : ∀ i, 0 ≤ ∑ j, ∑ k, s' i j k := by
    intro i
    have h0 := Dat.R0_nonneg hC.psd hx i
    have hB : ∑ j, |(C.D.la (rel i j).val : ℝ)| ≤ C.bF := by
      rw [sum_rel i]
      simp only [rel_mu]
      exact_mod_cast hC.lamB
    have hf := force_bound hx hZ.stat i (P := fun j => C.D.pf (rel i j).val ⟪Z i, Z j⟫) (L := fun j => (C.D.la (rel i j).val : ℝ))
      (E := fun j => |C.D.pf (rel i j).val ⟪Z i, Z j⟫ - C.cF * (‖Z i - Z j‖⁻¹) ^ 3|) (c := C.cF) (fun j _ => le_rfl) hB
    obtain ⟨H, p, e, hV⟩ := hC.env
    have box : ∀ j, i ≠ j → (loT (rel i j) : ℝ) / 10000 ≤ 1 - ‖Z i - Z j‖ ^ 2 / 2 ∧ 1 - ‖Z i - Z j‖ ^ 2 / 2 ≤ (hiT (rel i j) : ℝ) / 10000 := by
      intro j h
      have b1 := hZ.low i (rel i j) (rel_ne h)
      have b2 := hZ.high i (rel i j) (rel_ne h)
      rw [mu_rel i j, ← dsq] at b1 b2
      exact ⟨b1, b2⟩
    have r1 : rel i (mu i 1) = 1 := rel_mu i 1
    have g0 : i ≠ mu i 1 := fun h => by rw [← h, rel_self] at r1; exact absurd r1 (by decide)
    have r1' : ∀ j, rel i j = 1 ↔ j = mu i 1 := fun j => ⟨fun h => by rw [← mu_rel i j, h], fun h => by rw [h, r1]⟩
    have r0' : ∀ j, rel i j = 0 ↔ j = i := fun j => ⟨fun h => by by_contra k; exact rel_ne (Ne.symm k) h, fun h => by rw [h, rel_self]⟩
    have bg := box _ g0
    rw [r1] at bg
    have hk := cond_sum hx hinj hZ.stat i (mu i 1) g0.symm (Nat.cast_nonneg C.cF) (cl := fun m => (C.cl m.val : ℝ)) (H := fun m => H m ⟪Z i, Z (mu i 1)⟫)
      (fun m => Nat.cast_nonneg _) (fun m => by rw [← dsq]; exact hV.abs m _ bg.1 bg.2) (P := fun m j => p m (rel i j) ⟪Z i, Z j⟫)
      (E := fun m j => e m (rel i j) ⟪Z i, Z j⟫)
      (fun m j a b => by
        have := hV.far m (rel i j) (fun h => a ((r0' j).mp h)) (fun h => b ((r1' j).mp h)) _ (dist i j (Ne.symm a)) (box j (Ne.symm a)).1 (box j (Ne.symm a)).2
        rwa [dsq] at this)
      (fun m => by
        have := hV.near m _ (dist i _ g0) bg.1 bg.2
        rw [dsq] at this
        simp only [r1]
        exact this)
      (Q := fun j => C.D.cf (rel i j).val ⟪Z i, Z j⟫ ⟪Z i, Z (mu i 1)⟫) (fun j => by rw [hV.form]; simp only [r0', r1'])
    have he : 2 * (C.bF : ℝ) * ∑ j, (if j ≠ i then |C.D.pf (rel i j).val ⟪Z i, Z j⟫ - C.cF * (‖Z i - Z j‖⁻¹) ^ 3| else 0) +
        2 * ∑ j, (if j ≠ i then ∑ m, (C.cl m.val : ℝ) * e m (rel i j) ⟪Z i, Z j⟫ else 0) ≤ ∑ j, if i ≠ j then er i j / 2 else 0 := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      by_cases h : i = j
      · rw [if_neg fun h' => h' h.symm, if_neg fun h' => h' h.symm, if_neg fun h' => h' h, mul_zero, mul_zero, add_zero]
      · rw [if_pos fun h' => h h'.symm, if_pos fun h' => h h'.symm, if_pos h]
        have := hV.err (rel i j) (rel_ne h) _ (dist i j h) (box j h).1 (box j h).2
        rw [dsq] at this
        simp only [er]
        linarith
    have e : ∑ j, ∑ k, s' i j k = (∑ j, ∑ k, C.D.R0 (rel i j).val (rel i k).val ⟪Z i, Z j⟫ ⟪Z i, Z k⟫ ⟪Z j, Z k⟫) +
        (∑ j, ∑ k, (⟪Z j, Z k⟫ - ⟪Z i, Z j⟫ * ⟪Z i, Z k⟫) * ((C.D.la (rel i k).val : ℝ) * C.D.pf (rel i j).val ⟪Z i, Z j⟫ +
          (C.D.la (rel i j).val : ℝ) * C.D.pf (rel i k).val ⟪Z i, Z k⟫)) +
        (∑ j, ∑ k, (⟪Z j, Z k⟫ - ⟪Z i, Z j⟫ * ⟪Z i, Z k⟫) * ((if k = mu i 1 then C.D.cf (rel i j).val ⟪Z i, Z j⟫ ⟪Z i, Z (mu i 1)⟫ else 0) +
          if j = mu i 1 then C.D.cf (rel i k).val ⟪Z i, Z k⟫ ⟪Z i, Z (mu i 1)⟫ else 0)) + ∑ j, if i ≠ j then er i j / 2 else 0 := by
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      have : (if i ≠ j then er i j / 2 else 0) = ∑ k, if j = k ∧ i ≠ j then er i j / 2 else 0 := by
        simp only [ite_and]
        rw [sum_ite_eq univ j fun _ => if i ≠ j then er i j / 2 else 0, if_pos (mem_univ j)]
      rw [this, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      have k1 : ∀ j, (rel i j).val = 1 ↔ j = mu i 1 := fun j => by rw [← r1' j, Fin.ext_iff]; rfl
      have c1 : (if (rel i k).val = 1 then C.D.cf (rel i j).val ⟪Z i, Z j⟫ ⟪Z i, Z k⟫ else 0) =
          if k = mu i 1 then C.D.cf (rel i j).val ⟪Z i, Z j⟫ ⟪Z i, Z (mu i 1)⟫ else 0 := by
        by_cases q : k = mu i 1
        · rw [if_pos ((k1 k).mpr q), if_pos q, q]
        · rw [if_neg fun h => q ((k1 k).mp h), if_neg q]
      have c2 : (if (rel i j).val = 1 then C.D.cf (rel i k).val ⟪Z i, Z k⟫ ⟪Z i, Z j⟫ else 0) =
          if j = mu i 1 then C.D.cf (rel i k).val ⟪Z i, Z k⟫ ⟪Z i, Z (mu i 1)⟫ else 0 := by
        by_cases q : j = mu i 1
        · rw [if_pos ((k1 j).mpr q), if_pos q, q]
        · rw [if_neg fun h => q ((k1 j).mp h), if_neg q]
      simp only [s', s]
      rw [Dat.R_eq, c1, c2]; ring
    rw [e]
    have h0' : 0 ≤ ∑ j, ∑ k, C.D.R0 (rel i j).val (rel i k).val ⟪Z i, Z j⟫ ⟪Z i, Z k⟫ ⟪Z j, Z k⟫ := h0
    linarith
  have shsym : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → sh i j k = sh j i k := by
    intro i j k hij hik hjk
    have hab : rel i j ≠ rel i k := fun e => hjk (by rw [← mu_rel i j, e, mu_rel])
    have := hC.sym (st i).1 (rel i j) (rel i k) (rel_ne hij) (rel_ne hik) hab (st j).1 (hnb i j)
    simp only [sh]
    rw [this, ← rel_rel, ← rel_swap, rel_swap i j, P_iv hC, real_inner_comm]
  let T : Label → Label → Label → Prop := fun i j k => i ≠ j → i ≠ k → j ≠ k →
    2 * (s i j k + s j i k + s k i j) - 2 * Λ * (ar i j k + ar j i k + ar k i j) ≤ sh i j k + sh i k j + sh j k i
  have hT : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → T i j k := by
    refine triples (N := C.nT) (A := C.A) (B := C.B) ?_ ?_ C.cov hC.cover ?_
    · intro i j k h a b c
      have := h a.symm c b
      rw [ssym k j i, arsym k j i, ← shsym i j k a.symm c b]
      linarith
    · intro i j k h a b c
      have := h b a c.symm
      rw [ssym i k j, arsym i k j, shsym k j i c a.symm b.symm]
      linarith
    · intro c hc g _ _ _
      obtain ⟨⟨a0, b0, ab, m0⟩, ⟨t1, t2, t3, t4, t5, t6⟩, ⟨s1, s2⟩, s3, k1, k2, k3, wf, af⟩ := hC.fit c hc (st g).1
      have ok := hC.tris c hc (st g).1
      generalize C.tri (C.tix (st g).1 c) = T at *
      have b1 : ∀ a, a ≠ 0 → (lo1 (st g).1 a : ℝ) / 10000 ≤ ⟪Z g, Z (mu g a)⟫ ∧ ⟪Z g, Z (mu g a)⟫ ≤ (hi1 (st g).1 a : ℝ) / 10000 := by
        intro a ha
        unfold lo1 hi1
        split_ifs with e
        · rw [e]; exact h1 g
        · exact ⟨hZ.low g a ha, hZ.high g a ha⟩
      have ej : mu (mu g (C.A c)) (mu (iv (C.A c)) (C.B c)) = mu g (C.B c) := by
        rw [mu_assoc, ← mu_assoc (C.A c), mu_iv, zero_mu]
      have b3 := hZ.low (mu g (C.A c)) _ m0
      have b4 := hZ.high (mu g (C.A c)) _ m0
      rw [ej] at b3 b4
      have q1 : rel (mu g (C.A c)) g = iv (C.A c) := by rw [rel_swap, rel_mu]
      have q2 : rel (mu g (C.B c)) g = iv (C.B c) := by rw [rel_swap, rel_mu]
      have q3 : rel (mu g (C.A c)) (mu g (C.B c)) = mu (iv (C.A c)) (C.B c) := by rw [rel_rel g, rel_mu, rel_mu]
      have q4 : rel (mu g (C.B c)) (mu g (C.A c)) = mu (iv (C.B c)) (C.A c) := by rw [rel_rel g, rel_mu, rel_mu]
      have hW := wok_cell hE g (C.A c) (C.B c) T wf
      have H := Tri.sound hC.shok hC.inj3 ok (k1.mem (b1 _ a0).1 (b1 _ a0).2) (k2.mem (b1 _ b0).1 (b1 _ b0).2)
        (k3.mem b3 b4) (gram_nonneg (hx g) (hx _) (hx _)) hW
      unfold Tri.Holds at H
      have s4 := s3 (st (mu g (C.A c))).1 (by have := hnb g (mu g (C.A c)); rwa [rel_mu] at this)
      have hA : (C.D.lA : ℝ) * Ex.polR (C.D.aL T.ar) ⟪Z g, Z (mu g (C.B c))⟫ ⟪Z (mu g (C.A c)), Z (mu g (C.B c))⟫ ⟪Z g, Z (mu g (C.A c))⟫ ≤
          2 * Λ * ((W2 C (st g).1 (C.A c) (C.B c) + W2 C (rl (st g).1 (C.A c)) (iv (C.A c)) (mu (iv (C.A c)) (C.B c)) + W2 C (rl (st g).1 (C.B c)) (iv (C.B c)) (mu (iv (C.B c)) (C.A c))) *
            Ω ⟪Z g, Z (mu g (C.A c))⟫ ⟪Z g, Z (mu g (C.B c))⟫ ⟪Z (mu g (C.A c)), Z (mu g (C.B c))⟫) := by
        exact area_cell hE af (b1 _ a0).1 (b1 _ a0).2 (b1 _ b0).1 (b1 _ b0).2 b3 b4 (ray_cell hE g (C.A c) (C.B c))
      rw [t1, t2, t3, t4, t5, t6, s1, s2, s4] at H
      simp only [s, sh, ar, rel_mu, q1, q2, q3, q4]
      rw [W2_role C (q := (st g).1) (a := C.A c) (fun h => by have := (hnb g (mu g (C.A c))).2; rw [rel_mu] at this; exact this h),
        W2_role C (q := (st g).1) (a := C.B c) (fun h => by have := (hnb g (mu g (C.B c))).2; rw [rel_mu] at this; exact this h)]
      rw [real_inner_comm (Z g) (Z (mu g (C.A c))), real_inner_comm (Z g) (Z (mu g (C.B c))),
        real_inner_comm (Z (mu g (C.A c))) (Z (mu g (C.B c)))]
      rw [hE.sw2 ⟪Z g, Z (mu g (C.A c))⟫ ⟪Z g, Z (mu g (C.B c))⟫, hE.sw2 ⟪Z g, Z (mu g (C.B c))⟫ ⟪Z g, Z (mu g (C.A c))⟫,
        hE.sw1 ⟪Z g, Z (mu g (C.A c))⟫ ⟪Z g, Z (mu g (C.B c))⟫]
      linarith
  have zsym : ∀ i j, z i j = z j i := by
    intro i j
    simp only [z]
    refine sum_congr rfl fun k _ => ?_
    have e : C.cor k (rel j i) = C.cor k (rel i j) := by
      have := corr_iv (fun a => (C.y k a : ℝ)) (rel i j)
      rw [rel_swap i j]
      simp only [corr] at this
      unfold Cert.cor
      exact_mod_cast this
    rw [e, real_inner_comm]
  have tsym : ∀ i j, C.ref i j = C.ref j i := by
    intro i j; unfold ref; rw [rel_swap i j, hC.tau]
  have lsym : ∀ i j, i ≠ j → l i j = l j i := by
    intro i j hij
    simp only [l]
    by_cases a1 : C.S (rel i j) = true <;> by_cases a2 : C.S (rel j i) = true
    · rw [if_pos a1, if_pos a2]
      simp only [L']
      have a2' := a2
      rw [rel_swap i j] at a2'
      obtain ⟨i1, i2⟩ := hC.inv _ a1 a2'
      have e : rel j i = rel i j := by rw [rel_swap i j, i1]
      rw [e, i2 (st i), i2 (st j)]
      by_cases e1 : rel i j = 1
      · rw [if_pos e1, if_pos e1, (hnb i j).1 e1]
      · rw [if_neg e1, if_neg e1]
    · rw [if_pos a1, if_neg a2]
    · rw [if_neg a1, if_pos a2]
    · rw [rel_swap i j] at a2
      rcases hC.half _ (rel_ne hij) with h | h
      · exact absurd h a1
      · exact absurd h a2
  have hκ : (0 : ℝ) < C.g.κ := by exact_mod_cast hC.kap
  have hp : (C.g.κ : ℝ) * ((C.g.kp : ℝ) / C.g.κ) = C.g.kp := by field_simp
  have hH : ∀ i j, i ≠ j → (i ≠ j → ((∑ k, if i ≠ k ∧ j ≠ k then sh i j k else 0) + er i j) + diag s i j + 2 * z i j +
      C.g.κ * ((C.g.kp : ℝ) / C.g.κ) * (⟪Z i, Z j⟫ - C.ref i j) ^ 2 ≤ C.g.κ * ‖Z i - Z j‖⁻¹ + l i j) := by
    refine pairsRel (S := fun a => a ≠ 0 ∧ C.S a = true) ?_ ?_ ?_
    · intro i j h hji
      have := h hji.symm
      have e : (∑ k, if j ≠ k ∧ i ≠ k then sh j i k else 0) = ∑ k, if i ≠ k ∧ j ≠ k then sh i j k else 0 := by
        refine sum_congr rfl fun k _ => ?_
        by_cases c : i ≠ k ∧ j ≠ k
        · rw [if_pos c, if_pos c.symm, shsym i j k hji.symm c.1 c.2]
        · rw [if_neg c, if_neg fun h => c h.symm]
      have e' : diag s j i = diag s i j := by unfold diag; ring
      rw [e, e', ersym j i, zsym j i, tsym j i, lsym j i hji, real_inner_comm, norm_sub_rev]
      exact this
    · intro a ha
      rcases hC.half a ha with h | h
      · exact Or.inl ⟨ha, h⟩
      · refine Or.inr ⟨fun h0 => ha ?_, h⟩
        rw [← iv_iv a, h0]; rfl
    · rintro a ⟨ha, hS⟩ g hne
      obtain ⟨p1, p2, p3, p4⟩ := hC.pfit a ha hS (st g)
      have ok := hC.prs a ha hS (st g)
      have hl : l g (mu g a) = ((C.pr (C.pix (st g) a)).l : ℝ) := by simp only [l, L', rel_mu, hS, if_true]
      rw [hl]
      generalize C.pr (C.pix (st g) a) = p at *
      have hd : 0 < ‖Z g - Z (mu g a)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hne (hinj h))
      have hsq : ‖Z g - Z (mu g a)‖ ^ 2 = 2 - 2 * ⟪Z g, Z (mu g a)⟫ := by
        rw [norm_sub_sq_real, hx, hx]; ring
      have H := Pr.sound hC.shok ok hd (p4.mem hd hsq (h2 g a ha).1 (h2 g a ha).2)
      rw [show 1 - ‖Z g - Z (mu g a)‖ ^ 2 / 2 = ⟪Z g, Z (mu g a)⟫ by rw [hsq]; ring] at H
      refine le_trans (le_of_eq ?_) H
      unfold Pr.H
      rw [hp, p1, p2, p3, ← zonal_sum hC a]
      have hc : ⟪Z (mu g a), Z g⟫ = ⟪Z g, Z (mu g a)⟫ := real_inner_comm _ _
      have n1 : ∀ i, ⟪Z i, Z i⟫ = (1 : ℝ) := fun i => by rw [real_inner_self_eq_norm_sq, hx]; norm_num
      have q1 : rel (mu g a) g = iv a := by rw [rel_swap, rel_mu]
      congr 1
      · congr 1
        · congr 1
          · rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
            simp only [er, rel_mu]
            congr 1
            rw [List.map_map, oth, list_filter_sum _ (fun b : Label => b ≠ 0 ∧ b ≠ a), ← Fin.sum_univ_def, sum_rel g]
            refine sum_congr rfl fun b _ => ?_
            have c1 : (g ≠ mu g b ∧ mu g a ≠ mu g b) ↔ (b ≠ 0 ∧ b ≠ a) := by
              refine and_congr (not_congr ⟨fun h => ?_, fun h => by rw [h, mu_zero]⟩)
                (not_congr ⟨fun h => (mu_left_inj _ _ _ h).symm, fun h => by rw [h]⟩)
              have := congrArg (rel g) h
              rwa [rel_self, rel_mu, eq_comm] at this
            simp only [c1, sh, rel_mu, Function.comp]
          · unfold diag
            simp only [s, rel_self, rel_mu, q1, n1, hc]
            rfl
        · simp only [z, rel_mu]
      · simp only [ref, rel_mu]
  have hz : 0 ≤ ∑ i, ∑ j, z i j := by
    have e : ∑ i, ∑ j, z i j = ∑ l ∈ range C.g.Lz, ∑ i, ∑ j, corr (fun a => (C.y l a : ℝ)) (rel i j) * Zonal.P (l + 1) ⟪Z i, Z j⟫ := by
      simp only [z]
      rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
      refine sum_congr rfl fun k _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      congr 1
      unfold Cert.cor corr
      push_cast; rfl
    rw [e]
    exact sum_nonneg fun k _ => corr_nonneg _ hx _
  have main := compare' (κ := (C.g.κ : ℝ)) (p := (C.g.kp : ℝ) / C.g.κ) (c := 4 * Real.pi * (Λ * C.ua)) (s := s'') (sh := sh) (z := z) (t := C.ref) (l := l)
    tsym (by
      have h := sum_nonneg fun i (_ : i ∈ univ) => hs' i
      simp only [s'', sum_sub_distrib, ← mul_sum, arsum]
      linarith) hz (fun i j k a b c => by
      have := hT i j k a b c a b c
      simp only [s'', s', if_neg fun h : j = k ∧ i ≠ j => c h.1, if_neg fun h : i = k ∧ j ≠ i => b h.1, if_neg fun h : i = j ∧ k ≠ i => a h.1, add_zero]
      linarith) (fun i j h => by
      have := hH i j h h
      have e : diag s'' i j = diag s i j + er i j := by
        have e1 : er i j = er i j / 2 + er j i / 2 := by rw [← ersym i j]; ring
        rw [e1]
        simp only [diag, s'', ar0 _ _ _ (Or.inl rfl), ar0 _ _ _ (Or.inr (Or.inl rfl)), ar0 _ _ _ (Or.inr (Or.inr rfl)), s', h, h.symm, ne_eq, not_true_eq_false, not_false_eq_true, and_true, and_false, if_false, if_true, add_zero]
        ring
      rw [e]
      linarith)
  have n1 : ∀ i, ⟪Z i, Z i⟫ = (1 : ℝ) := fun i => by rw [real_inner_self_eq_norm_sq, hx]; norm_num
  have m1 : ∑ i, s'' i i i = 24 * ∑ q ∈ range 6, ∑ p ∈ range 6, C.D.g 0 0 p 0 q := by
    have : ∀ i, s'' i i i = ∑ q ∈ range 6, ∑ p ∈ range 6, C.D.g 0 0 p 0 q := by
      intro i
      simp only [s'', ar0 _ _ _ (Or.inl rfl), s', s, mul_zero, sub_zero, rel_self, n1, ne_eq, not_true_eq_false, and_false, if_false, add_zero]
      exact R_base C.D hC.one
    simp only [this]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have m2 : ∑ i, z i i = 24 * ∑ l ∈ range C.g.Lz, (C.cor l 0 : ℝ) := by
    have : ∀ i, z i i = ∑ l ∈ range C.g.Lz, (C.cor l 0 : ℝ) := by
      intro i
      simp only [z, rel_self, n1, Zonal.P_one, mul_one]
    simp only [this]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have m3 : off l ≤ 12 * C.K := by
    refine le_trans (le_of_eq ?_) (loss_sum hC r4 e1 e2 e3)
    rw [off_rel, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a ≠ 0
    · simp only [if_pos ha, l, rel_mu, pv, L']
      by_cases hS : C.S a = true
      · simp only [if_pos hS]
      · simp only [if_neg hS]
        rw [← sum_right a (fun g => ((C.pr (C.pix (st g) (iv a))).l : ℝ))]
        exact sum_congr rfl fun g _ => by rw [rel_swap, rel_mu]
    · simp only [if_neg ha, sum_const_zero]
  rw [m1, m2, hp] at main
  have := hC.final
  simp only [Λ] at main
  linarith

end Cert
end P24.Term
