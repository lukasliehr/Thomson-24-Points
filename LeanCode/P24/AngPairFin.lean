import P24.AngPairTr

/-! # `PairSound`: the pairs that are not edges and the final inequality -/
set_option linter.unusedVariables false
namespace P24.Ang
open P24 CaseGeometry Finset
open T24.Ang (Root)
open T24.One (at' gam)

/-- what the marks of a slot mean -/
structure Slm (M : ℕ) (Z : Config) (c h r k : ℕ) (i j : Label) : Prop where
  c3 : c ≤ 3
  rng : Rng24 c (prod Z i j)
  h' : h ≠ 0 → 0.10 ≤ prod Z i j
  r' : r ≠ 0 → -0.243 < prod Z i j
  k' : k ≠ 0 → prod Z i j ≤ 0.10
  hk : h = 0 ∨ k = 0

/-- the constant of the final inequality -/
theorem const_ok : 2^58 * (U + 352) ≤ 165832503571794711562 := by unfold U; norm_num
theorem pi_ok : 2 * Real.pi * 2^42 ≤ 27633741218862 := by
  have := Real.pi_lt_d20
  linarith

/-- **The final inequality in real numbers.** -/
theorem final_real {M B : ℕ} (fit : fitB B = true) {Z : Config} (hZ : ∀ i, ‖Z i‖ = 1) (sym : ∀ i j, tabOf M i j = tabOf M j i)
    {c h r k n : Fin 288 → ℕ} {y : ℕ → Fin 288 → ℕ} (hy : ∀ l s, slr s ≠ slc s → y l s = xg (gm B) (slr s) (slc s) l)
    (hn : ∀ s, n s = if slr s ≠ slc s ∧ tabOf M (slr s) (slc s) = false then 1 else 0) (hl : ∀ s, slr s ≠ slc s → ∀ l < 6, lbd l ≤ y l s)
    (hs : ∀ s, slr s ≠ slc s → tabOf M (slr s) (slc s) = false → Slm M Z (c s) (h s) (r s) (k s) (slr s) (slc s)) {t P fix : ℕ}
    (ht : t = ∑ l ∈ range 6, ∑ i : Label, xg (gm B) i i l)
    (H : (∑ s, n s * ∑ l ∈ range 6, y l s) * 33554432 + t * 16777222 + (∑ v ∈ range 24, (P >>> (17 * v)) % 2^17) * 27633741218862 + fix + 165832503571794711562 ≤
      (∑ s, n s * (tmin (fun j => gmin j fun l => y l s) (fun j => (mlist (c s) (h s) (r s) (k s)).getD j 0) - 2^66)) + (∑ f ∈ range 44, wf P f) * 4194304 + 41505189009253466112) :
    U + 352 + 2 * Real.pi / 2^16 * ∑ v ∈ range 24, (((P >>> (17 * v)) % 2^17 : ℕ) : ℝ) + (fix : ℝ) / 2^58 + trc B ≤
      pairs (fun i j => if tabOf M i j = true then 0 else gp B Z i j) + (∑ f ∈ range 44, (wf P f : ℝ)) / 2^36 := by
  -- the slots
  obtain ⟨F, hF⟩ : ∃ F : Label → Label → ℝ, F = fun i j : Label => 2^58 * (if tabOf M i j = true then 0 else gp B Z i j) + 2^33 * ∑ l ∈ range 6, |al (xg (gm B) i j) l| := ⟨_, rfl⟩
  have slot (s : Fin 288) : ((n s * (tmin (fun j => gmin j fun l => y l s) (fun j => (mlist (c s) (h s) (r s) (k s)).getD j 0) - 2^66) : ℕ) : ℝ) - 2^25 * ((n s * ∑ l ∈ range 6, y l s : ℕ) : ℝ) ≤
      if slr s ≠ slc s then F (slr s) (slc s) else 0 := by
    have pos : 0 ≤ ∑ l ∈ range 6, |al (xg (gm B) (slr s) (slc s)) l| := sum_nonneg fun l _ => abs_nonneg _
    by_cases u : slr s = slc s
    · have e : n s = 0 := by rw [hn, if_neg fun q => q.1 u]
      rw [e, if_neg fun q => q u]; simp
    · rw [if_pos u]
      cases b : tabOf M (slr s) (slc s) with
      | true =>
        have e : n s = 0 := by rw [hn, if_neg fun q => by rw [b] at q; exact Bool.false_ne_true q.2.symm]
        rw [e, hF]; beta_reduce; rw [b, if_pos rfl]; simp only [zero_mul, Nat.cast_zero, mul_zero, sub_zero, zero_add]
        exact mul_nonneg (by positivity) pos
      | false =>
        have e : n s = 1 := by rw [hn, if_pos ⟨u, b⟩]
        have q := hs s u b
        have v := slot_val q.c3 q.rng (prod_lo hZ _ _) q.h' q.r' q.k' q.hk fun l => y l s
        have ge : 2^66 ≤ tmin (fun j => gmin j fun l => y l s) (fun j => (mlist (c s) (h s) (r s) (k s)).getD j 0) := tmin_ge (by decide) fun j hj => by
          obtain ⟨a, ha, e⟩ := gmin_mem hj fun l => y l s
          rw [e]; exact vrow_ge hj ha (hl s u)
        have ex : (fun l => y l s) = xg (gm B) (slr s) (slc s) := funext fun l => hy l s u
        rw [e, one_mul, one_mul, hF]; beta_reduce; rw [b, if_neg Bool.false_ne_true]
        generalize tmin (fun j => gmin j fun l => y l s) (fun j => (mlist (c s) (h s) (r s) (k s)).getD j 0) = T at v ge ⊢
        rw [ex] at v
        have ex' (l) : y l s = xg (gm B) (slr s) (slc s) l := hy l s u
        simp only [ex'] at v ⊢
        rw [Nat.cast_sub ge, Nat.cast_sum]
        unfold gp
        push_cast at v ⊢
        linarith
  have tot := sum_le_sum fun s (_ : s ∈ (univ : Finset (Fin 288))) => slot s
  rw [sum_sub_distrib, ← mul_sum, slot_pairs F fun i j => by
    have e : xg (gm B) i j = xg (gm B) j i := funext fun l => xg_comm fit i j l
    have g : gp B Z i j = gp B Z j i := by unfold gp; rw [e, prod_comm]
    rw [hF]; beta_reduce; rw [sym i j, g, e], hF, pairs_add, pairs_mul, pairs_mul, ← Nat.cast_sum, ← Nat.cast_sum] at tot
  obtain ⟨t0, t1⟩ := abs_tr fit
  have tr : (t : ℝ) = 2^34 * trc B + 144 * 2^34 := by
    rw [ht]; unfold trc; push_cast
    rw [mul_sum, show (144:ℝ) * 2^34 = ∑ l ∈ range 6, ∑ i : Label, (2:ℝ)^34 by simp only [sum_const, card_univ, Fintype.card_fin, card_range, nsmul_eq_mul]; norm_num, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have H' := (Nat.cast_le (α := ℝ)).mpr H
  generalize (∑ s, n s * ∑ l ∈ range 6, y l s) = S2 at H' tot
  generalize (∑ s, n s * (tmin (fun j => gmin j fun l => y l s) (fun j => (mlist (c s) (h s) (r s) (k s)).getD j 0) - 2^66)) = S1 at H' tot
  generalize pairs (fun i j => ∑ l ∈ range 6, |al (xg (gm B) i j) l|) = Q at tot t1
  generalize pairs (fun i j => if tabOf M i j = true then 0 else gp B Z i j) = G at tot ⊢
  have L0 : 0 ≤ ∑ v ∈ range 24, (((P >>> (17 * v)) % 2^17 : ℕ) : ℝ) := sum_nonneg fun v _ => Nat.cast_nonneg _
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, tr, Nat.cast_sum, Nat.cast_sum] at H'
  generalize ∑ v ∈ range 24, (((P >>> (17 * v)) % 2^17 : ℕ) : ℝ) = L at L0 H' ⊢
  generalize ∑ f ∈ range 44, (wf P f : ℝ) = W at H' ⊢
  have pi := mul_le_mul_of_nonneg_right pi_ok L0
  have co := const_ok
  generalize trc B = x at *
  have key : 2^58 * (U + 352 + 2 * Real.pi / 2^16 * L + (fix : ℝ) / 2^58 + x) ≤ 2^58 * (G + W / 2^36) := by
    have e : 2^58 * (U + 352 + 2 * Real.pi / 2^16 * L + (fix : ℝ) / 2^58 + x) = 2^58 * (U + 352) + 2 * Real.pi * 2^42 * L + fix + 2^58 * x := by ring
    have f : 2^58 * (G + W / 2^36) = 2^58 * G + 2^22 * W := by ring
    rw [e, f]
    push_cast at H'
    linarith
  exact le_of_mul_le_mul_left key (by positivity)
end P24.Ang
