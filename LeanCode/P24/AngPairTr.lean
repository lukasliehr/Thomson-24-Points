import P24.AngPairLeaf
import P24.AngPairSlot
import P24.AngPairSum

/-! # Pairs that are not edges: the entries off the diagonal, their size and their sum against the traces -/
set_option linter.unusedVariables false
namespace P24.Ang
open P24 CaseGeometry Finset
open T24.Ang (Root)
open T24.One (at' gam)

theorem lan_xg (B : ℕ) (i j : Label) (l : ℕ) : lan (gm B l) (24 * (i : ℕ) + j) = xg (gm B) i j l := by
  unfold lan xg; rw [Nat.and_two_pow_sub_one_eq_mod]
theorem lan_lt (X n : ℕ) : lan X n < 2^36 := Nat.mod_lt _ (by decide)

/-- a sum of one term per index over the pairs -/
theorem pairs_ends (a : Label → ℝ) : pairs (fun i j => a i + a j) = 23 * ∑ i, a i := by
  have e := sum_eq_diag_pairs (fun i j => a i + a j) fun i j => add_comm _ _
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at e
  push_cast at e
  linarith

/-- the entries off the diagonal against the traces -/
theorem abs_tr {B : ℕ} (fit : fitB B = true) : 0 ≤ trc B ∧ pairs (fun i j => ∑ l ∈ range 6, |al (xg (gm B) i j) l|) ≤ 23 / 2 * trc B := by
  have t : trc B = ∑ l ∈ range 6, ∑ i : Label, ((SS B l i i : ℤ) : ℝ) / 2^34 := by
    unfold trc
    refine sum_congr rfl fun l _ => sum_congr rfl fun i _ => ?_
    have := congrArg (Int.cast (R := ℝ)) (xg_int fit i i l)
    push_cast at this
    rw [this]; ring
  constructor
  · rw [t]
    refine sum_nonneg fun l _ => sum_nonneg fun i _ => div_nonneg ?_ (by positivity)
    exact_mod_cast SS_nonneg B l i
  · rw [pairs_sum, t, mul_sum]
    refine sum_le_sum fun l _ => ?_
    have k := pairs_ends fun i => ((SS B l i i : ℤ) : ℝ) / 2^34 / 2
    have m : pairs (fun i j => |al (xg (gm B) i j) l|) ≤ pairs fun i j => ((SS B l i i : ℤ) : ℝ) / 2^34 / 2 + ((SS B l j j : ℤ) : ℝ) / 2^34 / 2 := by
      refine pairs_mono fun i j _ => ?_
      rw [al_eq fit, abs_div, abs_neg, abs_of_pos (show (0:ℝ) < 2^34 by positivity)]
      have h : 2 * |((SS B l i j : ℤ) : ℝ)| ≤ ((SS B l i i : ℤ) : ℝ) + ((SS B l j j : ℤ) : ℝ) := by exact_mod_cast SS_abs B l i j
      have := mul_le_mul_of_nonneg_right h (show (0:ℝ) ≤ 1 / 2^35 by positivity)
      linarith
    refine m.trans (k.trans_le (le_of_eq ?_))
    rw [← sum_div]; ring

/-- the size of the entries from the test -/
theorem small_all {B : ℕ} (S : T24.Ang.small (T24.Ang.sel (gm B 0)) 36 = true ∧ T24.Ang.small (T24.Ang.sel (gm B 1)) 16 = true ∧ T24.Ang.small (T24.Ang.sel (gm B 2)) 10 = true ∧
    T24.Ang.small (T24.Ang.sel (gm B 3)) 7 = true ∧ T24.Ang.small (T24.Ang.sel (gm B 4)) 4 = true ∧ T24.Ang.small (T24.Ang.sel (gm B 5)) 1 = true) :
    ∀ l < 6, ∀ s, slr s ≠ slc s → 2^34 ≤ lan (gm B l) (sln s) + (at' gam l).toNat * 2^28 ∧ lan (gm B l) (sln s) ≤ 2^34 + (at' gam l).toNat * 2^28 := by
  obtain ⟨s0, s1, s2, s3, s4, s5⟩ := S
  intro l hl
  interval_cases l
  · exact small_spec _ 36 (by decide) s0
  · exact small_spec _ 16 (by decide) s1
  · exact small_spec _ 10 (by decide) s2
  · exact small_spec _ 7 (by decide) s3
  · exact small_spec _ 4 (by decide) s4
  · exact small_spec _ 1 (by decide) s5

theorem gam_all {B : ℕ} (fit : fitB B = true) (S : ∀ l < 6, ∀ s, slr s ≠ slc s → 2^34 ≤ lan (gm B l) (sln s) + (at' gam l).toNat * 2^28 ∧
    lan (gm B l) (sln s) ≤ 2^34 + (at' gam l).toNat * 2^28) (i j : Label) (hij : i < j) : Gam (xg (gm B) i j) := by
  intro l hl
  obtain ⟨u, e⟩ := slot_ok i j hij
  have h := S l hl _ u
  have x : lan (gm B l) (sln (slot (i, j))) = xg (gm B) i j l := by
    unfold sln
    rw [lan_xg]
    unfold ends at e
    split_ifs at e
    · rw [Prod.mk.injEq] at e; rw [e.1, e.2]
    · rw [Prod.mk.injEq] at e; rw [e.1, e.2, xg_comm fit]
  rw [x] at h
  have g : ∀ l < 6, 0 ≤ at' gam l := by decide
  have g := g l hl
  rw [abs_le]
  omega
end P24.Ang
