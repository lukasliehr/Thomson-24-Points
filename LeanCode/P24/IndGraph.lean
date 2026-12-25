import P24.IndAdj
import P24.IndStat
import P24.WalkScore

/-! # The rows of a stored graph -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option exponentiation.threshold 30000
namespace P24.Ind
open Finset P24.Walk P24.CaseGeometry Hull24

theorem vx_val (i : Label) : vx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
theorem row_wd (M : AdjTable) {i : ℕ} (hi : i < 24) : row (word M) i = wd (hood M (vx i)) := by
  have e : word M = L 32 24 fun k => wd (hood M (vx k)) := by
    rw [word_lv, L_pl]; unfold lv
    exact congrArg (pl 32 eV) (funext fun i => by rw [vx_val])
  unfold row; rw [e, L_read (fun k _ => (wd_lt _).trans (by norm_num)) hi]
section
variable {As : List ℕ} {M : AdjTable} {g : ℕ} (hA : As.getD g 0 = word M)
include hA
theorem rws_eq {i : ℕ} (hi : i < 24) : rws As (24*g+i) = wd (hood M (vx i)) := by
  unfold rws; rw [show (24*g+i)/24 = g by omega, show (24*g+i)%24 = i by omega, hA, row_wd M hi]
theorem rws_lt {i : ℕ} (hi : i < 24) : rws As (24*g+i) < 2^24 := by rw [rws_eq hA hi]; exact wd_lt _
theorem bt_xE {i j : ℕ} (hi : i < 24) (hj : j < 24) : bt (rws As) (24*g+i) j = xE M (vx i) (vx j) := by
  rw [bt_test, rws_eq hA hi]
  have : (wd (hood M (vx i))).testBit j = true ↔ M (vx i) (vx j) = true := by
    have := wd_bit (hood M (vx i)) (vx j)
    rw [show (vx j).val = j from Nat.mod_eq_of_lt hj, hood_mem] at this; exact this
  unfold xE; simp only [this]
theorem bt_deg {i : ℕ} (hi : i < 24) : ∑ j ∈ range 24, bt (rws As) (24*g+i) j = deg M (vx i) := by
  rw [sum_congr rfl fun j hj => bt_xE hA hi (mem_range.mp hj), Finset.sum_range (fun j => xE M (vx i) (vx j))]
  unfold deg hood xE; rw [card_filter]
  exact sum_congr rfl fun j _ => by rw [vx_val]
theorem bt_com {i j : ℕ} (hi : i < 24) (hj : j < 24) : ∑ v ∈ range 24, bt (rws As) (24*g+i) v * bt (rws As) (24*g+j) v = (com M (vx i) (vx j)).card := by
  rw [sum_congr rfl fun v hv => by rw [bt_xE hA hi (mem_range.mp hv), bt_xE hA hj (mem_range.mp hv)], Finset.sum_range (fun v => xE M (vx i) (vx v) * xE M (vx j) (vx v))]
  have : com M (vx i) (vx j) = univ.filter fun v => M (vx i) v = true ∧ M (vx j) v = true := by ext v; simp [com]
  rw [this, card_filter]
  refine sum_congr rfl fun v _ => ?_
  rw [vx_val]; unfold xE
  by_cases a : M (vx i) v = true <;> by_cases b : M (vx j) v = true <;> simp [a, b]
/-- adjacency in a lane -/
theorem ae_xE (hd : ∀ i, deg M i ≤ 7) {k : ℕ} (hk : k < 576) : ae (rws As) (576*g+k) = xE M (vx (k%24)) (vx (k/24)) := by
  rw [ae_eq hk (fun i hi => rws_lt hA hi) (fun i hi => by rw [bt_deg hA hi]; exact hd _), bt_xE hA (Nat.mod_lt _ (by norm_num)) (by omega)]
/-- the digits of the number of common neighbours -/
theorem TT_d (hd : ∀ i, deg M i ≤ 7) {i j : ℕ} (hi : i < 24) (hj : j < 24) :
    (TT (rws As) (24*g+i) (24*g+j) >>> 15) &&& 1 = d0 M (vx i) (vx j) ∧ (TT (rws As) (24*g+i) (24*g+j) >>> 16) &&& 1 = d1 M (vx i) (vx j) := by
  have := TT_digits (f := rws As) (r := 24*g+i) (r' := 24*g+j) (by rw [bt_deg hA hj]; exact hd _)
  rw [bt_com hA hi hj] at this; exact this
end
theorem xE_comm {M : AdjTable} (h : ∀ i j, M i j = M j i) (i j : Label) : xE M i j = xE M j i := by unfold xE; rw [h]
theorem d0_comm (M : AdjTable) (i j : Label) : d0 M i j = d0 M j i := by unfold d0 com; rw [inter_comm]
theorem d1_comm (M : AdjTable) (i j : Label) : d1 M i j = d1 M j i := by unfold d1 com; rw [inter_comm]
theorem GS_comm (vs : List (Label → ℤ)) (i j : Label) : GS vs i j = GS vs j i := by unfold GS; simp only [mul_comm]
/-- the number of edges -/
theorem edges {M : AdjTable} (sy : ∀ i j, M i j = M j i) (lp : ∀ i, M i i = false) (s : ∑ i, deg M i = 132) :
    ∑ i : Label, ∑ j : Label, (if i < j then xE M i j else 0) = 66 := by
  have d (i : Label) : deg M i = ∑ j, xE M i j := by unfold deg hood xE; rw [card_filter]
  have e (i j : Label) : xE M i j = (if i < j then xE M i j else 0) + (if j < i then xE M j i else 0) := by
    rcases lt_trichotomy i j with h | h | h
    · rw [if_pos h, if_neg h.not_gt, add_zero]
    · subst h; simp [xE, lp]
    · rw [if_neg h.not_gt, if_pos h, zero_add, xE_comm sy]
  have a : ∑ i : Label, ∑ j : Label, (if j < i then xE M j i else 0) = ∑ i : Label, ∑ j : Label, (if i < j then xE M i j else 0) := sum_comm
  simp only [d] at s
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => e i j] at s
  simp only [sum_add_distrib] at s
  omega
/-- degrees do not depend on the labels -/
theorem deg_rel {G H : AdjTable} {σ : Equiv.Perm Label} (h : ∀ i j, G i j = H (σ i) (σ j)) (i : Label) : deg G i = deg H (σ i) :=
  card_equiv σ fun v => by simp only [hood_mem, h]
end P24.Ind
