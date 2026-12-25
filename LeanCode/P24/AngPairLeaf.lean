import P24.AngPairPick

/-! # Pairs that are not edges: the final inequality of a certificate as an inequality of natural numbers -/
set_option linter.unusedVariables false
namespace P24.Ang
open P24 CaseGeometry Finset
open T24.Ang (Root)

section
variable {f n : Fin 288 → ℕ} {y : ℕ → Fin 288 → ℕ}
theorem S1_le (hf : ∀ s, f s ≤ 2^70) (hn : ∀ s, n s ≤ 1) (hl : ∀ s, n s = 1 → 2^66 ≤ f s) :
    ((((ps fun s => 2^71 + f s) - T24.Ang.TOP) &&& ps fun s => n s * (2^72 - 1)) - ((ps fun s => n s * (2^72 - 1)) &&& (T24.Ang.NS <<< 66))) % T24.Ang.G72 ≤
      ∑ s, n s * (f s - 2^66) := by
  have a : (ps fun s => 2^71 + f s) - T24.Ang.TOP = ps f := by
    rw [TOP_eq, ps_sub fun s => Nat.le_add_right _ _]; exact ps_congr fun s => Nat.add_sub_cancel_left ..
  have b : (ps fun s => n s * (2^72 - 1)) &&& (T24.Ang.NS <<< 66) = ps fun s => n s * 2^66 := by
    rw [NS_shl, Nat.and_comm]; exact and_full (fun s => by decide) hn
  rw [a, b, and_full (fun s => (hf s).trans_lt (by decide)) hn, ps_sub]
  · refine (ps_mod_le _).trans (sum_le_sum fun s _ => le_of_eq ?_)
    rw [Nat.mul_sub]
  · intro s
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hn s) with k | k
    · rw [k, zero_mul, zero_mul]
    · rw [k, one_mul, one_mul]; exact hl s k
theorem S2_eq (hy : ∀ l < 6, ∀ s, y l s ≤ 2^36) (hn : ∀ s, n s ≤ 1) :
    ((ps (y 0) + ps (y 1) + ps (y 2) + ps (y 3) + ps (y 4) + ps (y 5)) &&& ps fun s => n s * (2^72 - 1)) % T24.Ang.G72 = ∑ s, n s * ∑ l ∈ range 6, y l s := by
  have b (s) : ∑ l ∈ range 6, y l s ≤ 6 * 2^36 := by
    have := sum_le_card_nsmul (range 6) (fun l => y l s) (2^36) fun l hl => hy l (mem_range.mp hl) s
    rwa [card_range, smul_eq_mul] at this
  have e : ps (y 0) + ps (y 1) + ps (y 2) + ps (y 3) + ps (y 4) + ps (y 5) = ps fun s => ∑ l ∈ range 6, y l s := by
    simp only [ps_add]
    exact ps_congr fun s => by simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [e, and_full (fun s => (b s).trans_lt (by decide)) hn, ps_mod_eq]
  have := sum_le_card_nsmul univ (fun s : Fin 288 => n s * ∑ l ∈ range 6, y l s) (6 * 2^36) fun s _ => (Nat.mul_le_mul (hn s) (b s)).trans (le_of_eq (one_mul _))
  rw [card_univ, Fintype.card_fin, smul_eq_mul] at this
  exact this.trans_lt (by decide)

theorem leaf3_spec (ts : TotalSum) (hy : ∀ l < 6, ∀ s, y l s ≤ 2^36) {c h r k : Fin 288 → ℕ} (hc : ∀ s, c s < 32) (hh : ∀ s, h s ≤ 1) (hr : ∀ s, r s ≤ 1) (hk : ∀ s, k s ≤ 1)
    (hn : ∀ s, n s ≤ 1) (hl : ∀ s, n s = 1 → ∀ l < 6, lbd l ≤ y l s) {t P fix : ℕ}
    (H : T24.Ang.leaf3 (ps (y 0)) (ps (y 1)) (ps (y 2)) (ps (y 3)) (ps (y 4)) (ps (y 5)) t P fix (ps fun s => mkz (c s)) (ps fun s => mku (c s)) (ps fun s => b2 (c s)) (ps fun s => mkw (c s))
      (ps h) (ps r) (ps k) (ps fun s => n s * (2^72 - 1)) = true) :
    (∑ s, n s * ∑ l ∈ range 6, y l s) * 33554432 + t * 16777222 + (∑ v ∈ range 24, (P >>> (17 * v)) % 2^17) * 27633741218862 + fix + 165832503571794711562 ≤
      (∑ s, n s * (tmin (fun j => gmin j fun l => y l s) (fun j => (mlist (c s) (h s) (r s) (k s)).getD j 0) - 2^66)) + (∑ f ∈ range 44, wf P f) * 4194304 + 41505189009253466112 := by
  unfold T24.Ang.leaf3 at H
  simp only [oa, os, on, or', omd, ol] at H
  have q (s) := marks_num (c s) (hc s)
  rw [(ts P).1, (ts P).2, S2_eq hy hn, mins_eq hy (fun s => (q s).2.2.2.2.2.2.2.1) (fun s => (q s).2.2.2.2.2.1) (fun s => (q s).2.2.2.2.2.2.1) (fun s => (q s).2.2.2.2.2.2.2.2.1) hh hr hk] at H
  have S := S1_le (f := fun s => tmin (fun j => gmin j fun l => y l s) (fun j => (mlist (c s) (h s) (r s) (k s)).getD j 0)) (n := n) (fun s => tmin_top _ _) hn fun s hs => tmin_ge (by decide) fun j hj => by
    obtain ⟨a, ha, e⟩ := gmin_mem hj fun l => y l s
    rw [e]; exact vrow_ge hj ha (hl s hs)
  beta_reduce at S
  unfold mlist at S ⊢
  have F := final_spec H
  clear H
  generalize (((ps fun s => 2 ^ 71 + tmin (fun j => gmin j fun l => y l s) fun j =>
    [mku (c s), b2 (c s), h s ||| r s, h s, k s, mkz (c s) ||| k s, mkw (c s) ||| k s].getD j 0) - T24.Ang.TOP &&& ps fun s => n s * (2 ^ 72 - 1)) -
      ((ps fun s => n s * (2 ^ 72 - 1)) &&& T24.Ang.NS <<< 66)) % T24.Ang.G72 = S1 at S F
  linarith
end
end P24.Ang
