import P24.AngPairStm
import P24.AngPairAdj

/-! # Pairs that are not edges: the slots -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option exponentiation.threshold 40000
namespace P24.Ang
open P24 CaseGeometry Finset
open P24.Walk (pl testBit_pl_at)
noncomputable section

theorem pw_succ (w n : ℕ) (f : Fin (n+1) → ℕ) : pl w (Fin.val : Fin (n+1) → ℕ) f = f 0 + 2^w * pl w (Fin.val : Fin n → ℕ) fun i => f i.succ := by
  have h (i : Fin n) : f i.succ * 2^(w * ((i.succ : Fin (n+1)) : ℕ)) = 2^w * (f i.succ * 2^(w * (i : ℕ))) := by
    rw [Fin.val_succ, mul_add, mul_one, pow_add, mul_comm (2^(w * (i : ℕ))), mul_left_comm]
  unfold pl
  rw [Fin.sum_univ_succ, mul_sum, Fin.val_zero, mul_zero, pow_zero, mul_one, sum_congr rfl fun i _ => h i]

theorem foldr_pw (w : ℕ) (g : ℕ → ℕ) : ∀ n s, (List.range' s n).foldr (fun k a => a * 2^w + g k) 0 = pl w (Fin.val : Fin n → ℕ) fun i => g (s + i)
  | 0, s => by simp [pl]
  | n+1, s => by
    rw [List.range'_succ, List.foldr_cons, foldr_pw w g n (s+1), pw_succ]
    simp only [Fin.val_zero, add_zero, Fin.val_succ]
    rw [show (fun i : Fin n => g (s + 1 + i)) = fun i : Fin n => g (s + (i + 1)) from funext fun i => by congr 1; omega]
    ring

/-- the lower lane of slot `k` is used; the upper lane is used -/
def dA (k : ℕ) : ℕ := if (k / 12 % 2 = 1 ↔ 2 * (k % 12) < k / 12) ∧ k / 12 ≠ 2 * (k % 12) then 1 else 0
def dB (k : ℕ) : ℕ := if ¬(k / 12 % 2 = 1 ↔ 2 * (k % 12) < k / 12) ∧ k / 12 ≠ 2 * (k % 12) + 1 then 1 else 0

theorem SA_fold : Nat.beq T24.Ang.SA ((List.range' 0 288).foldr (fun k a => a * 2^72 + dA k) 0) = true := by decide +kernel
theorem SB_fold : Nat.beq T24.Ang.SB ((List.range' 0 288).foldr (fun k a => a * 2^72 + dB k) 0) = true := by decide +kernel
theorem SA_eq : T24.Ang.SA = ps fun s => dA s := by
  rw [Nat.eq_of_beq_eq_true SA_fold, foldr_pw]; exact ps_congr fun s => by rw [zero_add]
theorem SB_eq : T24.Ang.SB = ps fun s => dB s := by
  rw [Nat.eq_of_beq_eq_true SB_fold, foldr_pw]; exact ps_congr fun s => by rw [zero_add]

/-- the two lanes of a slot -/
theorem lanes_of (s : Fin 288) : (slr s ≠ slc s → (dA s = 1 ∧ dB s = 0 ∧ sln s = 2 * s) ∨ (dA s = 0 ∧ dB s = 1 ∧ sln s = 2 * s + 1)) ∧
    (¬slr s ≠ slc s → dA s = 0 ∧ dB s = 0) := by
  revert s; decide +kernel

theorem used_slots : UsedSlots := by
  unfold UsedSlots
  rw [SA_eq, SB_eq, ps_add]
  refine ps_congr fun s => ?_
  by_cases h : slr s ≠ slc s
  · rw [if_pos h]
    rcases (lanes_of s).1 h with ⟨a, b, -⟩ | ⟨a, b, -⟩ <;> rw [a, b]
  · rw [if_neg h, ((lanes_of s).2 h).1, ((lanes_of s).2 h).2]

/-- masking with the lower halves of some of the slots -/
theorem and_some (x : ℕ) {d : Fin 288 → ℕ} (hd : ∀ s, d s ≤ 1) : x &&& ps (fun s => d s * (2^36 - 1)) = ps fun s => d s * ((x >>> (72 * (s : ℕ))) % 2^36) := by
  have up : ∀ s, d s * (2^36 - 1) < 2^72 := fun s => (Nat.mul_le_mul_right _ (hd s)).trans_lt (by decide)
  have lo : ∀ s : Fin 288, (x >>> (72 * (s : ℕ))) % 2^36 < 2^36 := fun s => Nat.mod_lt _ (by decide)
  have full : ps (fun s => d s * (2^36 - 1)) = (ps fun _ => 2^36 - 1) &&& ps (fun s => d s * (2^36 - 1)) := by
    rw [ps_and (fun _ => by decide) up]
    refine ps_congr fun s => ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd s) with h | h <;> rw [h]
    · rw [zero_mul, Nat.and_zero]
    · rw [one_mul, Nat.and_self]
  have al : x &&& (ps fun _ => 2^36 - 1) = ps fun s => (x >>> (72 * (s : ℕ))) % 2^36 := and_lanes x (by decide) 288
  rw [full, ← Nat.and_assoc, al, ps_and (fun s => (lo s).trans (by decide)) up]
  refine ps_congr fun s => ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hd s) with h | h <;> rw [h]
  · rw [zero_mul, zero_mul, Nat.and_zero]
  · rw [one_mul, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lo s)]

theorem dA_le (s : Fin 288) : dA s ≤ 1 := by unfold dA; split_ifs <;> decide
theorem dB_le (s : Fin 288) : dB s ≤ 1 := by unfold dB; split_ifs <;> decide

theorem sel_lanes : SelLanes := by
  intro X
  have ma : T24.Ang.MA = ps fun s => dA s * (2^36 - 1) := by
    unfold T24.Ang.MA T24.Ang.M36 T24.Ang.ones; rw [om, SA_eq]; exact ps_mul _ _
  have mb : T24.Ang.MB = ps fun s => dB s * (2^36 - 1) := by
    unfold T24.Ang.MB T24.Ang.M36 T24.Ang.ones; rw [om, SB_eq]; exact ps_mul _ _
  unfold T24.Ang.sel
  rw [oa, on, on, or', ma, mb, and_some X dA_le, and_some (X >>> 36) dB_le, ps_add]
  refine ps_congr fun s => ?_
  have e0 : (X >>> (72 * (s : ℕ))) % 2^36 = lan X (2 * s) := by unfold lan; rw [show 72 * (s : ℕ) = 36 * (2 * s) by ring]
  have e1 : (X >>> 36 >>> (72 * (s : ℕ))) % 2^36 = lan X (2 * s + 1) := by
    unfold lan; rw [← Nat.shiftRight_add, show 36 + 72 * (s : ℕ) = 36 * (2 * s + 1) by ring]
  rw [e0, e1]
  by_cases h : slr s ≠ slc s
  · rw [if_pos h]
    rcases (lanes_of s).1 h with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] <;> ring
  · rw [if_neg h, ((lanes_of s).2 h).1, ((lanes_of s).2 h).2]; ring

/-- the slot of a pair -/
def slot (p : Label × Label) : Fin 288 :=
  if (p.1 : ℕ) % 2 = (p.2 : ℕ) % 2 then ⟨12 * p.1 + p.2 / 2, by omega⟩ else ⟨12 * p.2 + p.1 / 2, by omega⟩
/-- the pair of a slot, smaller label first -/
def ends (s : Fin 288) : Label × Label := if slr s < slc s then (slr s, slc s) else (slc s, slr s)
theorem ends_ok : ∀ s : Fin 288, slr s ≠ slc s → (ends s).1 < (ends s).2 ∧ slot (ends s) = s := by decide +kernel
theorem slot_ok : ∀ i j : Label, i < j → slr (slot (i, j)) ≠ slc (slot (i, j)) ∧ ends (slot (i, j)) = (i, j) := by decide +kernel

theorem slot_sum (F : Label → Label → ℝ) (hF : ∀ i j, F i j = F j i) :
    (∑ s : Fin 288, if slr s ≠ slc s then F (slr s) (slc s) else 0) = ∑ p : Label × Label, if p.1 < p.2 then F p.1 p.2 else 0 := by
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' ends slot (fun s h => ?_) (fun p h => ?_) (fun s h => ?_) (fun p h => ?_) fun s h => ?_
  · exact mem_filter.mpr ⟨mem_univ _, (ends_ok s (mem_filter.mp h).2).1⟩
  · exact mem_filter.mpr ⟨mem_univ _, (slot_ok p.1 p.2 (mem_filter.mp h).2).1⟩
  · exact (ends_ok s (mem_filter.mp h).2).2
  · exact (slot_ok p.1 p.2 (mem_filter.mp h).2).2
  · unfold ends; split_ifs
    · rfl
    · exact hF _ _

theorem slot_pairs : SlotPairs := by
  intro F hF
  rw [slot_sum F hF, Fintype.sum_prod_type]
  rfl

theorem small_spec : SmallSpec := by
  intro X c hc h s hs
  have us := used_slots
  unfold UsedSlots at us
  unfold T24.Ang.small at h
  obtain ⟨h1, h2⟩ := both_iff.mp h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  simp only [oa, os, om, on, ol, op] at h1 h2
  rw [us, sel_lanes X] at h1 h2
  have lb (s : Fin 288) : lan X (sln s) < 2^36 := Nat.mod_lt _ (by decide)
  have cc : c <<< 28 = c * 2^28 := Nat.shiftLeft_eq _ _
  rw [cc, ps_mul, ps_shl, ps_add] at h1
  rw [cc, ps_mul, ps_shl, ps_sub (fun s => by
    have := lb s
    by_cases q : slr s ≠ slc s
    · rw [if_pos q, if_pos q]; omega
    · rw [if_neg q, if_neg q]; exact Nat.zero_le _)] at h2
  have b2 : ∀ s : Fin 288, (if slr s ≠ slc s then 1 else 0) * 2^40 < 2^72 := fun s => by split_ifs <;> decide
  have bit (f : Fin 288 → ℕ) (hf : ∀ s, f s < 2^41) (e : ps f &&& ps (fun s => (if slr s ≠ slc s then 1 else 0) * 2^40) = ps fun s => (if slr s ≠ slc s then 1 else 0) * 2^40) :
      2^40 ≤ f s := by
    rw [ps_and (fun s => (hf s).trans (by decide)) b2] at e
    have t := congrArg (fun x => x.testBit (72 * (s : ℕ) + 40)) e
    have l := testBit_pl_at (fin_inj 288) (f := fun s => f s &&& (if slr s ≠ slc s then 1 else 0) * 2^40)
      (fun a => (Nat.and_le_left).trans_lt ((hf a).trans (by decide))) s (show 40 < 72 by decide)
    have r := testBit_pl_at (fin_inj 288) b2 s (show 40 < 72 by decide)
    have t' := (l.symm.trans t).trans r
    simp only [if_pos hs, one_mul] at t'
    rw [Nat.testBit_and, show (2^40 : ℕ).testBit 40 = true by decide, Bool.and_true] at t'
    exact Nat.ge_two_pow_of_testBit t'
  have r1 := bit _ (fun s => by
    have := lb s
    split_ifs <;> omega) h1
  have r2 := bit _ (fun s => by
    have := lb s
    split_ifs <;> omega) h2
  simp only [if_pos hs, one_mul] at r1 r2
  omega
end
end P24.Ang
