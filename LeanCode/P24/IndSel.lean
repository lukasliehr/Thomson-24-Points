import P24.IndSlot

/-! # The slots of the pairs -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option maxRecDepth 20000
namespace P24.Ind
open Finset P24.Walk
open T24.Ind (NG SA SB MA MB MP sel)

/-- the pair of the slot `t` of a graph lies in the lower lane, in the upper lane -/
def sa (t : ℕ) : ℕ := if t / 12 % 2 = 0 then (if t / 24 < t % 12 then 1 else 0) else (if t % 12 ≤ t / 24 then 1 else 0)
def sb (t : ℕ) : ℕ := if t / 12 % 2 = 0 then (if t % 12 < t / 24 then 1 else 0) else (if t / 24 < t % 12 then 1 else 0)
/-- the slot belongs to a pair -/
def mk (t : ℕ) : ℕ := sa t + sb t
/-- the lane of the pair -/
def ps (t : ℕ) : ℕ := 2 * t + (1 - sa t)
/-- the same sum as a loop, for the kernel -/
def Lr (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec 0 (fun k s => s + f k * 2^(w*k)) n
theorem Lr_eq (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : Lr w f n = L w n f := by
  induction n with
  | zero => rfl
  | succ n ih => unfold L at *; rw [sum_range_succ, ← ih]; rfl
theorem SA_eq : SA = L 72 288 sa := by rw [← Lr_eq]; decide +kernel
theorem SB_eq : SB = L 72 288 sb := by rw [← Lr_eq]; decide +kernel
theorem slot_facts : ∀ t < 288, sa t ≤ 1 ∧ sb t ≤ 1 ∧ mk t ≤ 1 ∧ ps t < 576 ∧ (sa t = 1 → ps t = 2 * t ∧ sb t = 0) ∧ (sb t = 1 → ps t = 2 * t + 1 ∧ sa t = 0) ∧ (mk t = 1 → ps t / 24 ≠ ps t % 24) := by
  decide +kernel

theorem NG_eq : NG = L 20736 32 fun _ => 1 := by unfold NG; exact rep_L 20736 32 (by decide)
/-- the same slots in all 32 graphs -/
theorem all32 (f : ℕ → ℕ) : L 72 288 f * NG = sl fun k => f (k % 288) := by
  rw [NG_eq, mul_comm, L_mul]
  have := L_reg 72 288 32 (fun k => f (k % 288))
  unfold sl; rw [show NN = 288 * 32 from rfl, ← this]
  refine L_congr fun g _ => ?_
  rw [one_mul]; exact L_congr fun j hj => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
theorem MA_eq : MA = sl fun k => sa (k % 288) * (2^36 - 1) := by
  have e : MA = SA * (2^36 - 1) * NG := by unfold MA; generalize SA = a; generalize NG = n; rfl
  rw [e, SA_eq, L_mul, all32 fun k => sa k * (2^36 - 1)]
theorem MB_eq : MB = sl fun k => sb (k % 288) * (2^36 - 1) := by
  have e : MB = SB * (2^36 - 1) * NG := by unfold MB; generalize SB = a; generalize NG = n; rfl
  rw [e, SB_eq, L_mul, all32 fun k => sb k * (2^36 - 1)]
theorem MP_eq : MP = sl fun k => mk (k % 288) * (2^71 - 1) := by
  have e : MP = (SA + SB) * (2^71 - 1) * NG := by unfold MP; generalize SA = a; generalize SB = b; generalize NG = n; rfl
  rw [e, SA_eq, SB_eq, L_add, L_mul, all32 fun k => (sa k + sb k) * (2^71 - 1)]; rfl

/-- two lanes of 36 bits form a slot -/
theorem two_lanes (f : ℕ → ℕ) : L 36 18432 f = sl fun k => f (2*k) + 2^36 * f (2*k+1) := by
  have := L_reg 36 2 9216 f
  rw [show 18432 = 2 * 9216 from rfl, ← this]
  exact L_congr fun k _ => by simp [L, sum_range_succ]; ring
/-- the entries of the pairs -/
theorem sel_eq {f : ℕ → ℕ} (hf : ∀ k < 18432, f k < 2^36) :
    sel (L 36 18432 f) = sl fun k => mk (k % 288) * f (576 * (k / 288) + ps (k % 288)) := by
  have e (X : ℕ) : sel X = (X &&& MA) + ((X >>> 36) &&& MB) := by unfold sel; generalize MA = a; generalize MB = b; rfl
  have lt (k) (hk : k < NN) : f (2*k) + 2^36 * f (2*k+1) < 2^72 := by
    have a := hf (2*k) (by unfold NN at hk; omega); have b := hf (2*k+1) (by unfold NN at hk; omega); omega
  have s (k : ℕ) := slot_facts (k % 288) (Nat.mod_lt _ (by norm_num))
  have a1 : (sl (fun k => f (2*k) + 2^36 * f (2*k+1)) &&& MA) = sl fun k => sa (k % 288) * f (2*k) := by
    rw [MA_eq, sl_and lt (fun k _ => by have := (s k).1; omega)]
    refine sl_congr fun k hk => ?_
    have a := hf (2*k) (by unfold NN at hk; omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (s k).1 with h | h
    · rw [h, zero_mul, zero_mul, Nat.and_zero]
    · rw [h, one_mul, one_mul, Nat.and_two_pow_sub_one_eq_mod]; omega
  have a2 : (sl (fun k => f (2*k) + 2^36 * f (2*k+1)) >>> 36 &&& MB) = sl fun k => sb (k % 288) * f (2*k+1) := by
    rw [MB_eq]; unfold sl
    rw [L_shr_and 36 (by norm_num) lt (fun k _ => by have := (s k).2.1; norm_num; omega)]
    refine L_congr fun k hk => ?_
    have a := hf (2*k) (by unfold NN at hk; omega); have b := hf (2*k+1) (by unfold NN at hk; omega)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (s k).2.1 with h | h
    · rw [h, zero_mul, zero_mul, Nat.and_zero]
    · rw [h, one_mul, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]; omega
  rw [e, two_lanes, a1, a2, sl_add]
  refine sl_congr fun k _ => ?_
  obtain ⟨h1, h2, h3, -, h5, h6, -⟩ := s k
  have dm := Nat.div_add_mod k 288
  unfold mk at *
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h' | h'
    · rw [h, h']; simp
    · rw [h, h', (h6 h').1, zero_mul, zero_add, one_mul, zero_add, one_mul]; congr 1; omega
  · rw [h, (h5 h).2, (h5 h).1, one_mul, zero_mul, add_zero, add_zero, one_mul]; congr 1; omega
end P24.Ind
