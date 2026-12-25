import P24.AngPairStm
import P24.AngPairAdj
import P24.AngPairMins
import P24.AngPairMark

/-! # Pairs that are not edges: the marks of the slots, and the parts of the check of a certificate -/
set_option linter.unusedVariables false
namespace P24.Ang
open Finset
open P24.Walk (pl pl_mod testBit_pl_at or_bit)
open T24.Ang (Root)

theorem and_NS (x : ℕ) : x &&& T24.Ang.NS = ps fun s => if x.testBit (72 * (s : ℕ)) = true then 1 else 0 := by
  have h := and_lanes x (show 1 ≤ 72 by decide) 288
  have e : T24.Ang.NS = pl 72 (Fin.val : Fin 288 → ℕ) fun _ => 2^1 - 1 := NS_eq
  rw [e, h]
  exact ps_congr fun s => bit_if _ _
/-- at least two -/
def b2 (c : ℕ) : ℕ := if 2 ≤ c then 1 else 0
theorem bits_low {c : Fin 288 → ℕ} (hc : ∀ s, c s < 32) : ps c &&& T24.Ang.NS = ps fun s => c s % 2 := by
  rw [and_NS]
  refine ps_congr fun s => ?_
  have := testBit_pl_at (fin_inj 288) (fun a => (hc a).trans (by decide : 32 < 2^72)) s (show 0 < 72 by decide)
  rw [show (ps c).testBit (72 * (s : ℕ)) = (c s).testBit 0 from this, Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one (c s) with h | h <;> simp [h]
theorem bits_high {c : Fin 288 → ℕ} (hc : ∀ s, c s < 32) :
    (ps c >>> 1 ||| ps c >>> 2 ||| ps c >>> 3 ||| ps c >>> 4) &&& T24.Ang.NS = ps fun s => b2 (c s) := by
  rw [and_NS]
  refine ps_congr fun s => ?_
  have t (r : ℕ) (hr : r < 72) : (ps c >>> r).testBit (72 * (s : ℕ)) = (c s).testBit r := by
    rw [Nat.testBit_shiftRight, add_comm]
    exact testBit_pl_at (fin_inj 288) (fun a => (hc a).trans (by decide : 32 < 2^72)) s hr
  have key : ∀ n < 32, ((n.testBit 1 || n.testBit 2 || n.testBit 3 || n.testBit 4) = true ↔ 2 ≤ n) := by decide
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, t 1 (by decide), t 2 (by decide), t 3 (by decide), t 4 (by decide)]
  unfold b2
  by_cases h : 2 ≤ c s
  · rw [if_pos h, if_pos ((key _ (hc s)).mpr h)]
  · rw [if_neg h, if_neg fun q => h ((key _ (hc s)).mp q)]

/-- the marks from the number of common neighbours: none, at least one, at least two, not an even number from two on -/
def mkz (c : ℕ) : ℕ := if c = 0 then 1 else 0
def mku (c : ℕ) : ℕ := if c = 0 then 0 else 1
def mkw (c : ℕ) : ℕ := if 2 ≤ c ∧ c % 2 = 0 then 0 else 1
theorem marks_num : ∀ n < 32, (n % 2 ||| b2 n) = mku n ∧ 1 - mku n = mkz n ∧ (n % 2 &&& b2 n) ≤ b2 n ∧ (b2 n - (n % 2 &&& b2 n)) ≤ 1 ∧ 1 - (b2 n - (n % 2 &&& b2 n)) = mkw n ∧
    mku n ≤ 1 ∧ b2 n ≤ 1 ∧ mkz n ≤ 1 ∧ mkw n ≤ 1 ∧ (n % 2 &&& b2 n) ≤ 1 := by decide

theorem marks_eq {c : Fin 288 → ℕ} (hc : ∀ s, c s < 32) {b0 b1 : ℕ} (h0 : b0 = ps fun s => c s % 2) (h1 : b1 = ps fun s => b2 (c s)) :
    b0 ||| b1 = ps (fun s => mku (c s)) ∧ T24.Ang.NS - (b0 ||| b1) = ps (fun s => mkz (c s)) ∧ T24.Ang.NS - (b1 - (b0 &&& b1)) = ps fun s => mkw (c s) := by
  have k (s) := marks_num (c s) (hc s)
  have l0 (s) : c s % 2 < 2^72 := (Nat.mod_lt _ (by decide)).trans (by decide)
  have l1 (s) : b2 (c s) < 2^72 := (k s).2.2.2.2.2.2.1.trans_lt (by decide)
  have o : b0 ||| b1 = ps fun s => mku (c s) := by
    rw [h0, h1, ps_or l0 l1]; exact ps_congr fun s => (k s).1
  refine ⟨o, ?_, ?_⟩
  · rw [o, NS_eq, ps_sub fun s => (k s).2.2.2.2.2.1]; exact ps_congr fun s => (k s).2.1
  · rw [h0, h1, ps_and l0 l1, ps_sub fun s => (k s).2.2.1, NS_eq, ps_sub fun s => (k s).2.2.2.1]
    exact ps_congr fun s => (k s).2.2.2.2.1


theorem omd (a b : ℕ) : Nat.mod a b = a % b := rfl
/-- the parts of the check -/
theorem leaf_parts {R : Root} {X Y : ℕ → ℕ} {LO HI P C E : ℕ} {rs : List ℕ}
    (h : T24.Ang.leaf2 R (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) (Y 5) LO HI P C E rs = true) :
    (T24.Ang.small (Y 0) 36 = true ∧ T24.Ang.small (Y 1) 16 = true ∧ T24.Ang.small (Y 2) 10 = true ∧ T24.Ang.small (Y 3) 7 = true ∧ T24.Ang.small (Y 4) 4 = true ∧
      T24.Ang.small (Y 5) 1 = true) ∧
    ∃ b0 b1, b0 = C &&& T24.Ang.NS ∧ b1 = (C >>> 1 ||| C >>> 2 ||| C >>> 3 ||| C >>> 4) &&& T24.Ang.NS ∧
      T24.Ang.leaf3 (Y 0) (Y 1) (Y 2) (Y 3) (Y 4) (Y 5)
        (((X 0 &&& T24.Ang.DG) + (X 1 &&& T24.Ang.DG) + (X 2 &&& T24.Ang.DG) + (X 3 &&& T24.Ang.DG) + (X 4 &&& T24.Ang.DG) + (X 5 &&& T24.Ang.DG)) % T24.Ang.ones 900) P R.fix
        (T24.Ang.NS - (b0 ||| b1)) (b0 ||| b1) b1 (T24.Ang.NS - (b1 - (b0 &&& b1))) (T24.Ang.sel (T24.Ang.pairsL R.hi10)) (T24.Ang.sel (T24.Ang.raised R.F LO HI rs))
        (T24.Ang.sel (T24.Ang.pairsL R.lo10)) ((T24.Ang.SA + T24.Ang.SB - E) * T24.Ang.G72) = true := by
  obtain ⟨h1, h2⟩ := both_iff.mp h
  obtain ⟨h3, h4⟩ := both_iff.mp h1
  obtain ⟨s1, s2⟩ := both_iff.mp h3
  obtain ⟨s3, h5⟩ := both_iff.mp h4
  obtain ⟨s4, h6⟩ := both_iff.mp h5
  obtain ⟨s5, s6⟩ := both_iff.mp h6
  have h7 := (both_iff.mp h2).2
  simp only [oa, os, om, on, oo, or', omd] at h7
  refine ⟨⟨s1, s2, s3, s4, s5, s6⟩, C &&& T24.Ang.NS, (C >>> 1 ||| C >>> 2 ||| C >>> 3 ||| C >>> 4) &&& T24.Ang.NS, rfl, rfl, ?_⟩
  exact h7

/-- the final inequality -/
theorem final_spec {S1 S2 t L W fix : ℕ} (h : T24.Ang.final S1 S2 t L W fix = true) :
    S2 * 33554432 + t * 16777222 + L * 27633741218862 + fix + 165832503571794711562 ≤ S1 + W * 4194304 + 41505189009253466112 := by
  have h := Nat.le_of_ble_eq_true h
  simp only [oa, om] at h
  exact h

theorem ps_modeq (f : Fin 288 → ℕ) : ps f ≡ ∑ s, f s [MOD (2^72 - 1)] := by
  have one : 2^72 ≡ 1 [MOD (2^72 - 1)] := by
    have : 1 ≤ 2^72 := Nat.one_le_two_pow
    exact ((Nat.modEq_iff_dvd' this).mpr (dvd_refl _)).symm
  unfold ps pl
  refine Nat.ModEq.sum fun a _ => ?_
  have := (one.pow (a : ℕ)).mul_left (f a)
  rwa [one_pow, mul_one, ← pow_mul] at this
theorem G72_eq : T24.Ang.G72 = 2^72 - 1 := rfl
theorem ps_mod_le (f : Fin 288 → ℕ) : ps f % T24.Ang.G72 ≤ ∑ s, f s := by
  have h := ps_modeq f
  unfold Nat.ModEq at h
  rw [G72_eq, h]
  exact Nat.mod_le _ _
theorem ps_mod_eq {f : Fin 288 → ℕ} (h : ∑ s, f s < 2^72 - 1) : ps f % T24.Ang.G72 = ∑ s, f s := by
  rw [G72_eq]; exact pl_mod 72 _ f h

/-- masking with the slots of the pairs that are not edges -/
theorem and_full {f n : Fin 288 → ℕ} (hf : ∀ s, f s < 2^72) (hn : ∀ s, n s ≤ 1) : ps f &&& ps (fun s => n s * (2^72 - 1)) = ps fun s => n s * f s := by
  rw [ps_and hf fun s => (Nat.mul_le_mul_right _ (hn s)).trans_lt (by decide)]
  refine ps_congr fun s => ?_
  have := hn s
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h
  · rw [h, zero_mul, zero_mul, Nat.and_zero]
  · rw [h, one_mul, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hf s)]
end P24.Ang
