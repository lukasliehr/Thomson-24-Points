import P24.IndAdj
import P24.IndGram

/-! # The packed matrices of a block; the part above the 32 graphs has no effect -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option exponentiation.threshold 30000
namespace P24.Ind
open Finset P24.Walk P24.CaseGeometry
open T24.Ind (sel pack MA MB)

theorem MA_lt : MA < 2^(36*18432) := by decide +kernel
theorem MB_lt : MB < 2^(36*18431) := by decide +kernel
attribute [local irreducible] T24.Ind.rep T24.Ind.NG T24.Ind.MA T24.Ind.MB

theorem and_low {N x u m : ℕ} (hm : m < 2^N) : (x + 2^N * u) &&& m = x &&& m := by
  have e : m = (2^N - 1) &&& m := by rw [Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hm]
  conv_lhs => rw [e, ← Nat.and_assoc, Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_left]
  conv_rhs => rw [e, ← Nat.and_assoc, Nat.and_two_pow_sub_one_eq_mod]
theorem shr_low {N M c x u : ℕ} (h : c + M = N) : (x + 2^N * u) >>> c = x >>> c + 2^M * u := by
  rw [← h, pow_add, mul_assoc, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos c)]
theorem sel_high (X u : ℕ) : sel (X + 2^(36*18432) * u) = sel X := by
  have e (X : ℕ) : sel X = (X &&& MA) + ((X >>> 36) &&& MB) := by unfold sel; rfl
  rw [e, e, and_low MA_lt, shr_low (M := 36*18431) (by norm_num), and_low MB_lt]

/-- the lanes of the packed matrices; zero for graphs without data -/
def pe (V : ℕ → List (Label → ℤ)) (Ds : List ℕ) (k : ℕ) : ℕ := if k / 576 < Ds.length then ent (V (Ds.getD (k/576) 0)) (k % 576) else 0
theorem split_32 (n N : ℕ) (hN : N = 20736*32) (F : ℕ → ℕ) : ∃ u, L 20736 n F = (L 20736 32 fun g => if g < n then F g else 0) + 2^N * u := by
  subst hN; rw [L_ext (show n ≤ 32 + n by omega), L_split]; exact ⟨_, rfl⟩
theorem pack_eq {V : ℕ → List (Label → ℤ)} {f : ℕ → ℕ} (hf : ∀ D, f D = L 36 576 (ent (V D))) (Ds : List ℕ) :
    ∃ u, pack f Ds = L 36 18432 (pe V Ds) + 2^(36*18432) * u := by
  have a : pack f Ds = L 20736 Ds.length fun g => f (Ds.getD g 0) := list_L 20736 f Ds
  obtain ⟨u, h⟩ := split_32 Ds.length (36*18432) (by norm_num) fun g => f (Ds.getD g 0)
  refine ⟨u, a.trans (h.trans (congrArg (fun x => x + 2^(36*18432) * u) ?_))⟩
  rw [show 18432 = 576 * 32 by norm_num, ← L_reg 36 576 32]
  refine L_congr fun g _ => ?_
  have e (j : ℕ) (hj : j < 576) : pe V Ds (576*g+j) = if g < Ds.length then ent (V (Ds.getD g 0)) j else 0 := by
    unfold pe; rw [show (576*g+j)/576 = g by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  rw [L_congr e]
  split_ifs with c
  · exact hf _
  · simp [L]
theorem pe_le {V : ℕ → List (Label → ℤ)} (hV : ∀ D, Short (V D)) (Ds : List ℕ) (k : ℕ) : pe V Ds k ≤ 352321536 := by
  unfold pe; split_ifs
  · exact ent_le (hV _) _
  · omega

/-- the slots of the packed matrices -/
def ye (V : ℕ → List (Label → ℤ)) (Ds : List ℕ) (s : ℕ) : ℕ := mk (s % 288) * pe V Ds (576 * (s / 288) + ps (s % 288))
theorem sel_pack {V : ℕ → List (Label → ℤ)} {f : ℕ → ℕ} (hf : ∀ D, f D = L 36 576 (ent (V D))) (hV : ∀ D, Short (V D)) (Ds : List ℕ) : sel (pack f Ds) = sl (ye V Ds) := by
  obtain ⟨u, h⟩ := pack_eq hf Ds
  rw [h, sel_high, sel_eq fun k _ => (pe_le hV Ds k).trans_lt (by norm_num)]; rfl
theorem vx_ne {k : ℕ} (hk : k < 576) (h : k / 24 ≠ k % 24) : vx (k / 24) ≠ vx (k % 24) := by
  intro e; have : k / 24 % 24 = k % 24 % 24 := congrArg Fin.val e
  omega
theorem ye_lt {V : ℕ → List (Label → ℤ)} (hV : ∀ D, Short (V D)) (Ds : List ℕ) (s : ℕ) : ye V Ds s < 2^28 := by
  obtain ⟨-, -, h1, h2, -, -, h3⟩ := slot_facts (s % 288) (Nat.mod_lt _ (by norm_num))
  unfold ye
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h | h
  · rw [h, zero_mul]; norm_num
  · rw [h, one_mul]; unfold pe
    split_ifs
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h2]; exact ent_lt' (hV _) (vx_ne h2 (h3 h))
    · norm_num
/-- the slots of a graph with data -/
theorem ye_int {V : ℕ → List (Label → ℤ)} (hV : ∀ D, Short (V D)) {Ds : List ℕ} {g t : ℕ} (hg : g < Ds.length) (ht : t < 288) (h : mk t = 1) :
    (ye V Ds (288*g+t) : ℤ) - 2^27 = GS (V (Ds.getD g 0)) (vx (ps t / 24)) (vx (ps t % 24)) := by
  obtain ⟨-, -, -, h2, -, -, -⟩ := slot_facts t ht
  have e : ye V Ds (288*g+t) = ent (V (Ds.getD g 0)) (ps t) := by
    unfold ye pe
    rw [show (288*g+t)/288 = g by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt ht, h, one_mul, show (576*g+ps t)/576 = g by omega, if_pos hg, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
  rw [e, ent_int (hV _)]; ring
/-- the diagonal of a graph with data -/
theorem pe_diag {V : ℕ → List (Label → ℤ)} (hV : ∀ D, Short (V D)) {Ds : List ℕ} {g i : ℕ} (hg : g < Ds.length) (hi : i < 24) :
    (pe V Ds (576*g+25*i) : ℤ) = 2^27 + GS (V (Ds.getD g 0)) (vx i) (vx i) := by
  unfold pe
  rw [show (576*g+25*i)/576 = g by omega, if_pos hg, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), ent_int (hV _), show 25*i/24 = i by omega, show 25*i%24 = i by omega]
end P24.Ind
