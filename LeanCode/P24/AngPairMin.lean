import P24.AngPairVal

/-! # Pairs that are not edges, fourth part: the packed minima, 288 lanes of 72 bits -/
set_option linter.unusedVariables false
namespace P24.Ang
open T24.Rows Finset
open P24.Walk (pl pl_add pl_mul pl_shl pl_sub pl_and pl_or pl_shr_and)

/-- numbers in the 288 slots -/
def ps (f : Fin 288 → ℕ) : ℕ := pl 72 (Fin.val : Fin 288 → ℕ) f
theorem ps_congr {f g : Fin 288 → ℕ} (h : ∀ s, f s = g s) : ps f = ps g := congrArg _ (funext h)
theorem ps_add (f g : Fin 288 → ℕ) : ps f + ps g = ps fun s => f s + g s := pl_add _ _ _ _
theorem ps_mul (f : Fin 288 → ℕ) (c : ℕ) : ps f * c = ps fun s => f s * c := pl_mul _ _ _ _
theorem ps_shl (f : Fin 288 → ℕ) (c : ℕ) : ps f <<< c = ps fun s => f s * 2^c := by rw [Nat.shiftLeft_eq, ps_mul]
theorem ps_sub {f g : Fin 288 → ℕ} (h : ∀ s, g s ≤ f s) : ps f - ps g = ps fun s => f s - g s := pl_sub _ _ h
theorem ps_and {f g : Fin 288 → ℕ} (hf : ∀ s, f s < 2^72) (hg : ∀ s, g s < 2^72) : ps f &&& ps g = ps fun s => f s &&& g s := pl_and (fin_inj 288) hf hg
theorem ps_or {f g : Fin 288 → ℕ} (hf : ∀ s, f s < 2^72) (hg : ∀ s, g s < 2^72) : ps f ||| ps g = ps fun s => f s ||| g s := pl_or (fin_inj 288) hf hg

theorem NS_eq : T24.Ang.NS = ps fun _ => 1 := by unfold T24.Ang.NS ps; exact rep_pl 72 288 (by decide)
theorem NS_shl (c : ℕ) : T24.Ang.NS <<< c = ps fun _ => 2^c := by rw [NS_eq, ps_shl]; exact ps_congr fun _ => one_mul _
theorem TOP_eq : T24.Ang.TOP = ps fun _ => 2^71 := by unfold T24.Ang.TOP; rw [ol, NS_shl]

/-- the top bits of the lanes shifted to the bottom -/
theorem mk71_eq {t : Fin 288 → ℕ} (h : ∀ s, t s = 0 ∨ t s = 2^71) : T24.Ang.mk71 (ps t) = ps fun s => if t s = 0 then 0 else 2^71 - 1 := by
  have e : ps t = ps (fun s => if t s = 0 then 0 else 1) * 2^71 := by
    rw [ps_mul]; refine ps_congr fun s => ?_
    rcases h s with k | k
    · rw [if_pos k, zero_mul, k]
    · rw [if_neg (by rw [k]; decide), one_mul, k]
  have d : ps t >>> 71 = ps fun s => if t s = 0 then 0 else 1 := by
    rw [e, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel _ (by decide)]
  unfold T24.Ang.mk71
  rw [os, or', d, ps_sub]
  · refine ps_congr fun s => ?_
    rcases h s with k | k
    · rw [if_pos k, if_pos k, k]
    · rw [if_neg (by rw [k]; decide), if_neg (by rw [k]; decide), k]
  · intro s
    rcases h s with k | k
    · rw [if_pos k]; exact Nat.zero_le _
    · rw [if_neg (by rw [k]; decide), k]; decide

theorem and_top {d : ℕ} (h : d < 2^72) : d &&& 2^71 = if d < 2^71 then 0 else 2^71 := by
  rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
  split_ifs with k
  · rw [Nat.div_eq_of_lt k]; rfl
  · rw [show d / 2^71 = 1 by omega]; rfl

/-- the lanewise minimum -/
theorem mn_eq {m v : Fin 288 → ℕ} (hm : ∀ s, m s < 2^71) (hv : ∀ s, v s < 2^71) : T24.Ang.mn (ps fun s => 2^71 + m s) (ps v) = ps fun s => 2^71 + min (m s) (v s) := by
  have b (s) : 2^71 + m s - v s < 2^72 := by have := hm s; omega
  have a : (ps fun s => 2^71 + m s) - ps v = ps fun s => 2^71 + m s - v s := ps_sub fun s => by have := hv s; omega
  have c : (ps fun s => 2^71 + m s - v s) &&& T24.Ang.TOP = ps fun s => if 2^71 + m s - v s < 2^71 then 0 else 2^71 := by
    rw [TOP_eq, ps_and b fun _ => by decide]; exact ps_congr fun s => and_top (b s)
  have d := mk71_eq (t := fun s => if 2^71 + m s - v s < 2^71 then 0 else 2^71) fun s => by split_ifs <;> simp
  have f (s : Fin 288) : (if (if 2^71 + m s - v s < 2^71 then 0 else 2^71) = 0 then 0 else 2^71 - 1) < 2^72 := by split_ifs <;> decide
  unfold T24.Ang.mn
  simp only [os, on]
  rw [a, c, d, ps_and b f, ps_sub]
  · refine ps_congr fun s => ?_
    have h1 := hm s; have h2 := hv s
    by_cases k : 2^71 + m s - v s < 2^71
    · rw [if_pos k, if_pos rfl, Nat.and_zero]; omega
    · rw [if_neg k, if_neg (by decide), Nat.and_two_pow_sub_one_eq_mod]; omega
  · intro s
    exact Nat.and_le_left.trans (by have := hv s; omega)

theorem st0_eq (c a1 a2 a3 a4 a5 a6 : ℕ) (y : ℕ → Fin 288 → ℕ) : T24.Ang.st0 c a1 a2 a3 a4 a5 a6 (ps (y 0)) (ps (y 1)) (ps (y 2)) (ps (y 3)) (ps (y 4)) (ps (y 5)) =
    ps fun s => c + (y 0 s * a1 + y 1 s * a2 + y 2 s * a3 + y 3 s * a4 + y 4 s * a5 + y 5 s * a6) := by
  unfold T24.Ang.st0
  simp only [oa, om]
  rw [NS_eq]
  simp only [ps_mul, ps_add]
  exact ps_congr fun s => by ring

end P24.Ang
