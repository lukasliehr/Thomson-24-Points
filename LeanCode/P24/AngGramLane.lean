import P24.AngLane

/-! # Lanes: masks, and the transposition of a row of 24 fields by one multiplication -/
namespace P24.Ang
open P24.Walk
open Finset

/-- a mask with the low `s` bits of every lane -/
theorem and_lanes (x : ℕ) {w s : ℕ} (hs : s ≤ w) (n : ℕ) : (x &&& pl w (Fin.val : Fin n → ℕ) fun _ => 2^s - 1) =
    pl w (Fin.val : Fin n → ℕ) fun i => (x >>> (w * i)) % 2^s := by
  have up : 2^s ≤ 2^w := Nat.pow_le_pow_right (by decide) hs
  have p := Nat.two_pow_pos s
  have h1 (i : Fin n) : (2^s - 1 : ℕ) < 2^w := by omega
  have h2 (i : Fin n) : (x >>> (w * i)) % 2^s < 2^w := (Nat.mod_lt _ p).trans_le up
  apply nat_ext; intro t
  rw [and_bit, testBit_pl (fin_inj n) h1, testBit_pl (fin_inj n) h2]
  have key (a : Fin n) (e : (a : ℕ) = t / w) : ((x >>> (w * a)) % 2^s).testBit (t % w) = true ↔ x.testBit t = true ∧ (2^s - 1 : ℕ).testBit (t % w) = true := by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, e, Nat.div_add_mod, Bool.and_eq_true, and_comm]
  constructor
  · rintro ⟨h, a, e, k⟩; exact ⟨a, e, (key a e).mpr ⟨h, k⟩⟩
  · rintro ⟨a, e, k⟩; exact ⟨((key a e).mp k).1, a, e, ((key a e).mp k).2⟩

theorem rep_mask (w s n : ℕ) (hw : 0 < w) : T24.Ang.rep w n * (2^s - 1) = pl w (Fin.val : Fin n → ℕ) fun _ => 2^s - 1 := by
  rw [rep_pl w n hw, pl_mul]; exact congrArg _ (funext fun _ => one_mul _)

theorem fib_card : ∀ t : Fin 576, (univ.filter fun p : Fin 24 × Fin 24 => (p.1 : ℕ) + 23 * p.2 = (t : ℕ)).card ≤ 2 := by
  intro t
  refine (card_le_card_of_injOn (t := ({(t : ℕ) / 23, (t : ℕ) / 23 - 1} : Finset ℕ)) (fun p => (p.2 : ℕ)) ?_ ?_).trans card_le_two
  · rintro ⟨a, b⟩ h
    have h' := (mem_filter.mp h).2
    simp only [] at h'
    show (b : ℕ) ∈ ({(t : ℕ) / 23, (t : ℕ) / 23 - 1} : Finset ℕ)
    rw [mem_insert, mem_singleton]; omega
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h' e
    have h1 := (mem_filter.mp h).2; have h2 := (mem_filter.mp h').2
    simp only [] at h1 h2 e
    exact Prod.ext (Fin.ext (by show (a : ℕ) = c; omega)) (Fin.ext (by show (b : ℕ) = d; omega))

/-- the fields of a row at distance 36 are moved to the distance 864 -/
theorem transpose {s : ℕ} (hs : s ≤ 18) {f : Fin 24 → ℕ} (hf : ∀ i, f i < 2^s) :
    (pl 36 (Fin.val : Fin 24 → ℕ) f * T24.Ang.JJ) &&& (T24.Ang.rep 864 24 * (2^s - 1)) = pl 864 (Fin.val : Fin 24 → ℕ) f := by
  let q : Fin 576 → ℕ := fun t => ∑ p : Fin 24 × Fin 24, if (⟨p.1 + 23 * p.2, by omega⟩ : Fin 576) = t then f p.1 else 0
  have up : 2^s ≤ 2^18 := Nat.pow_le_pow_right (by decide) hs
  have a : pl 36 (Fin.val : Fin 24 → ℕ) f * T24.Ang.JJ = pl 36 (Fin.val : Fin 576 → ℕ) q := by
    have := pl_fiber 36 (Fin.val : Fin 576 → ℕ) (fun p : Fin 24 × Fin 24 => (⟨p.1 + 23 * p.2, by omega⟩ : Fin 576)) (fun p => f p.1)
    rw [← this]; unfold T24.Ang.JJ; rw [rep_pl 828 24 (by decide)]; unfold pl
    rw [sum_mul_sum, ← sum_product', univ_product_univ]
    refine sum_congr rfl fun p _ => ?_
    show f p.1 * 2^(36 * (p.1 : ℕ)) * (1 * 2^(828 * (p.2 : ℕ))) = f p.1 * 2^(36 * ((p.1 : ℕ) + 23 * p.2))
    rw [show 36 * ((p.1 : ℕ) + 23 * p.2) = 36 * p.1 + 828 * p.2 by ring, pow_add]; ring
  have c (t) : q t < 2^36 := by
    show (∑ p : Fin 24 × Fin 24, if (⟨p.1 + 23 * p.2, by omega⟩ : Fin 576) = t then f p.1 else 0) < 2^36
    rw [← sum_filter]
    have e : (univ.filter fun p : Fin 24 × Fin 24 => (⟨p.1 + 23 * p.2, by omega⟩ : Fin 576) = t) = univ.filter fun p : Fin 24 × Fin 24 => (p.1 : ℕ) + 23 * p.2 = (t : ℕ) :=
      filter_congr fun p _ => by rw [Fin.ext_iff]
    rw [e]
    calc _ ≤ _ := sum_le_card_nsmul _ _ (2^18) fun p _ => ((hf _).le.trans up)
      _ ≤ 2 * 2^18 := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (fib_card t)
      _ < 2^36 := by decide
  have d (m : Fin 24) : q ⟨24 * m, by omega⟩ = f m := by
    show (∑ p : Fin 24 × Fin 24, if (⟨p.1 + 23 * p.2, by omega⟩ : Fin 576) = ⟨24 * m, by omega⟩ then f p.1 else 0) = f m
    rw [sum_eq_single (m, m)]
    · rw [if_pos (Fin.ext (by show (m : ℕ) + 23 * m = 24 * m; omega))]
    · rintro ⟨i, k⟩ - ne
      refine if_neg fun h => ne ?_
      have h := congrArg Fin.val h
      have h : (i : ℕ) + 23 * k = 24 * m := h
      exact Prod.ext (Fin.ext (by show (i : ℕ) = m; omega)) (Fin.ext (by show (k : ℕ) = m; omega))
    · intro h; exact absurd (mem_univ _) h
  rw [rep_mask 864 s 24 (by decide), and_lanes _ (by omega) 24, a]
  refine congrArg _ (funext fun m => ?_)
  have := pl_lane (fin_inj 576) c ⟨24 * m, by omega⟩ (c := s) (by omega)
  rw [Nat.and_two_pow_sub_one_eq_mod, d, show 36 * ((⟨24 * m, by omega⟩ : Fin 576) : ℕ) = 864 * m by show 36 * (24 * (m : ℕ)) = _; ring] at this
  rw [this, Nat.mod_eq_of_lt (hf m)]

/-- lane number of the entry `(i, j)` of a 24 x 24 matrix -/
def ep (p : Fin 24 × Fin 24) : ℕ := 24 * p.1 + p.2
theorem ep_inj : Function.Injective ep := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h : 24 * (a : ℕ) + b = 24 * c + d := h
  exact Prod.ext (Fin.ext (by show (a : ℕ) = c; omega)) (Fin.ext (by show (b : ℕ) = d; omega))
theorem prod_lanes (f g : Fin 24 → ℕ) : pl 36 (Fin.val : Fin 24 → ℕ) f * pl 864 (Fin.val : Fin 24 → ℕ) g = pl 36 ep fun p => g p.1 * f p.2 := by
  unfold pl
  rw [mul_comm, sum_mul_sum, ← sum_product', univ_product_univ]
  refine sum_congr rfl fun p _ => ?_
  show g p.1 * 2^(864 * (p.1 : ℕ)) * (f p.2 * 2^(36 * (p.2 : ℕ))) = g p.1 * f p.2 * 2^(36 * (24 * (p.1 : ℕ) + p.2))
  rw [show 36 * (24 * (p.1 : ℕ) + p.2) = 864 * p.1 + 36 * p.2 by ring, pow_add]; ring
end P24.Ang
