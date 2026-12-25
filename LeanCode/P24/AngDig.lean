import P24.AngLane

/-! # Digits of packed numbers, and the sums over 18 x 18 nodes -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Ang
open P24.Walk (pl pl_lane testBit_pl_at pl_fiber)
open Finset

/-- lane `k` of a packed number -/
def sv (c k : ℕ) : ℕ := (c >>> (64 * k)) % 2^64
theorem sv_lt (c k : ℕ) : sv c k < 2^64 := Nat.mod_lt _ (by decide)
theorem sv_shift (c m k : ℕ) : sv (c >>> (64 * m)) k = sv c (m + k) := by
  unfold sv; rw [← Nat.shiftRight_add, mul_add]
theorem sv_pn {n : ℕ} {f : Fin n → ℕ} (h : ∀ i, f i < 2^64) (i : Fin n) : sv (pn n f) i = f i := by
  have := pl_lane (fin_inj n) h i (le_refl 64)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (h i)] at this
  exact this
theorem dig : ∀ (n c : ℕ), c < 2^(64 * n) → c = pn n fun i => sv c i
  | 0, c, h => by
    have : c = 0 := by simpa using h
    subst this; simp [pn, pl]
  | n+1, c, h => by
    have h' : c >>> (64 * 1) < 2^(64 * n) := by
      rw [Nat.shiftRight_eq_div_pow]
      refine Nat.div_lt_of_lt_mul ?_
      rw [← pow_add]; exact h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have e := dig n _ h'
    rw [pn_succ, pn_congr n (g := fun i => sv (c >>> (64 * 1)) i) (fun i => by rw [sv_shift, Fin.val_succ, add_comm]), ← e]
    show c = (c >>> (64 * 0)) % 2^64 + 2^64 * (c >>> (64 * 1))
    rw [mul_zero, Nat.shiftRight_zero, mul_one, Nat.shiftRight_eq_div_pow]
    exact (Nat.mod_add_div c (2^64)).symm
theorem pn_lt : ∀ (n : ℕ) {f : Fin n → ℕ}, (∀ i, f i < 2^64) → pn n f < 2^(64 * n)
  | 0, f, _ => by simp [pn, pl]
  | n+1, f, h => by
    have a := pn_lt n (f := fun i => f i.succ) fun i => h _
    have b := h 0
    rw [pn_succ, mul_add, mul_one, pow_add, mul_comm (2^(64 * n))]
    generalize pn n (fun i => f i.succ) = z at a
    generalize 2^(64 * n) = y at a
    have : 2^64 * (z + 1) ≤ 2^64 * y := Nat.mul_le_mul_left _ a
    omega
theorem pn_drop (m n : ℕ) {f : Fin (m + n) → ℕ} (h : ∀ i, f i < 2^64) : pn (m + n) f >>> (64 * m) = pn n fun i => f (Fin.natAdd m i) := by
  have a := pn_lt _ h
  have b : pn (m + n) f >>> (64 * m) < 2^(64 * n) := by
    rw [Nat.shiftRight_eq_div_pow]; refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, ← mul_add]; exact a
  rw [dig n _ b]
  refine pn_congr n fun i => ?_
  rw [sv_shift]; exact sv_pn h (Fin.natAdd m i)
theorem pn_inj {n : ℕ} {f g : Fin n → ℕ} (hf : ∀ i, f i < 2^64) (hg : ∀ i, g i < 2^64) (h : pn n f = pn n g) (i : Fin n) : f i = g i := by
  rw [← sv_pn hf i, h, sv_pn hg i]
/-- a mask that changes nothing bounds the lanes -/
theorem mask_lt {n c b : ℕ} (hb : b ≤ 64) (h : c < 2^(64 * n)) (m : c &&& (pn n fun _ => 2^b - 1) = c) (i : Fin n) : sv c i < 2^b := by
  have l (i : Fin n) : (2^b - 1 : ℕ) < 2^64 := by
    have : 2^b ≤ 2^64 := Nat.pow_le_pow_right (by decide) hb
    have := Nat.one_le_two_pow (n := b); omega
  rw [dig n c h, pn_and n (fun i => sv_lt c i) l] at m
  have := pn_inj (fun i => Nat.and_lt_two_pow _ (l i)) (fun i => sv_lt c i) m i
  rw [← this, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos b)

/-- node `(i, j)` of the 18 x 18 nodes lies in lane `18 i + j` -/
def rw' (k : Fin 324) : Fin 18 := ⟨k / 18, by omega⟩
def cl' (k : Fin 324) : Fin 18 := ⟨k % 18, by omega⟩
theorem pn_grid (u v : Fin 18 → ℕ) : pl 1152 (Fin.val : Fin 18 → ℕ) u * pn 18 v = pn 324 fun k => u (rw' k) * v (cl' k) := by
  unfold pn pl
  rw [sum_mul_sum, ← sum_product', univ_product_univ]
  refine sum_nbij' (fun p : Fin 18 × Fin 18 => (⟨18 * p.1 + p.2, by omega⟩ : Fin 324)) (fun k => (rw' k, cl' k)) (by simp) (by simp) ?_ ?_ ?_
  · rintro ⟨a, b⟩ -; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show (18 * (a : ℕ) + b) / 18 = a; omega
    · show (18 * (a : ℕ) + b) % 18 = b; omega
  · intro k _; refine Fin.ext ?_
    show 18 * ((k : ℕ) / 18) + (k : ℕ) % 18 = k; omega
  · rintro ⟨a, b⟩ -
    have h1 : rw' ⟨18 * a + b, by omega⟩ = a := Fin.ext (by show (18 * (a : ℕ) + b) / 18 = a; omega)
    have h2 : cl' ⟨18 * a + b, by omega⟩ = b := Fin.ext (by show (18 * (a : ℕ) + b) % 18 = b; omega)
    show u a * 2^(1152 * (a : ℕ)) * (v b * 2^(64 * (b : ℕ))) = u (rw' ⟨18 * a + b, by omega⟩) * v (cl' ⟨18 * a + b, by omega⟩) * 2^(64 * (18 * (a : ℕ) + b))
    rw [h1, h2, show 64 * (18 * (a : ℕ) + b) = 1152 * a + 64 * b by ring, pow_add]; ring

/-- at most two pairs share a lane -/
theorem two_pairs (t : ℕ) : (univ.filter fun p : Fin 18 × Fin 18 => (p.1 : ℕ) + 17 * p.2 = t).card ≤ 2 := by
  refine (card_le_card_of_injOn (t := ({t / 17, t / 17 - 1} : Finset ℕ)) (fun p => (p.2 : ℕ)) ?_ ?_).trans card_le_two
  · rintro ⟨a, b⟩ h
    have h' := (mem_filter.mp h).2
    simp only [] at h'
    show (b : ℕ) ∈ ({t / 17, t / 17 - 1} : Finset ℕ)
    rw [mem_insert, mem_singleton]; omega
  · rintro ⟨a, b⟩ h ⟨c, d⟩ h' e
    have h1 := (mem_filter.mp h).2; have h2 := (mem_filter.mp h').2
    simp only [] at h1 h2 e
    exact Prod.ext (Fin.ext (by show (a : ℕ) = c; omega)) (Fin.ext (by show (b : ℕ) = d; omega))

/-- spreading 18 lanes to the distance 18 -/
theorem spread {u : Fin 18 → ℕ} (h : ∀ i, u i < 2^62) :
    (pn 18 u * pl 1088 (Fin.val : Fin 18 → ℕ) fun _ => 1) &&& (pl 1152 (Fin.val : Fin 18 → ℕ) fun _ => 2^64 - 1) = pl 1152 (Fin.val : Fin 18 → ℕ) u := by
  let q : Fin 324 → ℕ := fun t => ∑ p : Fin 18 × Fin 18, if (⟨p.1 + 17 * p.2, by omega⟩ : Fin 324) = t then u p.1 else 0
  have a : (pn 18 u * pl 1088 (Fin.val : Fin 18 → ℕ) fun _ => 1) = pn 324 q := by
    have := pl_fiber 64 (Fin.val : Fin 324 → ℕ) (fun p : Fin 18 × Fin 18 => (⟨p.1 + 17 * p.2, by omega⟩ : Fin 324)) (fun p => u p.1)
    unfold pn; rw [← this]; unfold pl
    rw [sum_mul_sum, ← sum_product', univ_product_univ]
    refine sum_congr rfl fun p _ => ?_
    show u p.1 * 2^(64 * (p.1 : ℕ)) * (1 * 2^(1088 * (p.2 : ℕ))) = u p.1 * 2^(64 * ((p.1 : ℕ) + 17 * p.2))
    rw [show 64 * ((p.1 : ℕ) + 17 * p.2) = 64 * p.1 + 1088 * p.2 by ring, pow_add]; ring
  have b (v : Fin 18 → ℕ) : pl 1152 (Fin.val : Fin 18 → ℕ) v = pn 324 fun k => if (k : ℕ) % 18 = 0 then v (rw' k) else 0 := by
    have e : pn 18 (fun j => if (j : ℕ) = 0 then 1 else 0) = 1 := by
      unfold pn pl; rw [Fin.sum_univ_succ]; simp
    have := pn_grid v fun j => if (j : ℕ) = 0 then 1 else 0
    rw [e, mul_one] at this
    rw [this]; refine pn_congr _ fun k => ?_
    show v (rw' k) * (if (k : ℕ) % 18 = 0 then 1 else 0) = _
    split_ifs <;> simp
  have c (t) : q t < 2^64 := by
    show (∑ p : Fin 18 × Fin 18, if (⟨p.1 + 17 * p.2, by omega⟩ : Fin 324) = t then u p.1 else 0) < 2^64
    rw [← sum_filter]
    have e : (univ.filter fun p : Fin 18 × Fin 18 => (⟨p.1 + 17 * p.2, by omega⟩ : Fin 324) = t) = univ.filter fun p : Fin 18 × Fin 18 => (p.1 : ℕ) + 17 * p.2 = t :=
      filter_congr fun p _ => by rw [Fin.ext_iff]
    rw [e]
    calc _ ≤ _ := sum_le_card_nsmul _ _ (2^62) fun p _ => (h _).le
      _ ≤ 2 * 2^62 := by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (two_pairs t)
      _ < 2^64 := by decide
  rw [a, b, b, pn_and _ c (fun k => by split_ifs <;> decide)]
  refine pn_congr _ fun k => ?_
  by_cases hk : (k : ℕ) % 18 = 0
  · rw [if_pos hk, if_pos hk, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (c k)]
    show (∑ p : Fin 18 × Fin 18, if (⟨p.1 + 17 * p.2, by omega⟩ : Fin 324) = k then u p.1 else 0) = u (rw' k)
    rw [sum_eq_single (rw' k, rw' k)]
    · refine if_pos (Fin.ext ?_)
      show (k : ℕ) / 18 + 17 * ((k : ℕ) / 18) = k; omega
    · rintro ⟨x, y⟩ - ne
      refine if_neg fun e => ne ?_
      have e' : (x : ℕ) + 17 * y = k := congrArg Fin.val e
      exact Prod.ext (Fin.ext (by show (x : ℕ) = (k : ℕ) / 18; omega)) (Fin.ext (by show (y : ℕ) = (k : ℕ) / 18; omega))
    · intro h; exact absurd (mem_univ _) h
  · rw [if_neg hk, if_neg hk, Nat.and_zero]
end P24.Ang
