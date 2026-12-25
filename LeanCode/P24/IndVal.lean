import P24.IndSlot
import P24.IndTab

/-! # The value of a row, and one group of rows -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Ind
open Finset T24.Rows
open T24.Ind (NS TOP M0 mn grp st se s0)

/-- multiplier number `l` of a row, moved by `2^25` -/
def qa (r : Row) (l : ℕ) : ℕ := z (nth 0 r.q l)
/-- the value of a row in the slot `k` -/
def rv (g : ℕ) (r : Row) (y : ℕ → ℕ → ℕ) (x : ℕ → ℕ) (k : ℕ) : ℕ := vr (cI g r) (qa r) y k + if g = 4 ∨ g = 5 then x k * (r.f + 2^50).toNat else 0

structure RowP (g : ℕ) (r : Row) : Prop where
  len : ∃ q0 q1 q2 q3 q4 q5, r.q = [q0, q1, q2, q3, q4, q5]
  q : ∀ x ∈ r.q, -2^25 ≤ x
  f : g < 4 ∨ 0 ≤ r.f + 2^50
  c : 0 ≤ r.c + 2^56 - 2^27 * s r.q + (if g = 6 then r.f + 2^50 else 0)
  lt : cI g r + (if g = 4 ∨ g = 5 then (r.f + 2^50).toNat else 0) + 2^28 * (r.q.foldr (fun x a => z x + a) 0) < 2^62
theorem rowP {g : ℕ} {r : Row} (h : rowOK g r = true) : RowP g r := by
  unfold rowOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨?_, h2, h3, h4, h5⟩
  match hq : r.q, h1 with
  | [q0, q1, q2, q3, q4, q5], _ => exact ⟨q0, q1, q2, q3, q4, q5, rfl⟩

variable {y : ℕ → ℕ → ℕ} {x : ℕ → ℕ}
theorem rv_lt {g : ℕ} {r : Row} (h : RowP g r) (hy : ∀ l < 6, ∀ k < NN, y l k < 2^28) (hx : ∀ k < NN, x k ≤ 1) {k : ℕ} (hk : k < NN) : rv g r y x k < 2^62 := by
  obtain ⟨q0, q1, q2, q3, q4, q5, e⟩ := h.len
  have l := h.lt
  have t (i : ℕ) (hi : i < 6) : y i k * qa r i ≤ 2^28 * qa r i := Nat.mul_le_mul_right _ (hy i hi k hk).le
  have t0 := t 0 (by omega); have t1 := t 1 (by omega); have t2 := t 2 (by omega); have t3 := t 3 (by omega); have t4 := t 4 (by omega); have t5 := t 5 (by omega)
  have s : r.q.foldr (fun x a => z x + a) 0 = qa r 0 + qa r 1 + qa r 2 + qa r 3 + qa r 4 + qa r 5 := by unfold qa; rw [e]; simp [nth]; ring
  rw [s] at l
  have u : (if g = 4 ∨ g = 5 then x k * (r.f + 2^50).toNat else 0) ≤ if g = 4 ∨ g = 5 then (r.f + 2^50).toNat else 0 := by
    split_ifs
    · calc _ ≤ 1 * (r.f + 2^50).toNat := Nat.mul_le_mul_right _ (hx k hk)
        _ = _ := one_mul _
    · exact le_rfl
  unfold rv vr
  generalize (if g = 4 ∨ g = 5 then x k * (r.f + 2^50).toNat else 0) = A at *
  generalize (if g = 4 ∨ g = 5 then (r.f + 2^50).toNat else 0) = B at *
  omega
/-- the value of a row in integers -/
theorem rv_int {g : ℕ} {r : Row} (h : RowP g r) (k : ℕ) : (rv g r y x k : ℤ) = r.c + 2^56 + 6 * 2^52 +
    (if g = 6 then r.f + 2^50 else if g = 4 ∨ g = 5 then x k * (r.f + 2^50) else 0) + 2^25 * ∑ l ∈ range 6, ((y l k : ℤ) - 2^27) +
    ∑ l ∈ range 6, ((y l k : ℤ) - 2^27) * nth 0 r.q l := by
  obtain ⟨q0, q1, q2, q3, q4, q5, e⟩ := h.len
  have hq := h.q
  have hc := h.c
  have c1 : (cI g r : ℤ) = r.c + 2^56 - 2^27 * s r.q + (if g = 6 then r.f + 2^50 else 0) := Int.toNat_of_nonneg hc
  have q (l : ℕ) (hl : l < 6) : (qa r l : ℤ) = nth 0 r.q l + 2^25 := by
    refine Int.toNat_of_nonneg ?_
    have : nth 0 r.q l ∈ r.q := by rw [e]; interval_cases l <;> simp [nth]
    linarith [hq _ this]
  have z0 := q 0 (by omega); have z1 := q 1 (by omega); have z2 := q 2 (by omega); have z3 := q 3 (by omega); have z4 := q 4 (by omega); have z5 := q 5 (by omega)
  have sq : s r.q = nth 0 r.q 0 + nth 0 r.q 1 + nth 0 r.q 2 + nth 0 r.q 3 + nth 0 r.q 4 + nth 0 r.q 5 := by rw [e]; simp [s, nth]; ring
  have f : ((if g = 4 ∨ g = 5 then x k * (r.f + 2^50).toNat else 0 : ℕ) : ℤ) = if g = 4 ∨ g = 5 then x k * (r.f + 2^50) else 0 := by
    split_ifs with hg
    · push_cast; rw [Int.toNat_of_nonneg]; exact h.f.resolve_left (by omega)
    · rfl
  unfold rv vr
  rw [Nat.cast_add, f]
  push_cast
  rw [c1, z0, z1, z2, z3, z4, z5, sq]
  simp only [sum_range_succ, sum_range_zero]
  split_ifs with g1 g2 <;> first | (exfalso; omega) | ring

theorem evS_eq {g : ℕ} (hg : ¬(g = 4 ∨ g = 5)) (hy : ∀ l < 6, ∀ k < NN, y l k < 2^28) (hx : ∀ k < NN, x k ≤ 1) (r0 : Row) (h0 : RowP g r0) :
    ∀ l : List Row, (∀ r ∈ l, RowP g r) → ∃ v : ℕ → ℕ, evS g r0 (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) l = (sl fun k => 2^71 + v k) ∧
      ∀ k < NN, v k < 2^62 ∧ ∀ r, r = r0 ∨ r ∈ l → v k ≤ rv g r y x k := by
  have rve (r : Row) (k : ℕ) : rv g r y x k = vr (cI g r) (qa r) y k := by unfold rv; rw [if_neg hg, add_zero]
  intro l; induction l with
  | nil =>
    intro _
    refine ⟨rv g r0 y x, ?_, fun k hk => ⟨rv_lt h0 hy hx hk, fun r hr => ?_⟩⟩
    · have : evS g r0 (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) [] = s0 (cI g r0 + 2^71) (qa r0 0) (qa r0 1) (qa r0 2) (qa r0 3) (qa r0 4) (qa r0 5) (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) := rfl
      rw [this, lin_eq]; exact sl_congr fun k _ => by rw [rve]; unfold vr; ring
    · rcases hr with rfl | hr
      · exact le_rfl
      · exact absurd hr List.not_mem_nil
  | cons r l ih =>
    intro hl
    obtain ⟨v, e, hv⟩ := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
    have hr := hl r List.mem_cons_self
    refine ⟨fun k => min (v k) (rv g r y x k), ?_, fun k hk => ⟨(min_le_left _ _).trans_lt (hv k hk).1, fun q hq => ?_⟩⟩
    · have : evS g r0 (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) (r :: l) = st (cI g r) (qa r 0) (qa r 1) (qa r 2) (qa r 3) (qa r 4) (qa r 5) (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5))
          (evS g r0 (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) l) := rfl
      rw [this, e, st_mn, lin_eq, mn_eq (fun k hk => (hv k hk).1.trans (by norm_num)) (fun k hk => (rve r k ▸ rv_lt hr hy hx hk).trans (by norm_num))]
      exact sl_congr fun k _ => by simp only [rve]
    · rcases hq with rfl | hq
      · exact (min_le_left _ _).trans ((hv k hk).2 _ (Or.inl rfl))
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans ((hv k hk).2 _ (Or.inr hq))
theorem evE_eq {g : ℕ} (hg : g = 4 ∨ g = 5) (hy : ∀ l < 6, ∀ k < NN, y l k < 2^28) (hx : ∀ k < NN, x k ≤ 1) (r0 : Row) (h0 : RowP g r0) :
    ∀ l : List Row, (∀ r ∈ l, RowP g r) → ∃ v : ℕ → ℕ, evE g r0 (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) (sl x) l = (sl fun k => 2^71 + v k) ∧
      ∀ k < NN, v k < 2^62 ∧ ∀ r, r = r0 ∨ r ∈ l → v k ≤ rv g r y x k := by
  have rve (r : Row) (k : ℕ) : rv g r y x k = vr (cI g r) (qa r) y k + x k * (r.f + 2^50).toNat := by unfold rv; rw [if_pos hg]
  intro l; induction l with
  | nil =>
    intro _
    refine ⟨rv g r0 y x, ?_, fun k hk => ⟨rv_lt h0 hy hx hk, fun r hr => ?_⟩⟩
    · have : evE g r0 (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) (sl x) [] = T24.Ind.e0 (cI g r0 + 2^71) (r0.f + 2^50).toNat (qa r0 0) (qa r0 1) (qa r0 2) (qa r0 3) (qa r0 4) (qa r0 5) (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) (sl x) := rfl
      rw [this, linE_eq]; exact sl_congr fun k _ => by rw [rve]; unfold vr; ring
    · rcases hr with rfl | hr
      · exact le_rfl
      · exact absurd hr List.not_mem_nil
  | cons r l ih =>
    intro hl
    obtain ⟨v, e, hv⟩ := ih fun r hr => hl r (List.mem_cons_of_mem _ hr)
    have hr := hl r List.mem_cons_self
    refine ⟨fun k => min (v k) (rv g r y x k), ?_, fun k hk => ⟨(min_le_left _ _).trans_lt (hv k hk).1, fun q hq => ?_⟩⟩
    · have : evE g r0 (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) (sl x) (r :: l) = se (cI g r) (r.f + 2^50).toNat (qa r 0) (qa r 1) (qa r 2) (qa r 3) (qa r 4) (qa r 5) (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) (sl x)
          (evE g r0 (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) (sl x) l) := rfl
      rw [this, e, se_mn, linE_eq, mn_eq (fun k hk => (hv k hk).1.trans (by norm_num)) (fun k hk => (rve r k ▸ rv_lt hr hy hx hk).trans (by norm_num))]
      exact sl_congr fun k _ => by simp only [rve]
    · rcases hq with rfl | hq
      · exact (min_le_left _ _).trans ((hv k hk).2 _ (Or.inl rfl))
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans ((hv k hk).2 _ (Or.inr hq))

end P24.Ind
