import P24.IndVal

/-! # The minima over the rows of a table -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Ind
open Finset T24.Rows
open T24.Ind (NS TOP M0 mn grp st se s0)
variable {y : ℕ → ℕ → ℕ} {x : ℕ → ℕ}
/-- the group `g` of the table `ps` -/
def tg (ps : List Piece) (g : ℕ) (Y1 Y2 Y3 Y4 Y5 Y6 E : ℕ) : ℕ :=
  if g = 4 ∨ g = 5 then evE' g Y1 Y2 Y3 Y4 Y5 Y6 E (rows g ps) else evS' g Y1 Y2 Y3 Y4 Y5 Y6 (rows g ps)
theorem tg_eq {ps : List Piece} (T : Tab ps) (hy : ∀ l < 6, ∀ k < NN, y l k < 2^28) (hx : ∀ k < NN, x k ≤ 1) (g : ℕ) (hg : g < 7) :
    ∃ v : ℕ → ℕ, tg ps g (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) (sl x) = (sl fun k => 2^71 + v k) ∧
      ∀ k < NN, v k < 2^62 ∧ ∀ r ∈ rows g ps, v k ≤ rv g r y x k := by
  have o : ∀ r ∈ rows g ps, RowP g r := fun r hr => rowP (List.all_eq_true.mp (List.all_eq_true.mp T.ok g (List.mem_range.mpr hg)) r hr)
  have n := List.all_eq_true.mp (Bool.and_eq_true_iff.mp T.ne).1 g (List.mem_range.mpr hg)
  unfold tg
  match h : rows g ps with
  | [] => rw [h] at n; exact absurd n (by simp)
  | r0 :: l =>
    rw [h] at o
    have h0 := o r0 List.mem_cons_self
    have hl : ∀ r ∈ l.reverse, RowP g r := fun r hr => o r (List.mem_cons_of_mem _ (List.mem_reverse.mp hr))
    have k {v : ℕ → ℕ} (hv : ∀ k < NN, v k < 2^62 ∧ ∀ r, r = r0 ∨ r ∈ l.reverse → v k ≤ rv g r y x k) :
        ∀ k < NN, v k < 2^62 ∧ ∀ r ∈ r0 :: l, v k ≤ rv g r y x k := fun k hk => ⟨(hv k hk).1, fun r hr => (hv k hk).2 r ((List.mem_cons.mp hr).imp_right List.mem_reverse.mpr)⟩
    split_ifs with hg'
    · obtain ⟨v, e, hv⟩ := evE_eq hg' hy hx r0 h0 l.reverse hl; exact ⟨v, e, k hv⟩
    · obtain ⟨v, e, hv⟩ := evS_eq hg' hy hx r0 h0 l.reverse hl; exact ⟨v, e, k hv⟩

/-- the program with a table as an argument -/
def minsG (ps : List Piece) (Y1 Y2 Y3 Y4 Y5 Y6 z b0 b1 E : ℕ) : ℕ :=
  grp (grp (grp (grp (grp (grp (grp M0 (tg ps 0 Y1 Y2 Y3 Y4 Y5 Y6 E) (Nat.add (Nat.add b0 b1) E)) (tg ps 1 Y1 Y2 Y3 Y4 Y5 Y6 E) (Nat.add b1 E)) (tg ps 2 Y1 Y2 Y3 Y4 Y5 Y6 E) E)
    (tg ps 3 Y1 Y2 Y3 Y4 Y5 Y6 E) (Nat.add z E)) (tg ps 4 Y1 Y2 Y3 Y4 Y5 Y6 E) z) (tg ps 5 Y1 Y2 Y3 Y4 Y5 Y6 E) (Nat.add z b0)) (tg ps 6 Y1 Y2 Y3 Y4 Y5 Y6 E) (Nat.sub NS E)
theorem tgS (ps : List Piece) {g : ℕ} (h : ¬(g = 4 ∨ g = 5)) (Y1 Y2 Y3 Y4 Y5 Y6 E : ℕ) : tg ps g Y1 Y2 Y3 Y4 Y5 Y6 E = evS' g Y1 Y2 Y3 Y4 Y5 Y6 (rows g ps) := if_neg h
theorem tgE (ps : List Piece) {g : ℕ} (h : g = 4 ∨ g = 5) (Y1 Y2 Y3 Y4 Y5 Y6 E : ℕ) : tg ps g Y1 Y2 Y3 Y4 Y5 Y6 E = evE' g Y1 Y2 Y3 Y4 Y5 Y6 E (rows g ps) := if_pos h
theorem mins1_eq (Y1 Y2 Y3 Y4 Y5 Y6 z b0 b1 E : ℕ) : T24.Ind.mins1 Y1 Y2 Y3 Y4 Y5 Y6 z b0 b1 E = minsG pieces1 Y1 Y2 Y3 Y4 Y5 Y6 z b0 b1 E := by
  unfold T24.Ind.mins1 minsG
  rw [tgS pieces1 (g := 0) (by decide), tgS pieces1 (g := 1) (by decide), tgS pieces1 (g := 2) (by decide), tgS pieces1 (g := 3) (by decide), tgE pieces1 (g := 4) (by decide), tgE pieces1 (g := 5) (by decide), tgS pieces1 (g := 6) (by decide)]
  rw [t10_rows, t11_rows, t12_rows, t13_rows, t14_rows, t15_rows, t16_rows]
theorem mins2_eq (Y1 Y2 Y3 Y4 Y5 Y6 z b0 b1 E : ℕ) : T24.Ind.mins2 Y1 Y2 Y3 Y4 Y5 Y6 z b0 b1 E = minsG pieces2 Y1 Y2 Y3 Y4 Y5 Y6 z b0 b1 E := by
  unfold T24.Ind.mins2 minsG
  rw [tgS pieces2 (g := 0) (by decide), tgS pieces2 (g := 1) (by decide), tgS pieces2 (g := 2) (by decide), tgS pieces2 (g := 3) (by decide), tgE pieces2 (g := 4) (by decide), tgE pieces2 (g := 5) (by decide), tgS pieces2 (g := 6) (by decide)]
  rw [t20_rows, t21_rows, t22_rows, t23_rows, t24_rows, t25_rows, t26_rows]

/-- positive when the group `g` is left out -/
def inh (z b0 b1 x : ℕ) (g : ℕ) : ℕ := match g with
  | 0 => b0 + b1 + x
  | 1 => b1 + x
  | 2 => x
  | 3 => z + x
  | 4 => z
  | 5 => z + b0
  | _ => 1 - x

theorem mins_lanes {ps : List Piece} (T : Tab ps) {z b0 b1 : ℕ → ℕ} (hy : ∀ l < 6, ∀ k < NN, y l k < 2^28) (hx : ∀ k < NN, x k ≤ 1)
    (hz : ∀ k < NN, z k ≤ 1) (h0 : ∀ k < NN, b0 k ≤ 1) (h1 : ∀ k < NN, b1 k ≤ 1) :
    ∃ m : ℕ → ℕ, minsG ps (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) (sl z) (sl b0) (sl b1) (sl x) = (sl fun k => 2^71 + m k) ∧
      ∀ k < NN, m k ≤ 2^62 ∧ ∀ g < 7, inh (z k) (b0 k) (b1 k) (x k) g = 0 → ∀ r ∈ rows g ps, m k ≤ rv g r y x k := by
  have H := tg_eq T hy hx
  choose! V hV using H
  have e (g : ℕ) (hg : g < 7) := (hV g hg).1
  have b (g : ℕ) (hg : g < 7) (k) (hk : k < NN) := ((hV g hg).2 k hk).1
  have c (g : ℕ) (hg : g < 7) (k) (hk : k < NN) := ((hV g hg).2 k hk).2
  let m0 : ℕ → ℕ := fun k => min (2^62) (V 0 k + (b0 k + b1 k + x k) * 2^62)
  let m1 : ℕ → ℕ := fun k => min (m0 k) (V 1 k + (b1 k + x k) * 2^62)
  let m2 : ℕ → ℕ := fun k => min (m1 k) (V 2 k + x k * 2^62)
  let m3 : ℕ → ℕ := fun k => min (m2 k) (V 3 k + (z k + x k) * 2^62)
  let m4 : ℕ → ℕ := fun k => min (m3 k) (V 4 k + z k * 2^62)
  let m5 : ℕ → ℕ := fun k => min (m4 k) (V 5 k + (z k + b0 k) * 2^62)
  let m6 : ℕ → ℕ := fun k => min (m5 k) (V 6 k + (1 - x k) * 2^62)
  have l0 (k) : m0 k ≤ 2^62 := min_le_left _ _
  have l1 (k) : m1 k ≤ m0 k := min_le_left _ _
  have l2 (k) : m2 k ≤ m1 k := min_le_left _ _
  have l3 (k) : m3 k ≤ m2 k := min_le_left _ _
  have l4 (k) : m4 k ≤ m3 k := min_le_left _ _
  have l5 (k) : m5 k ≤ m4 k := min_le_left _ _
  have l6 (k) : m6 k ≤ m5 k := min_le_left _ _
  refine ⟨m6, ?_, fun k hk => ⟨(l6 k).trans ((l5 k).trans ((l4 k).trans ((l3 k).trans ((l2 k).trans ((l1 k).trans (l0 k)))))), fun g hg hi r hr => ?_⟩⟩
  · unfold minsG
    simp only [oa, os]
    rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega), M0_eq, NS_eq]
    rw [sl_sub hx, sl_add, sl_add, sl_add, sl_add, sl_add]
    rw [grp_eq (m := fun _ => 2^62) (fun _ _ => le_rfl) (b 0 (by omega)) (fun k hk => by have := h0 k hk; have := h1 k hk; have := hx k hk; omega)]
    rw [grp_eq (m := m0) (fun k _ => l0 k) (b 1 (by omega)) (fun k hk => by have := h1 k hk; have := hx k hk; omega)]
    rw [grp_eq (m := m1) (fun k _ => (l1 k).trans (l0 k)) (b 2 (by omega)) (fun k hk => by have := hx k hk; omega)]
    rw [grp_eq (m := m2) (fun k _ => (l2 k).trans ((l1 k).trans (l0 k))) (b 3 (by omega)) (fun k hk => by have := hz k hk; have := hx k hk; omega)]
    rw [grp_eq (m := m3) (fun k _ => (l3 k).trans ((l2 k).trans ((l1 k).trans (l0 k)))) (b 4 (by omega)) (fun k hk => by have := hz k hk; omega)]
    rw [grp_eq (m := m4) (fun k _ => (l4 k).trans ((l3 k).trans ((l2 k).trans ((l1 k).trans (l0 k))))) (b 5 (by omega)) (fun k hk => by have := hz k hk; have := h0 k hk; omega)]
    rw [grp_eq (m := m5) (fun k _ => (l5 k).trans ((l4 k).trans ((l3 k).trans ((l2 k).trans ((l1 k).trans (l0 k)))))) (b 6 (by omega)) (fun k hk => by omega)]
  · have q := c g hg k hk r hr
    refine le_trans ?_ q
    interval_cases g <;> simp only [inh] at hi
    · exact ((l6 k).trans ((l5 k).trans ((l4 k).trans ((l3 k).trans ((l2 k).trans (l1 k)))))).trans ((min_le_right _ _).trans (by rw [hi, zero_mul, add_zero]))
    · exact ((l6 k).trans ((l5 k).trans ((l4 k).trans ((l3 k).trans (l2 k))))).trans ((min_le_right _ _).trans (by rw [hi, zero_mul, add_zero]))
    · exact ((l6 k).trans ((l5 k).trans ((l4 k).trans (l3 k)))).trans ((min_le_right _ _).trans (by rw [hi, zero_mul, add_zero]))
    · exact ((l6 k).trans ((l5 k).trans (l4 k))).trans ((min_le_right _ _).trans (by rw [hi, zero_mul, add_zero]))
    · exact ((l6 k).trans (l5 k)).trans ((min_le_right _ _).trans (by rw [hi, zero_mul, add_zero]))
    · exact (l6 k).trans ((min_le_right _ _).trans (by rw [hi, zero_mul, add_zero]))
    · exact (min_le_right _ _).trans (by rw [hi, zero_mul, add_zero])

/-! ### From rows to pieces -/
theorem fit_mem : ∀ (ps : List Piece) (R : List Row), fitRows R ps = true → ∀ p ∈ ps, ∀ h < 7, ∃ r ∈ R, isRow r p h = true
  | [], _, _, p, hp, _, _ => absurd hp List.not_mem_nil
  | p :: ps, R, H, q, hq, h, hh => by
    match R, H with
    | r0 :: r1 :: r2 :: r3 :: r4 :: r5 :: r6 :: l, H =>
      unfold fitRows at H
      simp only [Bool.and_eq_true] at H
      obtain ⟨⟨⟨⟨⟨⟨⟨a0, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, H⟩ := H
      rcases List.mem_cons.mp hq with rfl | hq
      · interval_cases h
        · exact ⟨r0, by simp, a0⟩
        · exact ⟨r1, by simp, a1⟩
        · exact ⟨r2, by simp, a2⟩
        · exact ⟨r3, by simp, a3⟩
        · exact ⟨r4, by simp, a4⟩
        · exact ⟨r5, by simp, a5⟩
        · exact ⟨r6, by simp, a6⟩
      · obtain ⟨r, hr, k⟩ := fit_mem ps _ H q hq h hh
        refine ⟨r, ?_, k⟩
        rcases List.mem_cons.mp hr with rfl | hr
        · simp
        · simp [hr]

/-- **The minima.**  In every slot the minimum, without its offsets, is at most every coefficient of every piece of the groups in use. -/
theorem mins_eq {ps : List Piece} (T : Tab ps) {z b0 b1 : ℕ → ℕ} (hy : ∀ l < 6, ∀ k < NN, y l k < 2^28) (hx : ∀ k < NN, x k ≤ 1)
    (hz : ∀ k < NN, z k ≤ 1) (h0 : ∀ k < NN, b0 k ≤ 1) (h1 : ∀ k < NN, b1 k ≤ 1) :
    ∃ m : ℕ → ℕ, minsG ps (sl (y 0)) (sl (y 1)) (sl (y 2)) (sl (y 3)) (sl (y 4)) (sl (y 5)) (sl z) (sl b0) (sl b1) (sl x) = (sl fun k => 2^71 + m k) ∧
      ∀ k < NN, m k ≤ 2^62 ∧ ∀ p ∈ ps, inh (z k) (b0 k) (b1 k) (x k) p.g = 0 → ∀ h < 7,
        (m k : ℤ) - 2^56 - 6 * 2^52 - 2^50 * x k - 2^25 * ∑ l ∈ range 6, ((y l k : ℤ) - 2^27) ≤
          ((nth 0 p.c h : ℕ) : ℤ) + x k * fr h p.a p.b + ∑ l ∈ range 6, ((y l k : ℤ) - 2^27) * qr (l+1) h p.a p.b := by
  obtain ⟨m, e, hm⟩ := mins_lanes T hy hx hz h0 h1
  refine ⟨m, e, fun k hk => ⟨(hm k hk).1, fun p hp hi h hh => ?_⟩⟩
  have g7 : p.g < 7 := Nat.blt_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp T.ne).2 p hp)
  have g7' := List.mem_range.mpr g7
  obtain ⟨r, hr, k1⟩ := fit_mem _ _ (List.all_eq_true.mp T.fits p.g g7') p (List.mem_filter.mpr ⟨hp, by simp⟩) h hh
  have rp : RowP p.g r := rowP (List.all_eq_true.mp (List.all_eq_true.mp T.ok p.g g7') r hr)
  have k2 := (hm k hk).2 p.g g7 hi r hr
  have k3 : (m k : ℤ) ≤ rv p.g r y x k := by exact_mod_cast k2
  rw [rv_int rp] at k3
  unfold isRow at k1
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k1
  obtain ⟨⟨c1, c2⟩, c3⟩ := k1
  have hf : (if p.g = 6 then r.f + 2^50 else if p.g = 4 ∨ p.g = 5 then (x k : ℤ) * (r.f + 2^50) else 0) = x k * r.f + 2^50 * x k := by
    have x1 := hx k hk
    generalize p.g = g at *
    interval_cases g <;> simp only [inh] at hi
    · rw [show x k = 0 by omega]; simp
    · rw [show x k = 0 by omega]; simp
    · rw [show x k = 0 by omega]; simp
    · rw [show x k = 0 by omega]; simp
    · rw [if_neg (by omega), if_pos (by omega)]; ring
    · rw [if_neg (by omega), if_pos (by omega)]; ring
    · rw [show x k = 1 by omega]; simp
  have hq : ∑ l ∈ range 6, ((y l k : ℤ) - 2^27) * nth 0 r.q l = ∑ l ∈ range 6, ((y l k : ℤ) - 2^27) * qr (l+1) h p.a p.b := by
    rw [c3]; simp [sum_range_succ, nth]
  rw [hf, hq, c2] at k3
  linarith
end P24.Ind
