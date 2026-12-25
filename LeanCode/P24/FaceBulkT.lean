import P24.FaceBulkL
import P24.FaceBulkDef
/-!
# The 91125 lanes of one face: tables, mask of the covered cells, the test
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.PriceCalc
open Finset P24.PC
/-! ### Numbers packed from lists -/
theorem pkl_cons {α : Type} (f : α → ℕ) (w : ℕ) (a : α) (l : List α) : pkl f w (a :: l) = f a + pkl f w l * 2^w := by
  show Nat.add (f a) (Nat.shiftLeft (pkl f w l) w) = _; rw [r_add, r_shl]
theorem pkl_dig {α : Type} (f : α → ℕ) (w : ℕ) (d : α) (hd : f d = 0) : ∀ (l : List α), (∀ a ∈ l, f a < 2^w) → ∀ i, pkl f w l / 2^(w * i) % 2^w = f (nthL d l i) := by
  have pw : 0 < 2^w := by positivity
  intro l
  induction l with
  | nil => intro _ i; show 0 / _ % _ = f d; rw [hd]; simp
  | cons a l ih =>
    intro h i
    rw [pkl_cons]
    have ha := h a List.mem_cons_self
    match i with
    | 0 => rw [Nat.mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]; rfl
    | i + 1 =>
      rw [Nat.mul_succ, add_comm (w * i) w, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ pw, Nat.div_eq_of_lt ha, zero_add]
      exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) i
theorem pkl_lt {α : Type} (f : α → ℕ) (w : ℕ) : ∀ (l : List α), (∀ a ∈ l, f a < 2^w) → ∀ n, l.length ≤ n → pkl f w l < 2^(w * n) := by
  intro l
  induction l with
  | nil => intro _ n _; show 0 < _; positivity
  | cons a l ih =>
    intro h n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by rw [List.length_cons] at hn; omega⟩
    have i1 := ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) m (by rw [List.length_cons] at hn; omega)
    have ha := h a List.mem_cons_self
    rw [pkl_cons, Nat.mul_succ, pow_add]
    calc _ < 2^w + pkl f w l * 2^w := Nat.add_lt_add_right ha _
      _ = (pkl f w l + 1) * 2^w := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ i1
theorem dig_dig (N s w r c : ℕ) (h : r + c ≤ w) : N / 2^s % 2^w / 2^r % 2^c = N / 2^(s + r) % 2^c := by
  refine Nat.eq_of_testBit_eq fun t => ?_
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
  by_cases ht : t < c
  · rw [decide_eq_true ht, decide_eq_true (show t + r < w by omega), Bool.true_and, Bool.true_and, Bool.true_and]; congr 1; ring
  · rw [decide_eq_false ht, Bool.false_and, Bool.false_and]
/-- 15 x 15 x 15 entries with 1944 bits -/
def shp (X : List (List (List ℕ))) : Bool := X.all fun p => Nat.ble p.length 15 && p.all fun r => Nat.ble r.length 15 && r.all fun a => Nat.beq (a >>> 1944) 0
theorem shp_tX : shp tX = true := by decide +kernel
theorem shp_tY : shp tY = true := by decide +kernel
theorem big_dig {X : List (List (List ℕ))} (h : shp X = true) {b k i1 i2 : ℕ} (i3 : ℕ) (hb : b < 27) (hk : k < 3) (h1 : i1 < 15) (h2 : i2 < 15) :
    big X / 2^(72 * ix b i1 i2 i3 + 24 * k) % 2^24 = e24 (ent X i1 i2 i3) b k := by
  have t0 : ∀ p ∈ X, p.length ≤ 15 ∧ ∀ r ∈ p, r.length ≤ 15 ∧ ∀ a ∈ r, a < 2^1944 := by
    intro p hp
    have q := List.all_eq_true.mp h p hp
    rw [Bool.and_eq_true, Nat.ble_eq] at q
    refine ⟨q.1, fun r hr => ?_⟩
    have q := List.all_eq_true.mp q.2 r hr
    rw [Bool.and_eq_true, Nat.ble_eq] at q
    refine ⟨q.1, fun a ha => ?_⟩
    have q := Nat.eq_of_beq_eq_true (List.all_eq_true.mp q.2 a ha)
    rw [Nat.shiftRight_eq_div_pow] at q
    exact (Nat.div_eq_zero_iff.mp q).resolve_left (by positivity)
  have l1 : ∀ p ∈ X, ∀ r ∈ p, pkl (fun a => a) 1944 r < 2^29160 := fun p hp r hr => pkl_lt _ 1944 r ((t0 p hp).2 r hr).2 15 ((t0 p hp).2 r hr).1
  have l2 : ∀ p ∈ X, pkl (pkl (fun a => a) 1944) 29160 p < 2^437400 := fun p hp => pkl_lt _ 29160 p (l1 p hp) 15 (t0 p hp).1
  have m3 : ∀ {p : List (List ℕ)}, nthL [] X i3 = p → p = [] ∨ p ∈ X := by
    intro p hp
    have : ∀ (X : List (List (List ℕ))) i, nthL [] X i = [] ∨ nthL [] X i ∈ X := by
      intro X; induction X with
      | nil => intro i; exact .inl rfl
      | cons a l ih => intro i; match i with
        | 0 => exact .inr List.mem_cons_self
        | i + 1 => exact (ih i).imp id fun h => List.mem_cons_of_mem _ h
    exact hp ▸ this X i3
  have m2 : ∀ (p : List (List ℕ)) i, nthL [] p i = [] ∨ nthL [] p i ∈ p := by
    intro X; induction X with
    | nil => intro i; exact .inl rfl
    | cons a l ih => intro i; match i with
      | 0 => exact .inr List.mem_cons_self
      | i + 1 => exact (ih i).imp id fun h => List.mem_cons_of_mem _ h
  have e : 72 * ix b i1 i2 i3 + 24 * k = 437400 * i3 + (29160 * i2 + (1944 * i1 + (72 * b + 24 * k))) := by unfold ix; ring
  rw [e, big, ← dig_dig _ (437400 * i3) 437400 _ _ (by omega), pkl_dig _ _ [] rfl X l2]
  have p0 : ∀ r ∈ nthL [] X i3, pkl (fun a => a) 1944 r < 2^29160 := by
    rcases m3 rfl with g | g
    · rw [g]; intro r hr; exact absurd hr (by simp)
    · exact l1 _ g
  rw [← dig_dig _ (29160 * i2) 29160 _ _ (by omega), pkl_dig _ _ [] rfl _ p0]
  have p1 : ∀ a ∈ nthL [] (nthL [] X i3) i2, a < 2^1944 := by
    rcases m2 (nthL [] X i3) i2 with g | g
    · rw [g]; intro r hr; exact absurd hr (by simp)
    · rcases m3 rfl with g' | g'
      · rw [g'] at g; exact absurd g (by simp)
      · exact ((t0 _ g').2 _ g).2
  rw [← dig_dig _ (1944 * i1) 1944 _ _ (by omega), pkl_dig _ _ 0 rfl _ p1]
  rfl
/-- a field of the whole table, in lanes -/
theorem cut_eq {X : List (List (List ℕ))} (h : shp X = true) {k : ℕ} (hk : k < 3) : cut (big X) JJ k = L4 fun b i1 i2 i3 => e24 (ent X i1 i2 i3) b k := by
  rw [cut]; simp only [r_and, r_shr, r_mul]
  rw [JJ_eq, show (16777215 : ℕ) = 2^24 - 1 by norm_num, and_lnF (by norm_num) (by norm_num), L4]
  refine ln_congr fun e he => ?_
  have q : e = ix (e % 27) (e / 27 % 15) (e / 405 % 15) (e / 6075) := by unfold ix; omega
  rw [← big_dig h (e / 6075) (Nat.mod_lt e (by norm_num)) hk (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)), ← q]
theorem e24_lt (N b k : ℕ) : e24 N b k < 2^24 := Nat.mod_lt _ (by norm_num)

/-! ### The test -/
/-- a property of the lanes -/
theorem lane_all {p : ℕ → ℕ → ℕ → ℕ → Prop} (h : ∀ b < 27, ∀ i1 < 15, ∀ i2 < 15, ∀ i3 < 15, p b i1 i2 i3) : ∀ e < nn, p (e % 27) (e / 27 % 15) (e / 405 % 15) (e / 6075) :=
  fun e he => h _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) _ (by unfold nn at he; omega)
theorem L4_bit {f : ℕ → ℕ → ℕ → ℕ → ℕ} (h : ∀ b < 27, ∀ i1 < 15, ∀ i2 < 15, ∀ i3 < 15, f b i1 i2 i3 < 2^72) {b i1 i2 i3 r : ℕ} (hb : b < 27) (h1 : i1 < 15) (h2 : i2 < 15) (h3 : i3 < 15) (hr : r < 72) :
    (L4 f).testBit (72 * ix b i1 i2 i3 + r) = (f b i1 i2 i3).testBit r := by
  rw [L4, ln_bit (by norm_num) (lane_all h) (ix_lt hb h1 h2 h3) hr]
  obtain ⟨a1, a2, a3, a4⟩ := ix_dig hb h1 h2 h3
  rw [a1, a2, a3, a4]
theorem L4_add (f g : ℕ → ℕ → ℕ → ℕ → ℕ) : L4 f + L4 g = L4 fun b i j k => f b i j k + g b i j k := ln_add ..
theorem mul_L4 (f : ℕ → ℕ → ℕ → ℕ → ℕ) (c : ℕ) : c * L4 f = L4 fun b i j k => c * f b i j k := mul_ln ..
theorem lanesOK_un {S B cov J : ℕ} (hJ : JJ = J) (h : lanesOK S B cov = true) : B ≤ 2^71 ∧ ((S + J * (2^71 + 2^66)) - J * B ||| cov * 2^71) &&& (J * 2^71) = J * 2^71 := by
  unfold lanesOK at h
  rw [hJ] at h
  obtain ⟨h1, h2⟩ := r_bt.mp h
  have h1 := r_ble.mp h1
  have h2 := r_beq.mp h2
  simp only [r_and, r_or, r_sub, r_add, r_mul, r_shl, one_mul] at h1 h2
  exact ⟨h1, h2⟩
theorem lanesOK_sound {s : ℕ → ℕ → ℕ → ℕ → ℕ} (hs : ∀ b < 27, ∀ i1 < 15, ∀ i2 < 15, ∀ i3 < 15, s b i1 i2 i3 + 2^66 < 2^71) {B cov : ℕ} (h : lanesOK (L4 s) B cov = true)
    {b i1 i2 i3 : ℕ} (hb : b < 27) (h1 : i1 < 15) (h2 : i2 < 15) (h3 : i3 < 15) (hc : cov.testBit (72 * ix b i1 i2 i3) = false) : B ≤ s b i1 i2 i3 + 2^66 := by
  obtain ⟨hB, h⟩ := lanesOK_un JJ_eq h
  have cst (c : ℕ) : (ln 72 nn fun _ => 1) * c = L4 fun _ _ _ _ => c := by
    unfold L4; rw [ln_mul]; exact ln_congr fun e _ => one_mul c
  rw [cst, cst, cst, L4_add] at h
  have sub : (L4 fun b i j k => s b i j k + (2^71 + 2^66)) - (L4 fun _ _ _ _ => B) = L4 fun b i j k => s b i j k + (2^71 + 2^66) - B :=
    ln_sub fun e _ => by show B ≤ s _ _ _ _ + _; omega
  rw [sub] at h
  have t := congrArg (fun N => N.testBit (72 * ix b i1 i2 i3 + 71)) h
  simp only [Nat.testBit_and, Nat.testBit_or] at t
  rw [L4_bit (f := fun _ _ _ _ => 2^71) (fun _ _ _ _ _ _ _ _ => by norm_num) hb h1 h2 h3 (by norm_num), L4_bit (f := fun b i j k => s b i j k + (2^71 + 2^66) - B) (fun b hb i1 h1 i2 h2 i3 h3 => by have := hs b hb i1 h1 i2 h2 i3 h3; omega) hb h1 h2 h3 (by norm_num),
    Nat.testBit_two_pow_self, Bool.and_true, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.add_sub_cancel, hc, Bool.and_false, Bool.or_false] at t
  have := Nat.ge_two_pow_of_testBit t
  omega

/-! ### The covered cells -/
/-- a tree without the special leaves needs a box with interior -/
theorem tree_lt {F : Fn} (t : BT) : ∀ {a1 b1 a2 b2 a3 b3 : ℕ}, t.ok F false a1 b1 a2 b2 a3 b3 = true → a1 < b1 ∧ a2 < b2 ∧ a3 < b3 := by
  have rg {a c b r : ℕ} (hr : r = P24.PC.max (Nat.sub c a) (Nat.sub b c)) (h : rng a c b r = true) : a < b := by
    rw [rng, r_bt, r_bt, r_bt, r_ble, r_ble, r_blt] at h
    obtain ⟨h1, h2, h3, -⟩ := h
    rw [hr, P24.PC.max, r_cnd, r_sub, r_sub] at h3
    split_ifs at h3 <;> omega
  induction t with
  | leaf c1 c2 c3 s1 s2 s3 f1 f2 f3 hT hq =>
    intro a1 b1 a2 b2 a3 b3 h
    have h : leaf F a1 b1 a2 b2 a3 b3 c1 c2 c3 s1 s2 s3 f1 f2 f3 hT hq = true := h
    rw [leaf] at h; beta_reduce at h
    simp only [r_bt] at h
    exact ⟨rg rfl h.1, rg rfl h.2.1, rg rfl h.2.2.1⟩
  | uns => intro a1 b1 a2 b2 a3 b3 h; exact Bool.noConfusion (show false = true from h)
  | ord => intro a1 b1 a2 b2 a3 b3 h; exact Bool.noConfusion (show false = true from h)
  | spl a p l r il ir =>
    intro a1 b1 a2 b2 a3 b3 h
    match a, h with
    | 0, h => obtain ⟨h1, h2⟩ := r_bt.mp h; have := il h1; have := ir h2; omega
    | 1, h => obtain ⟨h1, h2⟩ := r_bt.mp h; have := il h1; have := ir h2; omega
    | (a+2), h => obtain ⟨h1, h2⟩ := r_bt.mp h; have := il h1; have := ir h2; omega
theorem ed_big {i : ℕ} (h : 16 ≤ i) : ed i = 0 := by
  have : ∀ (l : List ℕ) i, l.length ≤ i → nth l i = 0 := by
    intro l; induction l with
    | nil => intro i _; rfl
    | cons a l ih => intro i hi; match i with
      | 0 => rw [List.length_cons] at hi; omega
      | i + 1 => exact ih i (by rw [List.length_cons] at hi; omega)
  exact this EDG i h
theorem ed_le15 {i j : ℕ} (h : ed i < ed j) : j ≤ 15 := by
  by_contra k; rw [ed_big (by omega : 16 ≤ j)] at h; omega
theorem treesOK_mem {F : Fn} {l : List Rg} (h : treesOK F l = true) : ∀ g ∈ l, g.t.ok F false (ed g.i1) (ed g.j1) (ed g.i2) (ed g.j2) (ed g.i3) (ed g.j3) = true := by
  induction l with
  | nil => intro g hg; exact absurd hg (by simp)
  | cons a l ih =>
    intro g hg
    obtain ⟨h1, h2⟩ := r_bt.mp h
    rcases List.mem_cons.mp hg with rfl | hg
    · exact h1
    · exact ih h2 g hg
def InR (g : Rg) (i1 i2 i3 : ℕ) : Prop := (g.i1 ≤ i1 ∧ i1 < g.j1) ∧ (g.i2 ≤ i2 ∧ i2 < g.j2) ∧ (g.i3 ≤ i3 ∧ i3 < g.j3)
theorem rect_bit {a1 c1 a2 c2 a3 c3 : ℕ} (k1 : c1 ≤ 15) (k2 : c2 ≤ 15) (k3 : c3 ≤ 15) {b i1 i2 i3 : ℕ} (hb : b < 27) (h1 : i1 < 15) (h2 : i2 < 15) (h3 : i3 < 15)
    (h : (rect a1 c1 a2 c2 a3 c3).testBit (72 * ix b i1 i2 i3) = true) : (a1 ≤ i1 ∧ i1 < c1) ∧ (a2 ≤ i2 ∧ i2 < c2) ∧ (a3 ≤ i3 ∧ i3 < c3) := by
  have t := L4_bit (f := fun _ a b c => if (a1 ≤ a ∧ a < c1) ∧ (a2 ≤ b ∧ b < c2) ∧ (a3 ≤ c ∧ c < c3) then 1 else 0) (r := 0) (fun _ _ _ _ _ _ _ _ => by split_ifs <;> norm_num) hb h1 h2 h3 (by norm_num)
  rw [← rect_eq k1 k2 k3, Nat.add_zero, h] at t
  by_contra g
  rw [if_neg g] at t; simp at t
/-- a covered cell has two coordinates below .54 or lies in a block with a tree -/
theorem cover_sound {F : Fn} {b i1 i2 i3 : ℕ} (hb : b < 27) (h1 : i1 < 15) (h2 : i2 < 15) (h3 : i3 < 15) (he : exm i1 i2 i3 = false) :
    ∀ {l : List Rg}, treesOK F l = true → (cover l).testBit (72 * ix b i1 i2 i3) = true → ∃ g ∈ l, InR g i1 i2 i3 := by
  intro l
  induction l with
  | nil =>
    intro _ h
    exfalso
    have h : (rect 0 5 0 5 0 15 ||| (rect 0 5 0 15 0 5 ||| rect 0 15 0 5 0 5)).testBit (72 * ix b i1 i2 i3) = true := h
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at h
    refine Bool.eq_false_iff.mp he ?_
    unfold exm
    simp only [r_orb, r_bt, r_ble]
    rcases h with h | h | h
    · have := rect_bit (by norm_num) (by norm_num) (by norm_num) hb h1 h2 h3 h; left; omega
    · have := rect_bit (by norm_num) (by norm_num) (by norm_num) hb h1 h2 h3 h; right; left; omega
    · have := rect_bit (by norm_num) (by norm_num) (by norm_num) hb h1 h2 h3 h; right; right; omega
  | cons g l ih =>
    intro ht h
    obtain ⟨t1, t2⟩ := r_bt.mp ht
    have h : (rect g.i1 g.j1 g.i2 g.j2 g.i3 g.j3 ||| cover l).testBit (72 * ix b i1 i2 i3) = true := h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨x1, x2, x3⟩ := tree_lt g.t t1
      exact ⟨g, List.mem_cons_self, rect_bit (ed_le15 x1) (ed_le15 x2) (ed_le15 x3) hb h1 h2 h3 h⟩
    · obtain ⟨g', hg, hr⟩ := ih t2 h
      exact ⟨g', List.mem_cons_of_mem _ hg, hr⟩
end P24.PriceCalc
