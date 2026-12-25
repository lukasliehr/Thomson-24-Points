import T24.Walk
import T24.Dual
import T24.Ind
import T24.Data.Lists
/-!
From evaluated checks to statements about every registered graph, every listed graph and every class.

There is no computation with graphs here.  These lemmas only make sure that no index can be left out.
-/
namespace T24
noncomputable section

/-! ### Registered graphs -/

/-- the traversal below the registered graph number `i` succeeds with some hint stream -/
def Good (i : Nat) : Prop := ∃ h : List Nat, rootGood (rootAt i) h = 1
/-- `Good i` for all `a ≤ i < b` -/
def Goods (a b : Nat) : Prop := ∀ i, a ≤ i → i < b → Good i

theorem eq_of_xor {x y : Nat} (h : Nat.xor x y = 0) : x = y := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 : (x ^^^ y).testBit i = false := by rw [show x ^^^ y = 0 from h]; exact Nat.zero_testBit i
  rw [Nat.testBit_xor] at h1
  cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all

theorem goods_of (a : Nat) (hs : List (List Nat)) (h : rootsGood a hs = true) : Goods a (a + hs.length) := by
  induction hs generalizing a with
  | nil => intro i h1 h2; simp at h2; omega
  | cons x xs ih =>
    have h0 : Nat.rec (motive := fun _ => Bool) (rootsGood (Nat.succ a) xs) (fun _ _ => false)
        (Nat.xor (rootGood (rootAt a) x) 1) = true := h
    cases hx : Nat.xor (rootGood (rootAt a) x) 1 with
    | zero =>
      rw [hx] at h0
      have h1 := ih (a + 1) h0
      intro i h2 h3
      by_cases e : i = a
      · exact e ▸ ⟨x, eq_of_xor hx⟩
      · exact h1 i (by omega) (by simp at h3; omega)
    | succ n => rw [hx] at h0; exact absurd h0 (by simp)

theorem Goods.trans {a b c : Nat} (h : Goods a b) (k : Goods b c) : Goods a c := fun i h1 h2 =>
  if e : i < b then h i h1 e else k i (by omega) h2

/-! ### Lists -/

theorem at1_nil (i : Nat) : at1 [] i = 0 := rfl
theorem at1_zero (a : Nat) (l : List Nat) : at1 (a :: l) 0 = a := rfl
theorem at1_succ (a : Nat) (l : List Nat) (i : Nat) : at1 (a :: l) (i + 1) = at1 l i := rfl

theorem at1_mem {l : List Nat} {j : Nat} (f : Nat → Nat) (h : j ∈ l) : ∃ k, k < l.length ∧ at1 (l.map f) k = f j := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    cases h with
    | head => exact ⟨0, by simp, rfl⟩
    | tail _ h => obtain ⟨k, h1, h2⟩ := ih h; exact ⟨k + 1, by simp; omega, h2⟩

/-- entry `i` of a list of lists, empty when there is none -/
def nthL {α : Type} (l : List (List α)) (i : Nat) : List α :=
  List.rec (motive := fun _ => Nat → List α) (fun _ => []) (fun a _ ih i => Nat.rec (motive := fun _ => List α) a (fun j _ => ih j) i) l i

theorem at2_eq (l : List (List Nat)) (i j : Nat) : at2 l i j = at1 (nthL l i) j := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih i
theorem at3_eq (l : List (List (List Nat))) (i j k : Nat) : at3 l i j k = at2 (nthL l i) j k := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => exact ih i

/-- the graphs number `32 c, …, 32 c + 31` of the list -/
def chunkAt (c : Nat) : List Nat := nthL (nthL keys (c / 32)) (c % 32)

theorem keyAt_eq (i : Nat) : keyAt i = at1 (chunkAt (i / 32)) (i % 32) := by
  have h1 : Nat.shiftRight i 10 = i / 32 / 32 := by
    show i >>> 10 = _
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
  have h2 : Nat.land (Nat.shiftRight i 5) 31 = i / 32 % 32 := by
    show (i >>> 5) &&& (2 ^ 5 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have h3 : Nat.land i 31 = i % 32 := by
    show i &&& (2 ^ 5 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  show at3 keys (Nat.shiftRight i 10) (Nat.land (Nat.shiftRight i 5) 31) (Nat.land i 31) = _
  rw [h1, h2, h3, at3_eq, at2_eq]; rfl

/-! ### Listed graphs of order 24 -/

/-- The graph with adjacency number `A` passes an individual certificate.  Graphs are checked 32 at a time; `k` is its place. -/
def Certified (A : Nat) : Prop := ∃ (As Ds skip : List Nat) (k : Nat),
  (Ind.pass1 As Ds skip = true ∨ Ind.pass2 As Ds skip = true) ∧ k < 32 ∧ k ∉ skip ∧ at1 As k = A

/-- the places of chunk `c` without a certificate of format 1 -/
def skipAt (c : Nat) : List Nat := nthL skips c
/-- the graphs of batch `c` with a certificate of format 2 -/
def fineAt (c : Nat) : List Nat := nthL fine c
/-- the unused places of a batch -/
def restAt (c : Nat) : List Nat := (List.range 32).drop (fineAt c).length

/-- the chunks `a ≤ c < b` pass with format 1 -/
def Blocks (a b : Nat) : Prop := ∀ c, a ≤ c → c < b → ∃ Ds, Ind.pass1 (chunkAt c) Ds (skipAt c) = true
/-- the batches `a ≤ c < b` pass with format 2 -/
def Fines (a b : Nat) : Prop := ∀ c, a ≤ c → c < b → ∃ Ds, Ind.pass2 ((fineAt c).map keyAt) Ds (restAt c) = true

theorem blocks_of (c : Nat) (Ds : List Nat) (h : Ind.pass1 (chunkAt c) Ds (skipAt c) = true) : Blocks c (c + 1) := fun i h1 h2 => by
  have : i = c := by omega
  exact this ▸ ⟨Ds, h⟩
theorem fines_of (c : Nat) (Ds : List Nat) (h : Ind.pass2 ((fineAt c).map keyAt) Ds (restAt c) = true) : Fines c (c + 1) := fun i h1 h2 => by
  have : i = c := by omega
  exact this ▸ ⟨Ds, h⟩
theorem Blocks.trans {a b c : Nat} (h : Blocks a b) (k : Blocks b c) : Blocks a c := fun i h1 h2 =>
  if e : i < b then h i h1 e else k i (by omega) h2
theorem Fines.trans {a b c : Nat} (h : Fines a b) (k : Fines b c) : Fines a c := fun i h1 h2 =>
  if e : i < b then h i h1 e else k i (by omega) h2

/-- the numbers of all skipped places, chunk by chunk from chunk `c` on -/
def flat (l : List (List Nat)) (c : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun s _ ih c => s.map (fun k => 32 * c + k) ++ ih (c + 1)) l c
/-- merge of two increasing lists, at most `n` entries -/
def merge2 : Nat → List Nat → List Nat → List Nat
  | 0, _, _ => []
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys => bif Nat.ble x y then x :: merge2 n xs (y :: ys) else y :: merge2 n (x :: xs) ys

theorem mem_flat (l : List (List Nat)) (c d k : Nat) (h : k ∈ nthL l d) : 32 * (c + d) + k ∈ flat l c := by
  induction l generalizing c d with
  | nil => cases h
  | cons s l ih =>
    show _ ∈ s.map (fun k => 32 * c + k) ++ flat l (c + 1)
    cases d with
    | zero => exact List.mem_append_left _ (List.mem_map.mpr ⟨k, h, rfl⟩)
    | succ d =>
      have := ih (c + 1) d h
      rw [show c + 1 + d = c + (d + 1) by omega] at this
      exact List.mem_append_right _ this

theorem mem_merge2 (n : Nat) (xs ys : List Nat) (z : Nat) (h : z ∈ merge2 n xs ys) : z ∈ xs ∨ z ∈ ys := by
  induction n generalizing xs ys with
  | zero => cases h
  | succ n ih =>
    cases xs with
    | nil => exact Or.inr h
    | cons x xs =>
      cases ys with
      | nil => exact Or.inl h
      | cons y ys =>
        simp only [merge2] at h
        cases hb : Nat.ble x y with
        | true =>
          rw [hb, cond_true] at h
          cases h with
          | head => exact Or.inl (List.mem_cons_self ..)
          | tail _ h => rcases ih _ _ h with h | h
                        · exact Or.inl (List.mem_cons_of_mem _ h)
                        · exact Or.inr h
        | false =>
          rw [hb, cond_false] at h
          cases h with
          | head => exact Or.inr (List.mem_cons_self ..)
          | tail _ h => rcases ih _ _ h with h | h
                        · exact Or.inl h
                        · exact Or.inr (List.mem_cons_of_mem _ h)

theorem mem_flatten_nthL (l : List (List Nat)) (j : Nat) (h : j ∈ l.flatten) : ∃ c, c < l.length ∧ j ∈ nthL l c := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [List.flatten_cons, List.mem_append] at h
    rcases h with h | h
    · exact ⟨0, by simp, h⟩
    · obtain ⟨c, h1, h2⟩ := ih h; exact ⟨c + 1, by simp; omega, h2⟩

theorem not_mem_rest {n k : Nat} (h : k < n) : k ∉ (List.range 32).drop n := by
  intro hk
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp hk
  rw [List.getElem_drop, List.getElem_range] at e; omega

/-- every graph of the list has a certificate, or its number is in `angular` -/
theorem certified_of (N nc nb : Nat) (tail : List Nat)
    (h1 : Blocks 0 nc) (h2 : Fines 0 nb) (hN : N ≤ 32 * nc) (hb : fine.length = nb) (h32 : ∀ c, (fineAt c).length ≤ 32)
    (hs : flat skips 0 = merge2 2000 fine.flatten angular ++ tail) (ht : ∀ t ∈ tail, N ≤ t) :
    ∀ i, i < N → Certified (keyAt i) ∨ i ∈ angular := by
  intro i hi
  by_cases hk : i % 32 ∈ skipAt (i / 32)
  · have hm := mem_flat skips 0 (i / 32) (i % 32) hk
    rw [Nat.zero_add, Nat.div_add_mod, hs, List.mem_append] at hm
    rcases hm with hm | hm
    · rcases mem_merge2 _ _ _ _ hm with hm | hm
      · left
        obtain ⟨c, hc, hj⟩ := mem_flatten_nthL _ _ hm
        obtain ⟨Ds, hD⟩ := h2 c (Nat.zero_le _) (by omega)
        obtain ⟨k, hk1, hk2⟩ := at1_mem keyAt hj
        exact ⟨_, Ds, _, k, Or.inr hD, Nat.lt_of_lt_of_le hk1 (h32 c), not_mem_rest hk1, hk2⟩
      · exact Or.inr hm
    · have := ht _ hm; omega
  · left
    obtain ⟨Ds, hD⟩ := h1 (i / 32) (Nat.zero_le _) (by omega)
    exact ⟨_, Ds, _, i % 32, Or.inl hD, Nat.mod_lt _ (by omega), hk, (keyAt_eq i).symm⟩

/-! ### Classes with at least two vertices of degree 7 -/

theorem allN_spec {n lo : Nat} {f : Nat → Nat} (h : allN n lo f ≠ 0) : ∀ i, lo ≤ i → i < n → f i ≠ 0 := by
  induction n with
  | zero => intro i _ hi; omega
  | succ n ih =>
    have h0 : ifz (allN n lo f) 0 (ifz (Nat.sub lo n) (f n) 1) ≠ 0 := h
    cases hb : allN n lo f with
    | zero => rw [hb] at h0; exact absurd rfl h0
    | succ k =>
      rw [hb] at h0
      have h1 : ifz (Nat.sub lo n) (f n) 1 ≠ 0 := h0
      intro i h2 h3
      by_cases e : i = n
      · subst e
        have : Nat.sub lo i = 0 := Nat.sub_eq_zero_of_le h2
        rw [this] at h1; exact h1
      · exact ih (by rw [hb]; exact Nat.succ_ne_zero k) i h2 (by omega)

theorem eqn_spec {x y : Nat} (h : eqn x y ≠ 0) : x = y := by
  have h0 : ifz (Nat.xor x y) 1 0 ≠ 0 := h
  cases hb : Nat.xor x y with
  | zero => exact eq_of_xor hb
  | succ k => rw [hb] at h0; exact absurd rfl h0

theorem mul_ne {a b : Nat} (h : Nat.mul a b ≠ 0) : a ≠ 0 ∧ b ≠ 0 :=
  ⟨fun e => h (by rw [e]; exact Nat.zero_mul b), fun e => h (by rw [e]; exact Nat.mul_zero a)⟩

theorem covers_spec {n4 n7 e : Nat} {l : List Cls} (h : covers n4 n7 e l ≠ 0) :
    ∃ c, c ∈ l ∧ c.n4 = n4 ∧ c.n7 = n7 ∧ (isOpen n4 n7 = 0 → c.ep = 0 ∧ c.em = 0) ∧ (isOpen n4 n7 ≠ 0 → c.e = e) := by
  induction l with
  | nil => exact absurd rfl h
  | cons c l ih =>
    have h0 : ifz (Nat.mul (Nat.mul (eqn c.n4 n4) (eqn c.n7 n7)) (ifz (isOpen n4 n7) (Nat.mul (eqn c.ep 0) (eqn c.em 0)) (eqn c.e e))) (covers n4 n7 e l) 1 ≠ 0 := h
    cases hb : Nat.mul (Nat.mul (eqn c.n4 n4) (eqn c.n7 n7)) (ifz (isOpen n4 n7) (Nat.mul (eqn c.ep 0) (eqn c.em 0)) (eqn c.e e)) with
    | zero => rw [hb] at h0; obtain ⟨d, hd, r⟩ := ih h0; exact ⟨d, List.mem_cons_of_mem _ hd, r⟩
    | succ k =>
      have h1 := mul_ne (a := Nat.mul (eqn c.n4 n4) (eqn c.n7 n7)) (by rw [hb]; exact Nat.succ_ne_zero k)
      have h2 := mul_ne h1.1
      refine ⟨c, List.mem_cons_self .., eqn_spec h2.1, eqn_spec h2.2, fun ho => ?_, fun ho => ?_⟩
      · have h3 := h1.2; rw [ho] at h3; have h4 := mul_ne h3; exact ⟨eqn_spec h4.1, eqn_spec h4.2⟩
      · have h3 := h1.2
        cases hq : isOpen n4 n7 with
        | zero => exact absurd hq ho
        | succ q => rw [hq] at h3; exact eqn_spec h3

theorem all_nil : ∀ c, c ∈ ([] : List Cls) → clsOK c ≠ 0 := fun _ h => nomatch h
theorem all_cons {c : Cls} {l : List Cls} (h : clsOK c = 1) (k : ∀ d, d ∈ l → clsOK d ≠ 0) : ∀ d, d ∈ c :: l → clsOK d ≠ 0 := by
  intro d hd
  cases hd with
  | head => rw [h]; exact Nat.one_ne_zero
  | tail _ hd => exact k d hd

/-- Every class that can occur has a certificate in the list: the numbers `12 - 2 n4 + n7` and `12 + n4 - 2 n7` of vertices of degree 5 and 6 are
nonnegative and `e` is a number of pairs of vertices of degree 7. -/
theorem classes_of {l : List Cls} (h : ∀ c, c ∈ l → clsOK c ≠ 0) (hc : complete l = 1) (n4 n7 e : Nat) (h7 : 2 ≤ n7) (h5 : 2 * n4 ≤ 12 + n7)
    (h6 : 2 * n7 ≤ 12 + n4) (he : 2 * e ≤ n7 * (n7 - 1)) :
    ∃ c, c ∈ l ∧ clsOK c ≠ 0 ∧ c.n4 = n4 ∧ c.n7 = n7 ∧ (isOpen n4 n7 = 0 → c.ep = 0 ∧ c.em = 0) ∧ (isOpen n4 n7 ≠ 0 → c.e = e) := by
  have h1 := allN_spec (f := fun n4 => allN 25 2 (fun n7 => ifz (Nat.add (Nat.sub (Nat.mul 2 n4) (Nat.add 12 n7)) (Nat.sub (Nat.mul 2 n7) (Nat.add 12 n4)))
    (allN (ifz (isOpen n4 n7) 1 (ifz (Nat.sub n7 2) 2 4)) 0 (fun e => covers n4 n7 e l)) 1)) (n := 25) (lo := 0)
    (by show complete l ≠ 0; rw [hc]; exact Nat.one_ne_zero) n4 (Nat.zero_le _) (by omega)
  have h2 := allN_spec h1 n7 h7 (by omega)
  have hz : Nat.add (Nat.sub (Nat.mul 2 n4) (Nat.add 12 n7)) (Nat.sub (Nat.mul 2 n7) (Nat.add 12 n4)) = 0 := by
    show (2 * n4 - (12 + n7)) + (2 * n7 - (12 + n4)) = 0; omega
  have h3 : allN (ifz (isOpen n4 n7) 1 (ifz (Nat.sub n7 2) 2 4)) 0 (fun e => covers n4 n7 e l) ≠ 0 := by
    have h2' := h2; simp only [hz] at h2'; exact h2'
  cases ho : isOpen n4 n7 with
  | zero =>
    rw [ho] at h3
    obtain ⟨c, hc1, hc2, hc3, hc4, hc5⟩ := covers_spec (allN_spec h3 0 (Nat.le_refl _) Nat.one_pos)
    exact ⟨c, hc1, h c hc1, hc2, hc3, fun _ => hc4 ho, fun h => absurd rfl h⟩
  | succ q =>
    rw [ho] at h3
    have hlt : e < ifz (Nat.sub n7 2) 2 4 := by
      have hn : n7 ≤ 3 := by
        have hq : ifz (Nat.add (Nat.sub n7 3) (Nat.sub n4 (Nat.sub 6 n7))) 1 0 ≠ 0 := by
          show isOpen n4 n7 ≠ 0; rw [ho]; exact Nat.succ_ne_zero q
        cases hb : Nat.add (Nat.sub n7 3) (Nat.sub n4 (Nat.sub 6 n7)) with
        | zero => have hb' : (n7 - 3) + (n4 - (6 - n7)) = 0 := hb; omega
        | succ k => rw [hb] at hq; exact absurd rfl hq
      have : n7 = 2 ∨ n7 = 3 := by omega
      rcases this with rfl | rfl
      · show e < 2; omega
      · show e < 4; omega
    obtain ⟨c, hc1, hc2, hc3, hc4, hc5⟩ := covers_spec (allN_spec h3 e (Nat.zero_le _) hlt)
    exact ⟨c, hc1, h c hc1, hc2, hc3, fun h => absurd h (Nat.succ_ne_zero q), fun _ => hc5 (by rw [ho]; exact Nat.succ_ne_zero q)⟩

end
end T24
