import P24.WalkIso
/-! # Permutations given by packed images, registered graphs -/
namespace P24.Walk
open Finset Hull24

/-! ### Binary weight -/
def wt (x : ℕ) : ℕ := if h : x = 0 then 0 else x % 2 + wt (x / 2)
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by norm_num)
theorem wt_zero : wt 0 = 0 := by rw [wt]; simp
theorem wt_eq (x : ℕ) : wt x = x % 2 + wt (x / 2) := by
  by_cases h : x = 0
  · subst h; simp [wt_zero]
  · rw [wt, dif_neg h]
theorem wt_two (x : ℕ) : wt (2 * x) = wt x := by rw [wt_eq, show 2 * x % 2 = 0 by omega, show 2 * x / 2 = x by omega, zero_add]
theorem wt_odd (x : ℕ) : wt (2 * x + 1) = wt x + 1 := by rw [wt_eq, show (2 * x + 1) % 2 = 1 by omega, show (2 * x + 1) / 2 = x by omega, add_comm]
theorem wt_succ (x : ℕ) : wt (x + 1) ≤ wt x + 1 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    rcases Nat.even_or_odd' x with ⟨k, h | h⟩
    · rw [h, wt_odd, wt_two]
    · rw [h, show 2 * k + 1 + 1 = 2 * (k + 1) by ring, wt_two, wt_odd]
      have := ih k (by omega); omega
theorem wt_add (x y : ℕ) : wt (x + y) ≤ wt x + wt y := by
  induction x using Nat.strong_induction_on generalizing y with
  | _ x ih =>
    by_cases h0 : x = 0
    · subst h0; simp [wt_zero]
    rcases Nat.even_or_odd' x with ⟨k, h | h⟩ <;> rcases Nat.even_or_odd' y with ⟨l, h' | h'⟩
    · rw [h, h', ← mul_add, wt_two, wt_two, wt_two]; exact ih k (by omega) l
    · rw [h, h', show 2 * k + (2 * l + 1) = 2 * (k + l) + 1 by ring, wt_odd, wt_two, wt_odd]; have := ih k (by omega) l; omega
    · rw [h, h', show 2 * k + 1 + 2 * l = 2 * (k + l) + 1 by ring, wt_odd, wt_two, wt_odd]; have := ih k (by omega) l; omega
    · rw [h, h', show 2 * k + 1 + (2 * l + 1) = 2 * (k + l + 1) by ring, wt_two, wt_odd, wt_odd]
      have := ih k (by omega) l; have := wt_succ (k + l); omega
theorem wt_shift (k x : ℕ) : wt (2^k * x) = wt x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, show 2^k * 2 * x = 2 * (2^k * x) by ring, wt_two, ih]
theorem wt_split (k : ℕ) : ∀ x, wt x = wt (x % 2^k) + wt (x / 2^k) := by
  induction k with
  | zero => intro x; simp [wt_zero, Nat.mod_one]
  | succ k ih =>
    intro x
    rw [wt_eq x, wt_eq (x % 2^(k+1)), ih (x / 2)]
    have a : x % 2^(k+1) % 2 = x % 2 := Nat.mod_mod_of_dvd _ ⟨2^k, by ring⟩
    have b : x % 2^(k+1) / 2 = x / 2 % 2^k := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    have c : x / 2 / 2^k = x / 2^(k+1) := by rw [Nat.div_div_eq_div_mul, pow_succ']
    rw [a, b, c]; ring
theorem wt_mod (w : ℕ) (hw : 0 < w) (x : ℕ) : wt (x % (2^w - 1)) ≤ wt x := by
  have two : 2 ≤ 2^w := by calc 2 = 2^1 := rfl
    _ ≤ 2^w := Nat.pow_le_pow_right (by norm_num) hw
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases h : x < 2^w - 1
    · rw [Nat.mod_eq_of_lt h]
    by_cases h' : x < 2^w
    · rw [show x = 2^w - 1 by omega, Nat.mod_self, wt_zero]; exact Nat.zero_le _
    · have q1 : 1 ≤ x / 2^w := (Nat.one_le_div_iff (by positivity)).mpr (not_lt.mp h')
      have e : x = x % 2^w + x / 2^w + (2^w - 1) * (x / 2^w) := by
        have := Nat.mod_add_div x (2^w)
        have k : 2^w * (x / 2^w) = x / 2^w + (2^w - 1) * (x / 2^w) := by
          rw [Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left (x / 2^w) (show 0 < 2^w by positivity); omega
        omega
      have lt : x % 2^w + x / 2^w < x := by
        have : 1 ≤ (2^w - 1) * (x / 2^w) := Nat.mul_pos (by omega) q1
        omega
      have m : x % (2^w - 1) = (x % 2^w + x / 2^w) % (2^w - 1) := by conv_lhs => rw [e, Nat.add_mul_mod_self_left]
      rw [m]
      exact (ih _ lt).trans ((wt_add _ _).trans (wt_split w x).ge)
theorem wt_pow (k : ℕ) : wt (2^k) = 1 := by have := wt_shift k 1; rw [mul_one] at this; rw [this]; rw [wt_eq]; simp [wt_zero]
theorem wt_sum {α : Type*} (s : Finset α) (f : α → ℕ) : wt (∑ i ∈ s, 2^(f i)) ≤ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wt_zero]
  | insert a s ha ih => rw [sum_insert ha, card_insert_of_notMem ha]; have := wt_add (2^(f a)) (∑ i ∈ s, 2^(f i)); rw [wt_pow] at this; omega
theorem wt_ones (m : ℕ) : wt (2^m - 1) = m := by
  induction m with
  | zero => simp [wt_zero]
  | succ m ih =>
    have : 0 < 2^m := by positivity
    rw [show 2^(m+1) - 1 = 2 * (2^m - 1) + 1 by rw [pow_succ]; omega, wt_odd, ih]
/-- `m` powers of two with the residue `2^m - 1` are the first `m` powers -/
theorem perm_of_sum {m : ℕ} (hm : m ≤ 24) (q : ℕ → ℕ) (hq : ∀ i < m, q i < 32) (h : (∑ i ∈ range m, 2^(q i)) % 4294967295 = 2^m - 1) :
    Set.InjOn q (range m) ∧ (range m).image q = range m := by
  have inj : Set.InjOn q (range m) := by
    intro a ha b hb e
    by_contra ne
    have ha' : a ∈ range m := ha
    have hb' : b ∈ (range m).erase a := mem_erase.mpr ⟨fun h => ne h.symm, hb⟩
    have c := wt_mod 32 (by norm_num) (∑ i ∈ range m, 2^(q i))
    rw [show 2^32 - 1 = 4294967295 from rfl, h, wt_ones, ← add_sum_erase _ _ ha', ← add_sum_erase _ _ hb', e, ← add_assoc] at c
    have d := wt_add (2^(q b) + 2^(q b)) (∑ i ∈ ((range m).erase a).erase b, 2^(q i))
    rw [← two_mul, wt_two, wt_pow] at d
    have f := wt_sum (((range m).erase a).erase b) q
    rw [card_erase_of_mem hb', card_erase_of_mem ha', card_range] at f
    have := card_pos.mpr ⟨b, hb'⟩
    rw [card_erase_of_mem ha', card_range] at this
    rw [← two_mul] at c; omega
  refine ⟨inj, ?_⟩
  have s : ∑ i ∈ range m, 2^(q i) = ∑ e ∈ (range m).image q, 2^e := (sum_image inj).symm
  have card : ((range m).image q).card = m := by rw [card_image_of_injOn inj, card_range]
  have sub : (range m).image q ⊆ range 32 := fun x hx => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact mem_range.mpr (hq i (mem_range.mp hi))
  have lt : ∑ e ∈ (range m).image q, 2^e < 4294967295 := by
    have a : ∑ e ∈ range 32, 2^e = 4294967295 := by decide
    rw [← a]
    exact sum_lt_sum_of_subset sub (i := ((range 32) \ (range m).image q).min' (by rw [← card_pos, card_sdiff_of_subset sub, card, card_range]; omega)) (mem_sdiff.mp (min'_mem _ _)).1 (mem_sdiff.mp (min'_mem _ _)).2 (by positivity) fun _ _ _ => by positivity
  rw [s, Nat.mod_eq_of_lt lt] at h
  have b : 2^m - 1 = ∑ e ∈ range m, 2^e := by
    have := Nat.geomSum_eq (le_refl 2) m; rw [this]; simp
  rw [b] at h
  ext t
  have := congrArg (fun x => x.testBit t) h
  simp only [testBit_sum] at this
  simpa using this

/-! ### `iso` -/
/-- digit `i` of a packed permutation -/
def dig (q i : ℕ) : ℕ := (q >>> (5 * i)) &&& 31
theorem dig_lt (q i : ℕ) : dig q i < 32 := by unfold dig; rw [show 31 = 2^5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by norm_num)
theorem dig_shift (q i : ℕ) : dig (q >>> 5) i = dig q (i + 1) := by unfold dig; rw [← Nat.shiftRight_add, show 5 + 5 * i = 5 * (i + 1) by ring]
theorem oneHot_sum (m : ℕ) : ∀ q, T24.oneHot m q = ∑ i ∈ range m, 2^(dig q i) * 2^(32 * i) := by
  induction m with
  | zero => intro q; rfl
  | succ m ih =>
    intro q
    change (1 <<< (q &&& 31)) + (T24.oneHot m (q >>> 5)) <<< 32 = _
    rw [ih, sum_range_succ', add_comm, Nat.shiftLeft_eq, sum_mul, Nat.shiftLeft_eq, one_mul]
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) (by rw [mul_zero, pow_zero, mul_one]; rfl)
    rw [dig_shift, mul_assoc, ← pow_add]; rfl
/-- the value of `P` with only the lanes in `r` -/
theorem oneHot_mod {m : ℕ} (q : ℕ) : T24.oneHot m q % 4294967295 = (∑ i ∈ range m, 2^(dig q i)) % 4294967295 := by
  rw [oneHot_sum, sum_nat_mod, sum_nat_mod (range m) _ fun i => 2^(dig q i)]
  refine congrArg (· % 4294967295) (sum_congr rfl fun i _ => ?_)
  rw [Nat.mul_mod, pow_mul, Nat.pow_mod (2^32)]; norm_num
theorem ifz_ne {x y : ℕ} (h : T24.ifz x y 0 ≠ 0) : x = 0 ∧ y ≠ 0 := by
  by_cases k : x = 0
  · subst k; exact ⟨rfl, h⟩
  · rw [ifz_pos k] at h; exact absurd rfl h
theorem ifz_ne' {x y : ℕ} (h : T24.ifz x 0 y ≠ 0) : x ≠ 0 ∧ y ≠ 0 := by
  by_cases k : x = 0
  · subst k; exact absurd rfl h
  · rw [ifz_pos k] at h; exact ⟨k, h⟩
theorem xor_zero_iff {x y : ℕ} : Nat.xor x y = 0 ↔ x = y := Nat.xor_eq_zero_iff
/-- the value compared with a row -/
def img (P x : ℕ) : ℕ := ((T24.spr (x &&& 16777215) * 4294967295) &&& P) % 4294967295
theorem isoRows_sound (A P : ℕ) (m : ℕ) : ∀ G q, T24.isoRows A P m G q ≠ 0 → G >>> (32 * m) = 0 ∧ ∀ i < m, img P (G >>> (32 * i)) = T24.row A (dig q i) := by
  induction m with
  | zero => intro G q h; exact ⟨(ifz_ne h).1, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ m ih =>
    intro G q h
    obtain ⟨h1, h2⟩ := ifz_ne (show T24.ifz (Nat.xor (img P G) (T24.row A (q &&& 31))) (T24.isoRows A P m (G >>> 32) (q >>> 5)) 0 ≠ 0 from h)
    obtain ⟨h3, h4⟩ := ih _ _ h2
    refine ⟨by rw [← h3, ← Nat.shiftRight_add]; ring_nf, fun i hi => ?_⟩
    cases i with
    | zero => exact xor_zero_iff.mp h1
    | succ i =>
      have := h4 i (by omega)
      rwa [← Nat.shiftRight_add, dig_shift, show 32 + 32 * i = 32 * (i + 1) by ring] at this
theorem mask_sum (r : Finset Vertex) {f : Vertex → ℕ} (hf : ∀ i, f i < 2^24) : ((ls r * 4294967295) &&& lv f) % 4294967295 = ∑ u ∈ r, f u := by
  rw [ls_mul, lv_and (fun a => by split_ifs <;> norm_num) fun a => (hf a).trans (by norm_num)]
  have e : (lv fun a => (if a ∈ r then 4294967295 else 0) &&& f a) = lv fun a => if a ∈ r then f a else 0 := by
    refine lv_congr fun a => ?_
    split_ifs
    · rw [Nat.land_comm, show 4294967295 = 2^32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ((hf a).trans (by norm_num))]
    · exact Nat.zero_and _
  rw [e, lv_mod, sum_ite_mem, univ_inter]
  calc _ ≤ ∑ _a : Vertex, 2^24 := sum_le_sum fun a _ => by split_ifs; · exact (hf a).le
                                                           · positivity
    _ < 4294967295 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]; norm_num
theorem word_row (G : AdjTable) (i : Vertex) : word G >>> (32 * i.val) &&& 16777215 = wd (hood G i) := by
  rw [← row_word, ← shl5]; rfl
theorem oneHot_lv {m : ℕ} (hm : m ≤ 24) (q : ℕ) : T24.oneHot m q = lv fun i => if i.val < m then 2^(dig q i) else 0 := by
  rw [oneHot_sum]
  unfold lv pl eV
  rw [Fin.sum_univ_eq_sum_range (fun i => (if i < m then 2^(dig q i) else 0) * 2^(32 * i)) 24, ← sum_subset (range_mono hm)]
  · exact sum_congr rfl fun i hi => by rw [if_pos (mem_range.mp hi)]
  · intro i _ hi; rw [if_neg (by simpa using hi), zero_mul]
/-- a table without the labels from `m` on -/
def Bel (G : AdjTable) (m : ℕ) : Prop := ∀ i : Vertex, m ≤ i.val → hood G i = ∅
theorem Bel.zero {G : AdjTable} {m : ℕ} (h : Bel G m) {i j : Vertex} (hi : m ≤ i.val) : G i j = false := by
  have := h i hi
  by_contra k
  have : j ∈ hood G i := by simpa using k
  simp [h i hi] at this
theorem iso_sound {G H : AdjTable} {m q : ℕ} (hm : m ≤ 24) (sG : ∀ i j, G i j = G j i) (sH : ∀ i j, H i j = H j i) (bH : Bel H m)
    (h : T24.iso (word H) m (word G) q ≠ 0) :
    Bel G m ∧ ∃ σ : Equiv.Perm Vertex, (∀ i, m ≤ i.val → σ i = i) ∧ ∀ i j, G i j = H (σ i) (σ j) := by
  obtain ⟨h1, h2⟩ := ifz_ne (show T24.ifz (Nat.xor (T24.oneHot m q % 4294967295) ((1 <<< m) - 1)) (T24.isoRows (word H) (T24.oneHot m q) m (word G) q) 0 ≠ 0 from h)
  have h1 := xor_zero_iff.mp h1
  rw [oneHot_mod, Nat.shiftLeft_eq, one_mul] at h1
  obtain ⟨inj, im⟩ := perm_of_sum hm (dig q) (fun i _ => dig_lt q i) h1
  obtain ⟨z, rows⟩ := isoRows_sound _ _ m _ _ h2
  have lt {i : ℕ} (hi : i < m) : dig q i < m := by have : dig q i ∈ (range m).image (dig q) := mem_image_of_mem _ (mem_range.mpr hi); rw [im] at this; exact mem_range.mp this
  have bG : Bel G m := by
    intro i hi
    rw [← wd_zero, ← word_row, show 32 * i.val = 32 * m + 32 * (i.val - m) by omega, Nat.shiftRight_add, z]; simp
  let f (i : Vertex) : Vertex := if hi : i.val < m then ⟨dig q i, (lt hi).trans_le hm⟩ else i
  have fv {i : Vertex} (hi : i.val < m) : (f i).val = dig q i := by simp only [f, dif_pos hi]
  have fw {i : Vertex} (hi : ¬i.val < m) : f i = i := by simp only [f, dif_neg hi]
  have fl (i : Vertex) : (f i).val < m ↔ i.val < m := by
    by_cases hi : i.val < m
    · rw [fv hi]; exact ⟨fun _ => hi, fun _ => lt hi⟩
    · rw [fw hi]
  have fi : Function.Injective f := by
    intro i j e
    by_cases hi : i.val < m
    · have hj : j.val < m := by rw [← fl j, ← e, fl]; exact hi
      have := congrArg Fin.val e
      rw [fv hi, fv hj] at this
      exact Fin.ext (inj (mem_range.mpr hi) (mem_range.mpr hj) this)
    · have hj : ¬j.val < m := by rw [← fl j, ← e, fl]; exact hi
      rwa [fw hi, fw hj] at e
  refine ⟨bG, Equiv.ofBijective f (Finite.injective_iff_bijective.mp fi), fun i hi => fw (not_lt.mpr hi), fun i j => ?_⟩
  change G i j = H (f i) (f j)
  by_cases hi : i.val < m
  swap
  · rw [bG.zero (not_lt.mp hi), fw hi, bH.zero (not_lt.mp hi)]
  by_cases hj : j.val < m
  swap
  · rw [sG, bG.zero (not_lt.mp hj), sH, fw hj, bH.zero (not_lt.mp hj)]
  have r := rows i.val hi
  have ltp (u : Vertex) : (if u.val < m then 2^(dig q u) else 0) < 2^24 := by
    split_ifs with hu
    · exact Nat.pow_lt_pow_right (by norm_num) ((lt hu).trans_le hm)
    · positivity
  have rr : img (T24.oneHot m q) (word G >>> (32 * i.val)) = ∑ u ∈ hood G i, if u.val < m then 2^(dig q u) else 0 := by
    unfold img; rw [word_row, spr_wd, oneHot_lv hm, mask_sum _ ltp]
  have e1 : ∑ u ∈ hood G i, (if u.val < m then 2^(dig q u) else 0) = wd ((hood G i).map ⟨f, fi⟩) := by
    unfold wd bw; rw [sum_map]
    refine sum_congr rfl fun u hu => ?_
    have um : u.val < m := by
      by_contra k; have := bG.zero (not_lt.mp k) (j := i); rw [sG] at this
      have : G i u = true := by simpa using hu
      simp_all
    rw [if_pos um]; change _ = 2^(f u).val; rw [fv um]
  rw [rr, e1, ← fv hi, row_word, wd_inj] at r
  rw [Bool.eq_iff_iff]
  have a : f j ∈ (hood G i).map ⟨f, fi⟩ ↔ j ∈ hood G i := mem_map' ⟨f, fi⟩
  rw [r] at a
  simpa using a.symm
/-- order of a registered graph -/
theorem ordOf_word {G : AdjTable} {m : ℕ} (hm : m ≤ 24) (b : Bel G m) (h : ∀ i : Vertex, i.val < m → hood G i ≠ ∅) : T24.ordOf (word G) = m := by
  have pos {k : ℕ} (hk : k < m) : word G >>> (32 * k) ≠ 0 := by
    intro e
    have := word_row G ⟨k, hk.trans_le hm⟩
    rw [show 32 * (⟨k, hk.trans_le hm⟩ : Vertex).val = 32 * k from rfl, e, Nat.zero_and] at this
    exact h ⟨k, hk.trans_le hm⟩ hk (wd_zero.mp this.symm)
  have zer : word G >>> (32 * m) = 0 := by
    apply Nat.eq_of_testBit_eq; intro t
    rw [Nat.testBit_shiftRight, Nat.zero_testBit, ← Bool.not_eq_true]
    unfold word; rw [mb_bit]
    rintro ⟨p, hp, e⟩
    have := b.zero (i := p.1) (j := p.2) (by have := p.2.isLt; omega)
    rw [mem_dart] at hp; simp_all
  let R (n A : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih A => T24.ifz A 0 (Nat.succ (ih (Nat.shiftRight A 32)))) n A
  have key (n : ℕ) : ∀ k, k ≤ m → m < k + n → R n (word G >>> (32 * k)) = m - k := by
    induction n with
    | zero => intro k h1 h2; omega
    | succ n ih =>
      intro k h1 h2
      change T24.ifz (word G >>> (32 * k)) 0 (Nat.succ (R n ((word G >>> (32 * k)) >>> 32))) = _
      by_cases e : k = m
      · subst e; rw [zer]; simp [ifz_zero]
      · have lt : k < m := by omega
        rw [ifz_pos (pos lt), ← Nat.shiftRight_add, show 32 * k + 32 = 32 * (k + 1) by ring, ih (k+1) lt (by omega)]; omega
  have := key 25 0 (Nat.zero_le _) (by omega)
  rw [mul_zero, Nat.shiftRight_zero, Nat.sub_zero] at this; exact this
end P24.Walk
