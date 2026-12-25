import P24.IndFinStat

/-! # The final comparison of the 32 graphs of a block -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option exponentiation.threshold 30000
set_option maxRecDepth 20000
namespace P24.Ind
open Finset P24.Walk
open T24.Ind (NG NS TOP MP DG fin32 fold288 fold24 marks)

/-- diagonal lanes -/
def dd (j : ℕ) : ℕ := if j % 25 = 0 then 1 else 0
theorem dd_le (k : ℕ) : dd k ≤ 1 := by unfold dd; split_ifs <;> omega
theorem DR_eq : T24.Ind.rep 900 24 = L 36 576 dd := by rw [← Lr_eq]; decide +kernel
theorem DG_eq : DG = L 36 18432 fun k => dd (k % 576) * (2^36 - 1) := by
  have e : DG = T24.Ind.rep 900 24 * (2^36 - 1) * NG := by unfold DG; generalize T24.Ind.rep 900 24 = a; generalize NG = n; rfl
  rw [e, DR_eq, L_mul, NG_eq, mul_comm, L_mul, show 18432 = 576 * 32 from rfl, ← L_reg 36 576 32]
  refine L_congr fun g _ => ?_
  rw [one_mul]; exact L_congr fun j hj => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
theorem diag_eq {z : ℕ → ℕ} (hz : ∀ k < 18432, z k < 2^36) (u : ℕ) : (L 36 18432 z + 2^(36*18432) * u) &&& DG = L 36 18432 fun k => dd (k % 576) * z k := by
  rw [DG_eq, and_L _ (fun k _ => by have := dd_le (k % 576); omega)]
  refine L_congr fun k hk => ?_
  have e : ((L 36 18432 z + 2^(36*18432) * u) >>> (36*k)) % 2^36 = z k := by
    refine Eq.trans ?_ (L_read hz hk)
    obtain ⟨c, hc⟩ : ∃ c, 36 * 18432 = 36*k + 36 + c := ⟨36*18432 - (36*k + 36), by omega⟩
    rw [hc, pow_add, pow_add, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, mul_assoc, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
  rw [e]
  have := hz k hk
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (dd_le (k % 576)) with h | h
  · rw [h, zero_mul, zero_mul, Nat.and_zero]
  · rw [h, one_mul, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt this]

theorem L_bit {w n : ℕ} (hw : 0 < w) {f : ℕ → ℕ} (hf : ∀ k < n, f k < 2^w) {k : ℕ} (hk : k < n) : (L w n f).testBit (w*k) = (f k).testBit 0 := by
  have h := congrArg (fun x => x.testBit 0) (L_read hf hk)
  simp only [Nat.testBit_mod_two_pow, hw, decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.add_zero] at h
  exact h
/-- the marked places -/
theorem marks_bit {l : List ℕ} (hn : l.Nodup) {g : ℕ} (hg : g ∉ l) : (marks l).testBit (20736*g) = false := by
  classical
  have e : ∀ l : List ℕ, l.Nodup → marks l = ∑ k ∈ l.toFinset, 2^(20736*k) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons a l ih =>
      intro h
      obtain ⟨h1, h2⟩ := List.nodup_cons.mp h
      have : marks (a :: l) = 1 <<< (20736*a) + marks l := rfl
      rw [this, ih h2, List.toFinset_cons, sum_insert (by simpa using h1), Nat.one_shiftLeft]
  obtain ⟨N, hN⟩ : ∃ N, ∀ k ∈ l.toFinset, k < N := ⟨l.toFinset.sup id + 1, fun k hk => Nat.lt_succ_of_le (le_sup (f := id) hk)⟩
  have s : marks l = L 20736 (max N (g+1)) fun k => if k ∈ l.toFinset then 1 else 0 := by
    rw [e l hn, L]
    simp only [ite_mul, one_mul, zero_mul]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext k; simp only [mem_filter, mem_range]
    exact ⟨fun h => ⟨lt_max_of_lt_left (hN k h), h⟩, fun h => h.2⟩
  rw [s, L_bit (by norm_num) (fun k _ => by split_ifs <;> [exact Nat.one_lt_two_pow (by norm_num); exact Nat.two_pow_pos _]) (lt_max_of_lt_right (Nat.lt_succ_self g)), if_neg (by simpa using hg)]
  rfl

attribute [local irreducible] T24.Ind.NG T24.Ind.NS T24.Ind.TOP T24.Ind.MP T24.Ind.DG T24.Ind.fold288 T24.Ind.fold24
theorem fin32_def (M Y Z : ℕ) : fin32 M Y Z = ((fold288 ((((M - TOP) &&& MP) + NS <<< 60) - Y * 33554432) + NG * 1180915880006546096128) - (NG * 352019315328208447574 + fold24 (Z &&& DG) * 16777222)) >>> 70 &&& NG := rfl
/-- **The comparison.** -/
theorem fin_sound {m yy z : ℕ → ℕ} {u : ℕ} (hm : ∀ k < NN, m k ≤ 2^62) (hy : ∀ k < NN, yy k ≤ 2^31) (hz : ∀ k < 18432, z k ≤ 6 * 352321536) {skip : List ℕ} (hs : skip.Nodup)
    (h : Nat.lor (fin32 (sl fun k => 2^71 + m k) (sl yy) (L 36 18432 z + 2^(36*18432) * u)) (marks skip) = NG) {g : ℕ} (hg : g < 32) (hn : g ∉ skip) :
    2^70 + 352019315328208447574 + 16777222 * ∑ t ∈ range 24, z (576*g + 25*t) ≤
      1180915880006546096128 + ∑ t ∈ range 288, (mk t * m (288*g + t) + 2^60 - yy (288*g + t) * 33554432) := by
  have mk1 (k : ℕ) : mk (k % 288) ≤ 1 := (slot_facts (k % 288) (Nat.mod_lt _ (by norm_num))).2.2.1
  let f : ℕ → ℕ := fun k => mk (k % 288) * m k + 2^60 - yy k * 33554432
  have mm (k) (hk : k < NN) : mk (k % 288) * m k ≤ 2^62 := (Nat.mul_le_mul (mk1 k) (hm k hk)).trans_eq (one_mul _)
  have e1 : (((sl fun k => 2^71 + m k) - TOP) &&& MP) + NS <<< 60 - sl yy * 33554432 = sl f := by
    rw [TOP_eq, sl_sub (fun k _ => Nat.le_add_right _ _), MP_eq, sl_and (fun k hk => by have := hm k hk; omega) (fun k _ => by have := mk1 k; omega), NS_eq, sl_shl, sl_add, sl_mul,
      sl_sub (fun k hk => by have := hy k hk; omega)]
    refine sl_congr fun k hk => ?_
    have a := hm k hk
    show _ = mk (k % 288) * m k + 2^60 - yy k * 33554432
    congr 1; congr 1
    rw [Nat.add_sub_cancel_left]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (mk1 k) with h | h
    · rw [h, zero_mul, zero_mul, Nat.and_zero]
    · rw [h, one_mul, one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  have fl (k) (hk : k < 9216) : f k ≤ 5 * 2^60 := by
    have := mm k hk
    show mk (k % 288) * m k + 2^60 - yy k * 33554432 ≤ _; omega
  have e2 := fold288_eq fl
  have e3 := fold24_eq (h := fun k => dd (k % 576) * z k) (fun k hk => (Nat.mul_le_mul (dd_le _) (hz k hk)).trans_eq (one_mul _))
  rw [← diag_eq (fun k hk => (hz k hk).trans_lt (by norm_num)) u] at e3
  set S : ℕ → ℕ := fun g => ∑ t ∈ range 288, f (288*g + t) with hS
  set D : ℕ → ℕ := fun g => ∑ t ∈ range 24, dd ((576*g + 25*t) % 576) * z (576*g + 25*t) with hD
  have Sb (g) (hg : g < 32) : S g ≤ 288 * (5 * 2^60) := by
    refine (sum_le_card_nsmul _ _ _ fun t ht => fl _ (by have := mem_range.mp ht; omega)).trans_eq ?_
    rw [card_range, smul_eq_mul]
  have Db (g) (hg : g < 32) : D g ≤ 24 * (6 * 352321536) := by
    refine (sum_le_card_nsmul _ _ _ fun t ht => (Nat.mul_le_mul (dd_le _) (hz _ (by have := mem_range.mp ht; omega))).trans_eq (one_mul _)).trans_eq ?_
    rw [card_range, smul_eq_mul]
  have ng (c : ℕ) : NG * c = L 20736 32 fun _ => c := by rw [NG_eq, L_mul]; exact L_congr fun _ _ => one_mul _
  let R : ℕ → ℕ := fun g => S g + 1180915880006546096128 - (352019315328208447574 + D g * 16777222)
  have big : (2:ℕ)^80 ≤ 2^20736 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  have Rl (g) (hg : g < 32) : R g < 2^20736 := by
    have a := Sb g hg
    have : R g ≤ S g + 1180915880006546096128 := Nat.sub_le _ _
    refine lt_of_lt_of_le ?_ big
    omega
  have e4 : fin32 (sl fun k => 2^71 + m k) (sl yy) (L 36 18432 z + 2^(36*18432) * u) = L 20736 32 fun g => R g >>> 70 &&& 1 := by
    rw [fin32_def, e1]
    rw [show fold288 (sl f) = L 20736 32 S from e2, e3, ng, ng, L_mul, L_add, L_add, L_sub (fun g hg => by have := Db g hg; omega), NG_eq,
      L_shr_and 70 (by norm_num) Rl (fun _ _ => Nat.one_lt_two_pow (by norm_num))]
  have b := congrArg (fun x => x.testBit (20736*g)) h
  have lor (a b : ℕ) : Nat.lor a b = a ||| b := rfl
  simp only [lor, Nat.testBit_or] at b
  rw [marks_bit hs hn, Bool.or_false, e4, L_bit (by norm_num) (fun k _ => lt_of_le_of_lt Nat.and_le_right (Nat.one_lt_two_pow (by norm_num))) hg, NG_eq, L_bit (by norm_num) (fun _ _ => Nat.one_lt_two_pow (by norm_num)) hg,
    Nat.testBit_and, Nat.testBit_shiftRight] at b
  have b' : (R g).testBit 70 = true := by
    have o : Nat.testBit 1 0 = true := rfl
    rw [o, Bool.and_true, Nat.add_zero] at b; exact b
  have r := Nat.ge_two_pow_of_testBit b'
  have dg : D g = ∑ t ∈ range 24, z (576*g + 25*t) := by
    refine sum_congr rfl fun t ht => ?_
    have := mem_range.mp ht
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), show dd (25*t) = 1 by unfold dd; rw [Nat.mul_mod_right]; rfl, one_mul]
  have sg : S g = ∑ t ∈ range 288, (mk t * m (288*g + t) + 2^60 - yy (288*g + t) * 33554432) := by
    refine sum_congr rfl fun t ht => ?_
    show mk ((288*g+t) % 288) * _ + _ - _ = _
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (mem_range.mp ht)]
  rw [← sg, ← dg]
  have : R g = S g + 1180915880006546096128 - (352019315328208447574 + D g * 16777222) := rfl
  have := Db g hg
  omega

/-- **The final comparison**, additive form. -/
theorem finCert : FinCert := by
  intro m ys z u skip k hm hy hz hk hn hs h
  have hN : NN = 9216 := rfl
  have a := fin_sound (m := m) (yy := ys) (z := z) (u := u) (fun t ht => hm t (hN ▸ ht)) (fun t ht => ((hy t (hN ▸ ht)).trans_le (by norm_num)).le) hz hs h hk hn
  have b : ∑ t ∈ range 288, (mk t * m (288*k + t) + 2^60 - ys (288*k + t) * 33554432) + 2^25 * ∑ t ∈ range 288, ys (288*k + t) =
      ∑ t ∈ range 288, mk t * m (288*k + t) + 288 * 2^60 := by
    have c : (288:ℕ) * 2^60 = ∑ _t ∈ range 288, 2^60 := by rw [sum_const, card_range, smul_eq_mul]
    rw [c, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun t ht => ?_
    have := hy (288*k + t) (by have := mem_range.mp ht; omega)
    omega
  omega
end P24.Ind
