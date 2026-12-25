import P24.AngCheck

/-! # Soundness of the coverage check, first part: bits, edges, automorphisms -/

namespace P24.Ang
open P24 CaseGeometry Finset
open T24.Ang (Box Root Passed)
noncomputable section

theorem bt_eq (m e : ℕ) : bt m e = Nat.testBit m e := by
  have : bt m e = Nat.beq ((m >>> e) % 2) 1 := rfl
  rw [this, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : m / 2 ^ e % 2 = 1
  · simp [h]
  · simp only [h, decide_false]
    exact Bool.eq_false_iff.mpr fun h' => h (Nat.eq_of_beq_eq_true h')
theorem bt_and (a b e : ℕ) : bt (Nat.land a b) e = (bt a e && bt b e) := by
  rw [bt_eq, bt_eq, bt_eq]; exact Nat.testBit_and ..
theorem bt_or (a b e : ℕ) : bt (Nat.lor a b) e = (bt a e || bt b e) := by
  rw [bt_eq, bt_eq, bt_eq]; exact Nat.testBit_or ..
theorem bt_one (k e : ℕ) : bt (Nat.shiftLeft 1 k) e = true ↔ k = e := by
  rw [bt_eq]; show Nat.testBit (1 <<< k) e = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]; simp
theorem bt_zero (e : ℕ) : bt 0 e = false := by rw [bt_eq]; simp
theorem sub_spec {a b : ℕ} (h : sub a b = true) {e : ℕ} (he : bt a e = true) : bt b e = true := by
  have h' : Nat.land a b = a := Nat.eq_of_beq_eq_true h
  rw [← h', bt_and, Bool.and_eq_true] at he; exact he.2
theorem beq_iff {a b : ℕ} : Nat.beq a b = true ↔ a = b := ⟨Nat.eq_of_beq_eq_true, fun h => h ▸ Nat.beq_refl a⟩
theorem ble_iff {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := ⟨Nat.le_of_ble_eq_true, Nat.ble_eq_true_of_le⟩
theorem blt_iff {a b : ℕ} : Nat.blt a b = true ↔ a < b := by rw [Nat.blt]; exact ble_iff

theorem vx_val {n : ℕ} (h : n < 24) : (vx n).val = n := Nat.mod_eq_of_lt h
theorem vx_fin (i : Label) : vx i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem prod_comm (Z : Config) (i j : Label) : prod Z i j = prod Z j i := real_inner_comm _ _
theorem pr_cp (Z : Config) {a b : ℕ} (ha : a < 24) (hb : b < 24) : pr Z (cp a b) = prod Z (vx a) (vx b) := by
  unfold cp
  cases h : Nat.blt a b with
  | true =>
    show prod Z (vx ((32 * a + b) / 32)) (vx ((32 * a + b) % 32)) = _
    rw [show (32 * a + b) / 32 = a by omega, show (32 * a + b) % 32 = b by omega]
  | false =>
    show prod Z (vx ((32 * b + a) / 32)) (vx ((32 * b + a) % 32)) = _
    rw [show (32 * b + a) / 32 = b by omega, show (32 * b + a) % 32 = a by omega, prod_comm]
theorem cp_inj {a b c d : ℕ} (hb : b < 32) (ha : a < 32) (hc : c < 32) (hd : d < 32) (h : cp a b = cp c d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold cp at h
  cases h1 : Nat.blt a b <;> cases h2 : Nat.blt c d <;> rw [h1, h2] at h <;>
    simp only [cond_true, cond_false] at h
  · have h : 32 * b + a = 32 * d + c := h; omega
  · have h : 32 * b + a = 32 * c + d := h; omega
  · have h : 32 * a + b = 32 * d + c := h; omega
  · have h : 32 * a + b = 32 * c + d := h; omega
theorem cp_comm (a b : ℕ) : cp a b = cp b a := by
  unfold cp
  rcases Nat.lt_trichotomy a b with h | h | h
  · rw [blt_iff.mpr h, show Nat.blt b a = false from Bool.eq_false_iff.mpr fun h' => by have := blt_iff.mp h'; omega]; rfl
  · subst h; rfl
  · rw [blt_iff.mpr h, show Nat.blt a b = false from Bool.eq_false_iff.mpr fun h' => by have := blt_iff.mp h'; omega]; rfl
theorem cp_of_lt {a b : ℕ} (h : a < b) : cp a b = 32 * a + b := by unfold cp; rw [blt_iff.mpr h]; rfl

/-! ### Edges -/
theorem ea_lt (E e : ℕ) : ea E e < 32 := Nat.mod_lt _ (by norm_num)
theorem eb_lt (E e : ℕ) : eb E e < 32 := Nat.mod_lt _ (by norm_num)
theorem edgA_spec (E : ℕ) {i j : ℕ} (hj : j < 32) : adj (edgA E) i j = true ↔
    ∃ e < 66, (ea E e = i ∧ eb E e = j) ∨ (ea E e = j ∧ eb E e = i) := by
  have key : ∀ n, bt (Nat.rec (motive := fun _ => ℕ) 0 (fun e ih => Nat.lor (Nat.lor ih (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (ea E e)) (eb E e))))
      (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (eb E e)) (ea E e)))) n) (32 * i + j) = true ↔
      ∃ e < n, (ea E e = i ∧ eb E e = j) ∨ (ea E e = j ∧ eb E e = i) := by
    intro n
    induction n with
    | zero => simp [bt_zero]
    | succ n ih =>
      show bt (Nat.lor (Nat.lor _ _) _) _ = true ↔ _
      rw [bt_or, bt_or, Bool.or_eq_true, Bool.or_eq_true, ih, bt_one, bt_one]
      have h1 := ea_lt E n; have h2 := eb_lt E n
      show ((_ ∨ 32 * ea E n + eb E n = 32 * i + j) ∨ 32 * eb E n + ea E n = 32 * i + j) ↔ _
      constructor
      · rintro ((⟨e, he, h⟩ | h) | h)
        · exact ⟨e, by omega, h⟩
        · exact ⟨n, by omega, .inl (by omega)⟩
        · exact ⟨n, by omega, .inr (by omega)⟩
      · rintro ⟨e, he, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp he with h' | rfl
        · exact .inl (.inl ⟨e, h', h⟩)
        · rcases h with h | h
          · exact .inl (.inr (by omega))
          · exact .inr (by omega)
  exact key 66
theorem tab_adj (M : ℕ) (i j : Label) : tabOf M i j = adj M i.val j.val := by
  unfold adj; rw [bt_eq]
  show (Pair.adj M i.val).testBit j.val = Nat.testBit M (32 * i.val + j.val)
  have := j.isLt
  rw [Pair.adj, Routing.bytes, Nat.testBit_and, Nat.testBit_shiftRight, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one,
    decide_eq_true (by omega : j.val < 8 * 4), Bool.and_true]
  congr 1; omega

/-- the permutation given by an injective word -/
theorem inj_spec {h : ℕ} (ok : injOK h = true) :
    (∀ i < 24, f5 h i < 24) ∧ ∀ i < 24, ∀ j < 24, f5 h i = f5 h j → i = j := by
  have key := allB_spec ok
  have k1 : ∀ i < 24, f5 h i < 24 := fun i hi => blt_iff.mp ((Bool.and_eq_true _ _).mp (key i hi)).1
  have k2 : ∀ i < 24, ∀ j < i, f5 h i ≠ f5 h j := fun i hi j hj e => by
    have := allB_spec ((Bool.and_eq_true _ _).mp (key i hi)).2 j hj
    rw [beq_iff.mpr e] at this; exact absurd this (by decide)
  refine ⟨k1, fun i hi j hj e => ?_⟩
  rcases Nat.lt_trichotomy i j with h1 | h1 | h1
  · exact absurd e.symm (k2 j hj i h1)
  · exact h1
  · exact absurd e (k2 i hi j h1)
def permFun (h : ℕ) (i : Label) : Label := vx (f5 h i.val)
theorem permFun_val {h : ℕ} (ok : injOK h = true) (i : Label) : (permFun h i).val = f5 h i.val := vx_val ((inj_spec ok).1 _ i.isLt)
theorem permFun_inj {h : ℕ} (ok : injOK h = true) : Function.Injective (permFun h) := fun i j e => by
  have := congrArg Fin.val e
  rw [permFun_val ok, permFun_val ok] at this
  exact Fin.ext ((inj_spec ok).2 _ i.isLt _ j.isLt this)
def permOf (h : ℕ) (ok : injOK h = true) : Equiv.Perm Label :=
  Equiv.ofBijective (permFun h) (Finite.injective_iff_bijective.mp (permFun_inj ok))
theorem permOf_apply {h : ℕ} (ok : injOK h = true) (i : Label) : permOf h ok i = vx (f5 h i.val) := rfl
theorem permOf_vx {h : ℕ} (ok : injOK h = true) {n : ℕ} (hn : n < 24) : permOf h ok (vx n) = vx (f5 h n) := by
  rw [permOf_apply, vx_val hn]

/-- an injective map that sends edges to edges is an automorphism -/
theorem auto_iff (M : Label → Label → Bool) (π : Equiv.Perm Label) (h : ∀ i j, M i j = true → M (π i) (π j) = true) (i j : Label) :
    M (π i) (π j) = M i j := by
  let S : Finset (Label × Label) := univ.filter fun p => M p.1 p.2 = true
  let φ : Label × Label ↪ Label × Label := (Equiv.prodCongr π π).toEmbedding
  have hs : S.map φ ⊆ S := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hp
    exact Finset.mem_filter.mpr ⟨mem_univ _, h _ _ (Finset.mem_filter.mp hq).2⟩
  have he : S.map φ = S := Finset.eq_of_subset_of_card_le hs (by rw [Finset.card_map])
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hm
    have : ((π i, π j) : Label × Label) ∈ S.map φ := by
      rw [he]; exact Finset.mem_filter.mpr ⟨mem_univ _, hm⟩
    obtain ⟨q, hq, e⟩ := Finset.mem_map.mp this
    have e1 : π q.1 = π i := congrArg Prod.fst e
    have e2 : π q.2 = π j := congrArg Prod.snd e
    have := (Finset.mem_filter.mp hq).2
    rwa [π.injective e1, π.injective e2] at this
  · exact h i j

/-- `σ` numbers the vertices of the hull triangulation as in the word `M` -/
def Num {Y : Config} (A : Faceted Y) (M : ℕ) (σ : Equiv.Perm Label) : Prop := ∀ i j, A.tab (σ i) (σ j) = tabOf M i j

theorem edg_spec {A E : ℕ} (ok : edgOK A E = true) : (∀ e < 66, ea E e < eb E e ∧ eb E e < 24) ∧
    ∀ i j : Label, tabOf A i j = true ↔ ∃ e < 66, (ea E e = i.val ∧ eb E e = j.val) ∨ (ea E e = j.val ∧ eb E e = i.val) := by
  rw [edgOK, Bool.and_eq_true] at ok
  refine ⟨fun e he => ?_, fun i j => ?_⟩
  · have := (Bool.and_eq_true _ _).mp (allB_spec ok.2 e he)
    exact ⟨blt_iff.mp this.1, blt_iff.mp this.2⟩
  · rw [tab_adj, beq_iff.mp ok.1]; exact edgA_spec E (by omega)

theorem au_spec {A E : ℕ} {a b : Asg} {x : Au} (he : edgOK A E = true) (ok : auOK E a b x = true) :
    ∃ hi : injOK x.h = true, (∀ i j, tabOf A (permOf x.h hi i) (permOf x.h hi j) = tabOf A i j) ∧
      ∀ e < 66, rg x.he e < 66 ∧ (∀ Z : Config, ed E Z (rg x.he e) = ed E (fun i => Z (permOf x.h hi i)) e) ∧
        bt x.sa e = bt a.s (rg x.he e) ∧ bt x.ba e = bt a.bd (rg x.he e) ∧ bt x.sb e = bt b.s (rg x.he e) ∧ bt x.bb e = bt b.bd (rg x.he e) := by
  rw [auOK, Bool.and_eq_true] at ok
  obtain ⟨hi, ok⟩ := ok
  obtain ⟨hlt, hE⟩ := edg_spec he
  have key : ∀ e < 66, rg x.he e < 66 ∧ ((ea E (rg x.he e) = f5 x.h (ea E e) ∧ eb E (rg x.he e) = f5 x.h (eb E e)) ∨
      (ea E (rg x.he e) = f5 x.h (eb E e) ∧ eb E (rg x.he e) = f5 x.h (ea E e))) := by
    intro e h
    have h1 := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp (allB_spec ok e h)).1
    have h2 := blt_iff.mp h1.1
    refine ⟨h2, ?_⟩
    have h3 := beq_iff.mp h1.2
    have h4 := hlt _ h2
    have h5 := hlt e h
    have i1 := (inj_spec hi).1 (ea E e) (by omega)
    have i2 := (inj_spec hi).1 (eb E e) (by omega)
    rw [show ecode E (rg x.he e) = cp (ea E (rg x.he e)) (eb E (rg x.he e)) from (cp_of_lt h4.1).symm] at h3
    exact cp_inj (by omega) (by omega) (by omega) (by omega) h3
  refine ⟨hi, auto_iff _ _ fun i j hij => ?_, fun e h => ?_⟩
  · obtain ⟨e, h, h'⟩ := (hE i j).mp hij
    obtain ⟨h1, h2⟩ := key e h
    refine (hE _ _).mpr ⟨rg x.he e, h1, ?_⟩
    rw [permOf_apply, permOf_apply]
    have i1 := (inj_spec hi).1 i.val i.isLt
    have i2 := (inj_spec hi).1 j.val j.isLt
    rw [vx_val i1, vx_val i2]
    rcases h' with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1, e2] at h2 <;> tauto
  · obtain ⟨h1, h2⟩ := key e h
    have h5 := hlt e h
    refine ⟨h1, fun Z => ?_, ?_⟩
    · show prod Z _ _ = prod _ _ _
      show _ = inner ℝ (Z (permOf x.h hi (vx (ea E e)))) (Z (permOf x.h hi (vx (eb E e))))
      rw [permOf_vx hi (by omega), permOf_vx hi (by omega)]
      rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; rfl
      · rw [e1, e2]; exact prod_comm ..
    · have h3 := ((Bool.and_eq_true _ _).mp (allB_spec ok e h)).2
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h3
      exact ⟨eq_of_beq h3.1.1, eq_of_beq h3.1.2, eq_of_beq h3.2.1, eq_of_beq h3.2.2⟩
end
end P24.Ang
