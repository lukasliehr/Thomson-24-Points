import P24.AngFitDef
import P24.AngBits

/-! # Soundness of the coverage check, second part: a configuration that fits the masks of a stored case is excluded -/

namespace P24.Ang
open P24 CaseGeometry Finset
open T24.Ang (Box Root)
noncomputable section

/-- The configuration `Z`, whose hull triangulation is the graph of `b` with the same numbers, belongs to the case `b`. -/
structure InBox (b : Box) (Z : Config) : Prop where
  grid : ∀ e < 66, rg b.LO e ≤ 25 ∧ rg b.HI e ≤ 25
  edge : ∀ e < 66, node (rg b.LO e) ≤ ed b.E Z e ∧ ed b.E Z e ≤ node (rg b.HI e)
  strict : ∀ e < 66, rg b.HI e ≤ 7 → ed b.E Z e < 0.54
  hi : ∀ p ∈ b.R.hi10, 0.10 ≤ pr Z p
  lo : ∀ p ∈ b.R.lo10, pr Z p ≤ 0.10
  ex : b.R.ex = [] ∨ ∃ e ∈ b.R.ex, ed b.E Z e < 0.57
  corner : (marks b.R.F = [] ∧ b.R.fix = 0) ∨ ((marks b.R.F).map (ang Z)).sum ≤ 2 * Real.pi - 2.68

/-- if corners are marked, the stored constant is at least `7864 (2π - 2.68) 2^42` -/
def mfixOK (R : Root) : Bool := (marks R.F).isEmpty || Nat.ble 124620623739421076 R.fix
/-- the codes of the extra conditions belong to pairs of labels, and only one of the two lists is used -/
def codesOK (R : Root) : Bool := ((R.hi10 ++ R.lo10).all fun p => Nat.blt (p / 32) 24 && Nat.blt (p % 32) 24) && (R.hi10.isEmpty || R.lo10.isEmpty)
def fixOK (R : Root) : Bool := mfixOK R && codesOK R

/-- A37 with the soundness of the program (C23 to C25, C27, C28): no configuration with `E < U` belongs to a case that passes. -/
def AngSound : Prop := ∀ b : Box, Closed b → fixOK b.R = true → edgOK b.R.A b.E = true → ∀ Y, Low Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label,
  Num A b.R.A σ → ¬InBox b (fun i => Y (σ i))

theorem node_mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ 25) : node i ≤ node j := by
  have key : ∀ j < 26, ∀ i < 26, i ≤ j → grid.getD i 0 ≤ grid.getD j 0 := by decide
  unfold node
  have := key j (by omega) i (by omega) h
  have : ((grid.getD i 0 : ℕ) : ℝ) ≤ (grid.getD j 0 : ℕ) := by exact_mod_cast this
  linarith
theorem node_0 : node 0 = 0.4112 := by norm_num [node, grid]
theorem node_7 : node 7 = 0.54 := by norm_num [node, grid]
theorem node_8 : node 8 = 0.54 := by norm_num [node, grid]
theorem node_9 : node 9 = 0.57 := by norm_num [node, grid]
theorem node_10 : node 10 = 0.60 := by norm_num [node, grid]
theorem node_25 : node 25 = 0.811 := by norm_num [node, grid]

theorem Num.comp {Y : Config} {A : Faceted Y} {M : ℕ} {σ π : Equiv.Perm Label} (h : Num A M σ)
    (hπ : ∀ i j, tabOf M (π i) (π j) = tabOf M i j) : Num A M (π.trans σ) := fun i j => (h (π i) (π j)).trans (hπ i j)

/-- the products of the 66 edges in the numbering `σ` -/
def tt (E : ℕ) (Y : Config) (σ : Equiv.Perm Label) (e : ℕ) : ℝ := ed E (fun i => Y (σ i)) e

section
variable {Y : Config} {A : Faceted Y} {M E X : ℕ} {σ : Equiv.Perm Label}

theorem base_range (h09 : S09) (h11 : S11) (hY : Low Y) (hE : edgOK M E = true) (hσ : Num A M σ) {e : ℕ} (he : e < 66) :
    0.4112 < tt E Y σ e ∧ tt E Y σ e < 0.811 := by
  obtain ⟨hlt, hM⟩ := edg_spec hE
  have h := hlt e he
  have h1 : tabOf M (vx (ea E e)) (vx (eb E e)) = true :=
    (hM _ _).mpr ⟨e, he, .inl ⟨(vx_val (by omega)).symm, (vx_val (by omega)).symm⟩⟩
  refine ⟨((h11 Y hY A).1 _ _ ((hσ _ _).trans h1)), h09 Y hY _ _ (σ.injective.ne fun h' => ?_)⟩
  have := congrArg Fin.val h'
  rw [vx_val (by omega), vx_val (by omega)] at this; omega

/-- two sides of a 3-cycle at a vertex are not both weak -/
theorem weak_pair (h16 : S16) (h17 : S17) (hY : Low Y) (hσ : Num A M σ) {p x y : Label} (h1 : tabOf M p x = true)
    (h2 : tabOf M p y = true) (h3 : tabOf M x y = true) (hw : prod Y (σ p) (σ x) < 0.54) : 0.54 ≤ prod Y (σ p) (σ y) := by
  have sy (i j : Label) : A.tab i j = A.tab j i := A.mask_sym i j
  have ne {i j : Label} (h : A.tab i j = true) : i ≠ j := fun e => by
    subst e; have : A.tab i i = false := A.mask_loop i; rw [this] at h; exact absurd h (by decide)
  have e1 : A.tab (σ p) (σ x) = true := (hσ _ _).trans h1
  have e2 : A.tab (σ p) (σ y) = true := (hσ _ _).trans h2
  have e3 : A.tab (σ x) (σ y) = true := (hσ _ _).trans h3
  have hf : ({σ p, σ x, σ y} : Finset Label) ∈ faces A.mask := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · exact Finset.card_eq_three.mpr ⟨_, _, _, ne e1, ne e2, ne e3, rfl⟩
    · intro i hi j hj hij
      change A.tab i j = true
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
      exacts [(hij rfl).elim, e1, e2, (sy _ _).trans e1, (hij rfl).elim, e3, (sy _ _).trans e2, (sy _ _).trans e3, (hij rfl).elim]
  rcases h17 Y hY A (σ p) (σ x) (σ y) ⟨ne e1, ne e3, (ne e2).symm, h16 Y hY A hf⟩ with h | h
  · linarith
  · exact h

theorem weak_ext (h16 : S16) (h17 : S17) (hY : Low Y) (hE : edgOK M E = true) (hX : extOK M E X = true) (hσ : Num A M σ)
    {e f : ℕ} (he : e < 66) (hw : tt E Y σ e < 0.54) (hf : bt (ext X e) f = true) : 0.54 ≤ tt E Y σ f := by
  have hk : ∃ k < 4, nb X e k = f := by
    unfold ext at hf
    rw [bt_or, bt_or, bt_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, bt_one, bt_one, bt_one, bt_one] at hf
    rcases hf with (h | h) | (h | h)
    exacts [⟨0, by omega, h⟩, ⟨1, by omega, h⟩, ⟨2, by omega, h⟩, ⟨3, by omega, h⟩]
  obtain ⟨k, hk, rfl⟩ := hk
  have h := allB_spec (allB_spec hX e he) k hk
  obtain ⟨hf, h⟩ := (Bool.and_eq_true _ _).mp h
  have hf := blt_iff.mp hf
  obtain ⟨hlt, hM⟩ := edg_spec hE
  have l1 := hlt e he
  have l2 := hlt _ hf
  have t1 : tabOf M (vx (ea E e)) (vx (eb E e)) = true :=
    (hM _ _).mpr ⟨e, he, .inl ⟨(vx_val (by omega)).symm, (vx_val (by omega)).symm⟩⟩
  have t2 : tabOf M (vx (ea E (nb X e k))) (vx (eb E (nb X e k))) = true :=
    (hM _ _).mpr ⟨_, hf, .inl ⟨(vx_val (by omega)).symm, (vx_val (by omega)).symm⟩⟩
  have t1' : tabOf M (vx (eb E e)) (vx (ea E e)) = true :=
    (hM _ _).mpr ⟨e, he, .inr ⟨(vx_val (by omega)).symm, (vx_val (by omega)).symm⟩⟩
  have t2' : tabOf M (vx (eb E (nb X e k))) (vx (ea E (nb X e k))) = true :=
    (hM _ _).mpr ⟨_, hf, .inr ⟨(vx_val (by omega)).symm, (vx_val (by omega)).symm⟩⟩
  have tr {i j : ℕ} (hi : i < 24) (hj : j < 24) (h : adj M i j = true) : tabOf M (vx i) (vx j) = true := by
    rw [tab_adj, vx_val hi, vx_val hj]; exact h
  have hw' : prod Y (σ (vx (ea E e))) (σ (vx (eb E e))) < 0.54 := hw
  have hw'' : prod Y (σ (vx (eb E e))) (σ (vx (ea E e))) < 0.54 := by rw [prod_comm]; exact hw
  show 0.54 ≤ prod Y (σ (vx (ea E (nb X e k)))) (σ (vx (eb E (nb X e k))))
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := weak_pair h16 h17 hY hσ t1 (h1 ▸ t2) (tr (by omega) (by omega) h2) hw'
    rwa [h1] at this
  · rw [prod_comm]
    have := weak_pair h16 h17 hY hσ t1 (h1 ▸ t2') (tr (by omega) (by omega) h2) hw'
    rwa [h1] at this
  · have := weak_pair h16 h17 hY hσ t1' (h1 ▸ t2) (tr (by omega) (by omega) h2) hw''
    rwa [h1] at this
  · rw [prod_comm]
    have := weak_pair h16 h17 hY hσ t1' (h1 ▸ t2') (tr (by omega) (by omega) h2) hw''
    rwa [h1] at this

/-- No configuration satisfies the conditions of a stored case. -/
theorem excl (snd : AngSound) (h09 : S09) (h11 : S11) (hY : Low Y) (hE : edgOK M E = true) (hσ : Num A M σ)
    {b : Box} {m : Bm} (hb : bmOK E b m = true) (hA : b.R.A = M) (hp : Closed b) (hf : fixOK b.R = true) {a₁ b₁ c₁ x₁ y₁ z₁ : ℕ}
    (fit : fitM m a₁ b₁ c₁ x₁ y₁ z₁ = true)
    (ha : ∀ e < 66, bt a₁ e = true → 0.54 ≤ tt E Y σ e) (hb' : ∀ e < 66, bt b₁ e = true → 0.57 ≤ tt E Y σ e)
    (hc : ∀ e < 66, bt c₁ e = true → 0.60 ≤ tt E Y σ e) (hx : ∀ e < 66, bt x₁ e = true → tt E Y σ e < 0.54)
    (hy : ∀ e < 66, bt y₁ e = true → tt E Y σ e ≤ 0.57) (hz : ∀ e < 66, bt z₁ e = true → tt E Y σ e ≤ 0.60)
    (hhi : ∀ p ∈ m.hi, 0.10 ≤ pr (fun i => Y (σ i)) p) (hlo : ∀ p ∈ m.lo, pr (fun i => Y (σ i)) p ≤ 0.10)
    (hex : m.ex = [] ∨ ∃ e ∈ m.ex, tt E Y σ e < 0.57)
    (hcr : m.crn = [] ∨ (m.crn.map (ang fun i => Y (σ i))).sum ≤ 2 * Real.pi - 2.68) : False := by
  simp only [bmOK, Bool.and_eq_true] at hb
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6, h7⟩ := hb
  have h1 : b.E = E := beq_iff.mp h1
  have h3 : b.R.hi10 = m.hi := eq_of_beq h3
  have h4 : b.R.lo10 = m.lo := eq_of_beq h4
  have h5 : b.R.ex = m.ex := eq_of_beq h5
  have h6 : marks b.R.F = m.crn := eq_of_beq h6
  simp only [fitM, Bool.and_eq_true] at fit
  obtain ⟨⟨f1, f2, f3⟩, f4, f5, f6⟩ := fit
  refine snd b hp hf (by rw [hA, h1]; exact hE) Y hY A σ (fun i j => hA ▸ hσ i j) ⟨fun e he => ?_, fun e he => ?_, fun e he h7 => ?_, ?_, ?_, ?_, ?_⟩
  · have h2 := allB_spec h2 e he
    simp only [Bool.and_eq_true, ble_iff] at h2
    refine ⟨h2.1.trans ?_, h2.2.2⟩
    unfold lon
    cases bt m.c e <;> cases bt m.b e <;> cases bt m.a e <;> simp
  · have hr := base_range h09 h11 hY hE hσ he
    have h2 := allB_spec h2 e he
    simp only [Bool.and_eq_true, ble_iff] at h2
    obtain ⟨g1, g2, g3⟩ := h2
    rw [h1]
    show _ ≤ tt E Y σ e ∧ tt E Y σ e ≤ _
    constructor
    · have hl : lon m e ≤ 25 ∧ node (lon m e) ≤ tt E Y σ e := by
        unfold lon
        cases k1 : bt m.c e with
        | true => exact ⟨by simp, by simpa [node_10] using hc e he (sub_spec f3 k1)⟩
        | false =>
          cases k2 : bt m.b e with
          | true =>
            refine ⟨by simp, ?_⟩
            have := sub_spec f2 k2
            rw [bt_or, Bool.or_eq_true] at this
            simp only [cond_false, cond_true, node_9]
            rcases this with h | h
            · exact hb' e he h
            · linarith [hc e he h]
          | false =>
            cases k3 : bt m.a e with
            | true =>
              refine ⟨by simp, ?_⟩
              have := sub_spec f1 k3
              rw [bt_or, bt_or, Bool.or_eq_true, Bool.or_eq_true] at this
              simp only [cond_false, cond_true, node_8]
              rcases this with (h | h) | h
              · exact ha e he h
              · linarith [hb' e he h]
              · linarith [hc e he h]
            | false => exact ⟨by simp, by simpa [node_0] using hr.1.le⟩
      exact (node_mono g1 hl.1).trans hl.2
    · refine le_trans ?_ (node_mono g2 g3)
      unfold hin
      cases k1 : bt m.x e with
      | true => simpa [node_7] using (hx e he (sub_spec f4 k1)).le
      | false =>
        cases k2 : bt m.y e with
        | true =>
          have := sub_spec f5 k2
          rw [bt_or, Bool.or_eq_true] at this
          simp only [cond_false, cond_true, node_9]
          rcases this with h | h
          · linarith [hx e he h]
          · exact hy e he h
        | false =>
          cases k3 : bt m.z e with
          | true =>
            have := sub_spec f6 k3
            rw [bt_or, bt_or, Bool.or_eq_true, Bool.or_eq_true] at this
            simp only [cond_false, cond_true, node_10]
            rcases this with (h | h) | h
            · linarith [hx e he h]
            · linarith [hy e he h]
            · exact hz e he h
          | false => simpa [node_25] using hr.2.le
  · have h2 := allB_spec h2 e he
    simp only [Bool.and_eq_true, ble_iff] at h2
    have h8 := h2.2.1.trans h7
    rw [h1]
    cases k1 : bt m.x e with
    | true => exact hx e he (sub_spec f4 k1)
    | false =>
      exfalso; unfold hin at h8; rw [k1] at h8; revert h8
      cases bt m.y e <;> cases bt m.z e <;> simp
  · rw [h3]; exact hhi
  · rw [h4]; exact hlo
  · rw [h5, h1]; exact hex
  · rw [h6]
    rcases hcr with h | h
    · left; refine ⟨h, ?_⟩
      rw [h] at h7; simpa using beq_iff.mp (by simpa using h7)
    · exact .inr h
end
end
end P24.Ang
