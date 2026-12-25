import P24.AngAllC

/-! # Every cell with two strong sides, in every order of its variables -/
set_option linter.style.longLine false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.One T24.Nodes P24.Curv P24.CaseGeometry Set
open T24.Curv (Iv f13)
noncomputable section

theorem xn_vals : ∀ n < 26, (n ≤ 7 → 4112 ≤ at' X n ∧ at' X n ≤ 5400) ∧ (8 ≤ n → 5400 ≤ at' X n ∧ at' X n ≤ 8110) := by decide +kernel
theorem xn_wk {n : ℕ} (h : n ≤ 7) : Wk (xn n) := by
  have := (xn_vals n (by omega)).1 h
  have a : (4112:ℝ) ≤ at' X n := by exact_mod_cast this.1
  have b : (at' X n : ℝ) ≤ 5400 := by exact_mod_cast this.2
  unfold Wk xn; constructor <;> linarith
theorem xn_st {n : ℕ} (h : 8 ≤ n) (h' : n < 26) : St (xn n) := by
  have := (xn_vals n h').2 h
  have a : (5400:ℝ) ≤ at' X n := by exact_mod_cast this.1
  have b : (at' X n : ℝ) ≤ 8110 := by exact_mod_cast this.2
  unfold St xn; constructor <;> linarith
theorem D4_nodes {a b c : ℕ} (ha : a < 26) (hb : b < 26) (hc : c < 26) (h : (8 ≤ b ∧ 8 ≤ c) ∨ (8 ≤ a ∧ 8 ≤ c) ∨ (8 ≤ a ∧ 8 ≤ b)) : D4 (xn a) (xn b) (xn c) := by
  have s {n : ℕ} (h : n < 26) : 8 ≤ n ∨ n ≤ 7 := by omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases s ha with k | k
    · exact .inl ⟨xn_st k ha, xn_st h1 hb, xn_st h2 hc⟩
    · exact .inr (.inl ⟨xn_wk k, xn_st h1 hb, xn_st h2 hc⟩)
  · rcases s hb with k | k
    · exact .inl ⟨xn_st h1 ha, xn_st k hb, xn_st h2 hc⟩
    · exact .inr (.inr (.inl ⟨xn_st h1 ha, xn_wk k, xn_st h2 hc⟩))
  · rcases s hc with k | k
    · exact .inl ⟨xn_st h1 ha, xn_st h2 hb, xn_st k hc⟩
    · exact .inr (.inr (.inr ⟨xn_st h1 ha, xn_st h2 hb, xn_wk k⟩))
theorem InD_cell {i j l : ℕ} (hi : i < 25) (h7 : i ≠ 7) (hj : 8 ≤ j) (hj' : j < 25) (hl : 8 ≤ l) (hl' : l < 25) : InD (lo3 i j l) (hi3 i j l) := by
  intro x hx y hy z hz
  have st {n : ℕ} {t : ℝ} (h : 8 ≤ n) (h' : n < 25) (ht : t ∈ Icc (xn n) (xn (n+1))) : St t :=
    ⟨(xn_st h (by omega)).1.trans ht.1, ht.2.trans (xn_st (n := n+1) (by omega) (by omega)).2⟩
  have Y := st hj hj' hy
  have Z := st hl hl' hz
  rcases Nat.lt_or_ge i 8 with k | k
  · have a := xn_wk (n := i) (by omega); have b := xn_wk (n := i+1) (by omega)
    exact .inr (.inl ⟨⟨a.1.trans hx.1, hx.2.trans b.2⟩, Y, Z⟩)
  · exact .inl ⟨st k hi hx, Y, Z⟩

/-! ### Values at the nodes -/
theorem nodeR_spec {P Q : Nv} : ∀ (l : List Nv), nodeR P Q l = true → ∀ R ∈ l, T24.Nodes.node P Q R = true
  | [], _, R, h => absurd h (by simp)
  | R' :: l, g, R, h => by
    have g : T24.Curv.both (T24.Nodes.node P Q R') (nodeR P Q l) = true := g
    obtain ⟨g1, g2⟩ := both_iff.mp g
    rcases List.mem_cons.mp h with rfl | h
    · exact g1
    · exact nodeR_spec l g2 R h
theorem nodeS_spec {P : Nv} : ∀ (l : List Nv), nodeS P l = true → ∀ (a b : ℕ) (hb : b < l.length) (hab : a ≤ b), T24.Nodes.node P (l[a]'(by omega)) l[b] = true
  | [], _, a, b, hb, _ => absurd hb (by simp)
  | Q :: l, g, a, b, hb, hab => by
    have g : T24.Curv.both (nodeR P Q (Q :: l)) (nodeS P l) = true := g
    obtain ⟨g1, g2⟩ := both_iff.mp g
    cases a with
    | zero => exact nodeR_spec _ g1 _ (List.getElem_mem hb)
    | succ a =>
      cases b with
      | zero => omega
      | succ b => simpa using nodeS_spec l g2 a b (by simpa using hb) (by omega)
theorem nodeW_spec {P : Nv} {l : List Nv} : ∀ (w : List Nv), nodeW P l w = true → ∀ Q ∈ w, ∀ R ∈ l, T24.Nodes.node P Q R = true
  | [], _, Q, h, _, _ => absurd h (by simp)
  | Q' :: w, g, Q, h, R, hR => by
    have g : T24.Curv.both (nodeR P Q' l) (nodeW P l w) = true := g
    obtain ⟨g1, g2⟩ := both_iff.mp g
    rcases List.mem_cons.mp h with rfl | h
    · exact nodeR_spec l g1 R hR
    · exact nodeW_spec w g2 Q h R hR
theorem nva_w {n : ℕ} (h : n < 8) : nva n ∈ weakV := by
  have l : weakV.length = 8 := rfl
  unfold nva nvL
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append, l]; omega), List.getElem_append_left (by omega)]; exact List.getElem_mem _
theorem nva_s {n : ℕ} (h : 8 ≤ n) (h' : n < 26) : ∃ hk : n - 8 < strongV.length, nva n = strongV[n-8] := by
  have l : weakV.length = 8 := rfl
  have l' : strongV.length = 18 := rfl
  refine ⟨by omega, ?_⟩
  unfold nva nvL
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append, l, l']; omega), List.getElem_append_right (by omega)]; rfl
theorem nva_s' {n : ℕ} (h : 8 ≤ n) (h' : n < 26) : nva n ∈ strongV := by
  obtain ⟨hk, e⟩ := nva_s h h'; rw [e]; exact List.getElem_mem hk
theorem node_all {n q r : ℕ} (hn : n < 26) (hq : q < 26) (hr : r < 26) (h : (8 ≤ q ∧ 8 ≤ r) ∨ (8 ≤ n ∧ 8 ≤ r) ∨ (8 ≤ n ∧ 8 ≤ q)) : NodeOK n q r := by
  have ss {q r : ℕ} (hq : q < 26) (hr : r < 26) (a : 8 ≤ q) (b : 8 ≤ r) (hqr : q ≤ r) : NodeOK n q r := by
    refine node_sound hn hq hr (D4_nodes hn hq hr (.inl ⟨a, b⟩)) ?_
    have g : nodeS (nva n) strongV = true := by
      rcases Nat.lt_or_ge n 8 with k | k
      · exact tables_ok.2.1 _ (nva_w k)
      · exact (tables_ok.2.2.1 _ (nva_s' k hn)).1
    obtain ⟨k1, e1⟩ := nva_s a hq
    obtain ⟨k2, e2⟩ := nva_s b hr
    rw [e1, e2]; exact nodeS_spec _ g _ _ k2 (by omega)
  have ws {q r : ℕ} (hq : q < 8) (hr : r < 26) (a : 8 ≤ n) (b : 8 ≤ r) : NodeOK n q r :=
    node_sound hn (by omega) hr (D4_nodes hn (by omega) hr (.inr (.inl ⟨a, b⟩))) (nodeW_spec _ (tables_ok.2.2.1 _ (nva_s' a hn)).2 _ (nva_w hq) _ (nva_s' b hr))
  rcases Nat.lt_or_ge q 8 with k | k
  · exact ws k hr (by omega) (by omega)
  · rcases Nat.lt_or_ge r 8 with k' | k'
    · exact (ws k' hq (by omega) k).symm
    · rcases le_total q r with c | c
      · exact ss hq hr k k' c
      · exact (ss hr hq k' k c).symm

/-- everything about one cell -/
structure CellT (i j l : ℕ) : Prop where
  a : CellV i j l
  b : CellV j l i
  c : CellV l i j
  s : CellS i j l
theorem CellT.rot {i j l : ℕ} (h : CellT i j l) : CellT j l i := ⟨h.b, h.c, h.a, h.s.rot⟩
theorem CellT.swap {i j l : ℕ} (h : CellT i j l) : CellT i l j := ⟨h.a.swap, h.c.swap, h.b.swap, h.s.swap⟩

theorem cell_t {i j l : ℕ} (hi : i < 25) (h7 : i ≠ 7) (hj : 8 ≤ j) (hij : i ≤ j) (hjl : j ≤ l) (hl : l < 25) : CellT i j l := by
  obtain ⟨h, g⟩ := cel_all hi h7 hj hij hjl hl
  obtain ⟨mi, ei⟩ := nda_mem i hi h7
  obtain ⟨mj, ej⟩ := nda_mem j (by omega) (by omega)
  obtain ⟨ml, el'⟩ := nda_mem l hl (by omega)
  have d := InD_cell hi h7 hj (by omega) (by omega : 8 ≤ l) hl
  unfold cellN at g; beta_reduce at g
  obtain ⟨g0, g⟩ := both_iff.mp g
  obtain ⟨g1, g⟩ := both_iff.mp g
  obtain ⟨g2, g3⟩ := both_iff.mp g
  obtain ⟨c1, c2, c3⟩ := cell_real mi mj ml g0 (by rw [ei, ej, el']; exact d)
  have nd {a b c : ℕ} (h : (a < 25 ∧ b < 25 ∧ c < 25) ∧ ((8 ≤ b ∧ 8 ≤ c) ∨ (8 ≤ a ∧ 8 ≤ c) ∨ (8 ≤ a ∧ 8 ≤ b))) : AllN NodeOK a b c := fun a' b' c' h1 h2 h3 =>
    node_all (by omega) (by omega) (by omega) (by omega)
  have A := own_cell mi mj ml c1 g1 (by omega) (nd (by omega))
  have B := own_cell mj ml mi c2 g2 (by omega) (nd (by omega))
  have C := own_cell ml mi mj c3 g3 (by omega) (nd (by omega))
  have q1 := (quad_real mi).1; have q2 := (quad_real mj).1; have q3 := (quad_real ml).1
  have o1 := (ivr mi).2.2.2.2.2.2.le; have o2 := (ivr mj).2.2.2.2.2.2.le; have o3 := (ivr ml).2.2.2.2.2.2.le
  have n1 := c1.conc; have n2 := c2.conc; have n3 := c3.conc
  rw [ei, ej, el'] at A B C n1 n2 n3
  rw [ei] at q1 o1; rw [ej] at q2 o2; rw [el'] at q3 o3
  refine ⟨A, B, C, fun u v w pu pv pw => ?_⟩
  have t := chord_cr (Bd_sum d (fun x hx y hy z hz => n1 x hx y hy z hz) (fun x hx y hy z hz => n2 y hy z hz x hx) (fun x hx y hy z hz => n3 z hz x hx y hy)) o1 o2 o3 pu pv pw
  have m := cr_mono (i := i) (j := j) (l := l) pu pv pw (F := fun a b c => tv a b c + tv b c a + tv c a b) (G := fun a b c => 2^39 * Sa (xn a) (xn b) (xn c)) fun a b c ha hb hc => by
    have k1 := (node_all (n := a) (q := b) (r := c) (by omega) (by omega) (by omega) (by omega)).1
    have k2 := (node_all (n := b) (q := c) (r := a) (by omega) (by omega) (by omega) (by omega)).1
    have k3 := (node_all (n := c) (q := a) (r := b) (by omega) (by omega) (by omega) (by omega)).1
    show tv a b c + tv b c a + tv c a b ≤ 2^39 * (angle (xn a) (xn b) (xn c) + angle (xn b) (xn c) (xn a) + angle (xn c) (xn a) (xn b))
    linarith
  rw [cr_mul] at m
  have r (N : ℝ) (D : ℝ) (u : ℝ) : -N / 2 * (D^2 * (u * (1 - u))) = -(N * D^2 * qd u / 8) := by unfold qd; ring
  rw [r, r, r] at t
  have q1 := mul_le_mul_of_nonneg_left q1 pu.q0
  have q2 := mul_le_mul_of_nonneg_left q2 pv.q0
  have q3 := mul_le_mul_of_nonneg_left q3 pw.q0
  linarith

/-- the order of the variables does not matter -/
theorem cell_any {i j l : ℕ} (hi : i < 25) (h7 : i ≠ 7) (hj : 8 ≤ j) (hj' : j < 25) (hl : 8 ≤ l) (hl' : l < 25) : CellT i j l := by
  rcases le_total i j with a | a <;> rcases le_total j l with b | b <;> rcases le_total i l with c | c
  · exact cell_t hi h7 hj a b hl'
  · exact cell_t hi h7 hj a b hl'
  · exact (cell_t hi h7 hl c b hj').swap
  · exact (cell_t (i := l) (j := i) (l := j) hl' (by omega) (by omega) c a hj').rot
  · exact (cell_t (i := j) (j := i) (l := l) hj' (by omega) (by omega) a c hl').swap.rot.rot
  · exact (cell_t (i := j) (j := l) (l := i) hj' (by omega) hl b c hi).rot.rot
  · exact (cell_t (i := l) (j := j) (l := i) hl' (by omega) hj b a hi).swap.rot
  · exact (cell_t (i := l) (j := j) (l := i) hl' (by omega) hj b a hi).swap.rot
end
end P24.Ang
