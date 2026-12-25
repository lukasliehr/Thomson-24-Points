import P24.AngExcl
import P24.AngSum

/-! # Soundness of the coverage check, third part: one of the two assignments has long sides, and its corners are bounded -/

namespace P24.Ang
open P24 CaseGeometry Finset
open T24.Ang (Box Root)
noncomputable section

theorem zip_spec {α β : Type} {p : α → β → Bool} : ∀ {l : List α} {m : List β}, zipAll p l m = true →
    (∀ x ∈ l, ∃ y ∈ m, p x y = true) ∧ ∀ y ∈ m, ∃ x ∈ l, p x y = true
  | [], [], _ => ⟨by simp, by simp⟩
  | [], _ :: _, h => absurd h (by simp [zipAll])
  | _ :: _, [], h => absurd h (by simp [zipAll])
  | x :: l, y :: m, h => by
    have h' : (p x y && zipAll p l m) = true := h
    rw [Bool.and_eq_true] at h'
    obtain ⟨a, b⟩ := zip_spec h'.2
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨y, by simp, h'.1⟩
      · obtain ⟨w, hw, e⟩ := a z hz; exact ⟨w, by simp [hw], e⟩
    · rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨x, by simp, h'.1⟩
      · obtain ⟨w, hw, e⟩ := b z hz; exact ⟨w, by simp [hw], e⟩
theorem look_spec {G : Gr} {t : ℕ} {f : Au → Bm → Bool} (h : look G t f = true) : ∃ u ∈ G.aut, ∃ m ∈ G.bms, f u m = true := by
  unfold look at h
  cases h1 : G.aut[by8 t 0]? with
  | none => rw [h1] at h; exact absurd h (by simp)
  | some u =>
    cases h2 : G.bms[by8 t 1]? with
    | none => rw [h1, h2] at h; exact absurd h (by simp)
    | some m => rw [h1, h2] at h; exact ⟨u, List.mem_of_getElem? h1, m, List.mem_of_getElem? h2, h⟩
theorem isEmpty_iff' {l : List ℕ} : l.isEmpty = true ↔ l = [] := List.isEmpty_iff

theorem or_sp {a b e : ℕ} (h : bt (Nat.lor a b) e = true) : bt a e = true ∨ bt b e = true := by
  rw [bt_or, Bool.or_eq_true] at h; exact h
theorem one_sp {k e : ℕ} (h : bt (Nat.shiftLeft 1 k) e = true) : k = e := (bt_one k e).mp h
theorem zero_sp {e : ℕ} (h : bt 0 e = true) : False := by rw [bt_zero] at h; exact absurd h (by decide)

theorem ang_mvc (Z : Config) {h c : ℕ} (ok : injOK h = true) (h1 : c / 1024 < 24) (h2 : c / 32 % 32 < 24) (h3 : c % 32 < 24) :
    ang Z (mvc h c) = ang (fun i => Z (permOf h ok i)) c := by
  have i1 := (inj_spec ok).1 _ h1; have i2 := (inj_spec ok).1 _ h2; have i3 := (inj_spec ok).1 _ h3
  have e : mvc h c = 1024 * f5 h (c / 1024) + cp (f5 h (c / 32 % 32)) (f5 h (c % 32)) := rfl
  have r : ang (fun i => Z (permOf h ok i)) c = angle (prod Z (vx (f5 h (c / 32 % 32))) (vx (f5 h (c % 32))))
      (prod Z (vx (f5 h (c / 1024))) (vx (f5 h (c / 32 % 32)))) (prod Z (vx (f5 h (c / 1024))) (vx (f5 h (c % 32)))) := by
    unfold ang
    show angle (prod Z (permOf h ok _) (permOf h ok _)) (prod Z (permOf h ok _) (permOf h ok _)) (prod Z (permOf h ok _) (permOf h ok _)) = _
    rw [permOf_vx ok h1, permOf_vx ok h2, permOf_vx ok h3]
  rw [r, e]; exact ang_code Z (by omega) (by omega)
theorem pr_mv (Z : Config) {h c : ℕ} (ok : injOK h = true) (h2 : c / 32 < 24) (h3 : c % 32 < 24) :
    pr Z (mv h c) = pr (fun i => Z (permOf h ok i)) c := by
  have i2 := (inj_spec ok).1 _ h2; have i3 := (inj_spec ok).1 _ h3
  show pr Z (cp (f5 h (c / 32)) (f5 h (c % 32))) = _
  rw [pr_cp Z i2 i3, ← permOf_vx ok h2, ← permOf_vx ok h3]; rfl

/-- everything that is known about one of the seven graphs and a configuration on it -/
structure Ctx (Y : Config) (A : Faceted Y) (G : Gr) (bs : List Box) (σ : Equiv.Perm Label) : Prop where
  snd : AngSound
  h09 : S09
  h11 : S11
  h16 : S16
  h17 : S17
  hY : Low Y
  ok : grOK G bs = true
  hp : ∀ b ∈ bs, b.R.A = G.A ∧ Closed b ∧ fixOK b.R = true
  hσ : Num A G.A σ

namespace Ctx
variable {Y : Config} {A : Faceted Y} {G : Gr} {bs : List Box} {σ : Equiv.Perm Label} (c : Ctx Y A G bs σ)
include c

theorem parts : edgOK G.A G.E = true ∧ extOK G.A G.E G.ext = true ∧ (∀ u ∈ G.aut, auOK G.E G.a G.b u = true) ∧
    asgOK G.A G.E G.a = true ∧ asgOK G.A G.E G.b = true ∧ zipAll (bmOK G.E) bs G.bms = true ∧ (∀ m ∈ G.bms, codOK m = true) ∧
    exOK G.a G.b = true ∧ exOK G.b G.a = true ∧ (G.single = true → G.a.s = G.b.s) ∧ ok1 G = true ∧ ok2 G = true ∧
    okA G true = true ∧ okA G false = true := by
  have h := c.ok
  simp only [grOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3, h4, h5⟩, ⟨h6, h7⟩, ⟨h8, h9⟩, h10⟩, ⟨h11, h12⟩, h13, h14⟩ := h
  refine ⟨h1, h2, List.all_eq_true.mp h3, h4, h5, h6, List.all_eq_true.mp h7, h8, h9, fun hs => ?_, h11, h12, h13, h14⟩
  rw [hs] at h10; exact beq_iff.mp (by simpa using h10)

/-- the products of the edges -/
abbrev T (_ : Ctx Y A G bs σ) (e : ℕ) : ℝ := tt G.E Y σ e

/-- A stored case, moved by an automorphism, excludes the configuration. -/
theorem kill {u : Au} {m : Bm} (hu : u ∈ G.aut) (hm : m ∈ G.bms) {a₁ b₁ c₁ x₁ y₁ z₁ : ℕ} (fit : fitM m a₁ b₁ c₁ x₁ y₁ z₁ = true)
    (ha : ∀ e < 66, rg u.he e < 66 → bt a₁ e = true → 0.54 ≤ c.T (rg u.he e))
    (hb : ∀ e < 66, rg u.he e < 66 → bt b₁ e = true → 0.57 ≤ c.T (rg u.he e))
    (hc : ∀ e < 66, rg u.he e < 66 → bt c₁ e = true → 0.60 ≤ c.T (rg u.he e))
    (hx : ∀ e < 66, rg u.he e < 66 → bt x₁ e = true → c.T (rg u.he e) < 0.54)
    (hy : ∀ e < 66, rg u.he e < 66 → bt y₁ e = true → c.T (rg u.he e) ≤ 0.57)
    (hz : ∀ e < 66, rg u.he e < 66 → bt z₁ e = true → c.T (rg u.he e) ≤ 0.60)
    (hhi : ∀ p ∈ m.hi, 0.10 ≤ pr (fun i => Y (σ i)) (mv u.h p)) (hlo : ∀ p ∈ m.lo, pr (fun i => Y (σ i)) (mv u.h p) ≤ 0.10)
    (hex : m.ex = [] ∨ ∃ e ∈ m.ex, e < 66 ∧ c.T (rg u.he e) < 0.57)
    (hcr : m.crn = [] ∨ (m.crn.map fun k => ang (fun i => Y (σ i)) (mvc u.h k)).sum ≤ 2 * Real.pi - 2.68) : False := by
  obtain ⟨p1, p2, p3, -, -, p6, p7, -⟩ := c.parts
  obtain ⟨hi, au, ae⟩ := au_spec p1 (p3 u hu)
  obtain ⟨b, hb', hbm⟩ := (zip_spec p6).2 m hm
  obtain ⟨q1, q2, q3⟩ := c.hp b hb'
  have q := p7 m hm
  simp only [codOK, Bool.and_eq_true, List.all_eq_true, blt_iff] at q
  obtain ⟨⟨k1, k2⟩, k3⟩ := q
  have ht (e : ℕ) (he : e < 66) : tt G.E Y ((permOf u.h hi).trans σ) e = c.T (rg u.he e) := ((ae e he).2.1 (fun i => Y (σ i))).symm
  have hZ : (fun i => Y (((permOf u.h hi).trans σ) i)) = fun i => (fun j => Y (σ j)) (permOf u.h hi i) := rfl
  refine excl c.snd c.h09 c.h11 c.hY p1 (c.hσ.comp au) hbm q1 q2 q3 fit ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro e he h; rw [ht e he]; exact ha e he (ae e he).1 h
  · intro e he h; rw [ht e he]; exact hb e he (ae e he).1 h
  · intro e he h; rw [ht e he]; exact hc e he (ae e he).1 h
  · intro e he h; rw [ht e he]; exact hx e he (ae e he).1 h
  · intro e he h; rw [ht e he]; exact hy e he (ae e he).1 h
  · intro e he h; rw [ht e he]; exact hz e he (ae e he).1 h
  · intro p hp; have h := hhi p hp; rw [pr_mv (fun j => Y (σ j)) hi (k1 p hp).1 (k1 p hp).2] at h; exact h
  · intro p hp; have h := hlo p hp; rw [pr_mv (fun j => Y (σ j)) hi (k2 p hp).1 (k2 p hp).2] at h; exact h
  · rcases hex with h | ⟨e, h1, h2, h3⟩
    · exact .inl h
    · exact .inr ⟨e, h1, by rw [ht e h2]; exact h3⟩
  · rcases hcr with h | h
    · exact .inl h
    · right; rw [hZ]
      have hc3 : ∀ k ∈ m.crn, ang (fun i => (fun j => Y (σ j)) (permOf u.h hi i)) k = ang (fun i => Y (σ i)) (mvc u.h k) := fun k hk => by
        have q1 : k / 1024 < 24 := (k3 k hk).1
        have q2 : k / 32 % 32 < 24 := (k3 k hk).2.1
        have q3 : k % 32 < 24 := (k3 k hk).2.2
        exact (ang_mvc (fun j => Y (σ j)) hi q1 q2 q3).symm
      have : m.crn.map (ang fun i => (fun j => Y (σ j)) (permOf u.h hi i)) = m.crn.map fun k => ang (fun i => Y (σ i)) (mvc u.h k) :=
        List.map_congr_left fun k hk => hc3 k hk
      rw [this]; exact h

/-- the neighbours of a weak edge are strong, moved by an automorphism -/
theorem weakA {u : Au} (hu : u ∈ G.aut) {k : ℕ} (hk : k < 66) (hw : c.T (rg u.he k) < 0.54) :
    ∀ e < 66, bt (ext G.ext k) e = true → 0.54 ≤ c.T (rg u.he e) := by
  obtain ⟨p1, p2, p3, -⟩ := c.parts
  obtain ⟨hi, au, ae⟩ := au_spec p1 (p3 u hu)
  have ht (e : ℕ) (he : e < 66) : tt G.E Y ((permOf u.h hi).trans σ) e = c.T (rg u.he e) := ((ae e he).2.1 (fun i => Y (σ i))).symm
  intro e he h
  rw [← ht e he]
  exact weak_ext c.h16 c.h17 c.hY p1 p2 (c.hσ.comp au) hk (by rw [ht k hk]; exact hw) h
theorem weak0 {k f : ℕ} (hk : k < 66) (hw : c.T k < 0.54) (h : bt (ext G.ext k) f = true) : 0.54 ≤ c.T f :=
  weak_ext c.h16 c.h17 c.hY c.parts.1 c.parts.2.1 c.hσ hk hw h
theorem masks {u : Au} (hu : u ∈ G.aut) {e : ℕ} (he : e < 66) : bt (u.sa) e = bt G.a.s (rg u.he e) ∧ bt u.ba e = bt G.a.bd (rg u.he e) ∧
    bt u.sb e = bt G.b.s (rg u.he e) ∧ bt u.bb e = bt G.b.bd (rg u.he e) := by
  obtain ⟨p1, p2, p3, -⟩ := c.parts
  obtain ⟨hi, au, ae⟩ := au_spec p1 (p3 u hu)
  exact (ae e he).2.2
theorem mask_s {u : Au} (hu : u ∈ G.aut) (w : Bool) {e : ℕ} (he : e < 66) : bt (u.s w) e = bt (G.as w).s (rg u.he e) := by
  cases w
  · exact (c.masks hu he).2.2.1
  · exact (c.masks hu he).1
theorem mask_bd {u : Au} (hu : u ∈ G.aut) (w : Bool) {e : ℕ} (he : e < 66) : bt (u.bd w) e = bt (G.as w).bd (rg u.he e) := by
  cases w
  · exact (c.masks hu he).2.2.2
  · exact (c.masks hu he).2.1
theorem mask_c {u : Au} (hu : u ∈ G.aut) {e : ℕ} (he : e < 66) : bt (Nat.land u.sa u.sb) e = bt G.C (rg u.he e) := by
  unfold Gr.C; rw [bt_and, bt_and, (c.masks hu he).1, (c.masks hu he).2.2.1]

omit c in
theorem bare_spec {m : Bm} (h : bare m = true) : m.hi = [] ∧ m.lo = [] ∧ m.ex = [] ∧ m.crn = [] := by
  simp only [bare, Bool.and_eq_true, List.isEmpty_iff] at h; exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩

/-- the common sides are strong -/
theorem common {e : ℕ} (he : e < 66) (hC : bt G.C e = true) : 0.54 ≤ c.T e := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, o1, -⟩ := c.parts
  by_contra hw; push Not at hw
  have h := allB_spec o1 e he
  rw [hC] at h
  obtain ⟨u, hu, m, hm, h⟩ := look_spec (by simpa [chk1] using h)
  simp only [Bool.and_eq_true, beq_iff, blt_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := bare_spec h3
  refine c.kill hu hm h2 (fun e' he' _ h => ?_) (fun e' _ _ h => ?_) (fun e' _ _ h => ?_) (fun e' _ _ h => ?_) (fun e' _ _ h => ?_)
    (fun e' _ _ h => ?_) (by simp [b1]) (by simp [b2]) (.inl b3) (.inl b4)
  · exact c.weakA hu h4 (by rw [h1]; exact hw) e' he' h
  · exact (zero_sp h).elim
  · exact (zero_sp h).elim
  · have h := one_sp h; rw [← h, h1]; exact hw
  · exact (zero_sp h).elim
  · exact (zero_sp h).elim

/-- all sides of an assignment are strong -/
def St (_ : Ctx Y A G bs σ) (w : Bool) : Prop := ∀ e < 66, bt (G.as w).s e = true → 0.54 ≤ tt G.E Y σ e

omit c in
theorem ex_spec {a b : Asg} (h : exOK a b = true) {e : ℕ} (he : e < 66) (h1 : bt a.s e = false) (h2 : bt b.s e = true) : e ∈ a.ex := by
  have := allB_spec h e he
  rw [h1, h2] at this
  exact List.elem_iff.mp (by simpa using this)

theorem exists_strong : c.St true ∨ c.St false := by
  by_contra hcon
  simp only [St, not_or, not_forall, not_le] at hcon
  obtain ⟨⟨f, hf, sf, wf⟩, e, he, se, we⟩ := hcon
  obtain ⟨-, -, -, -, -, -, -, x1, x2, -, -, o2, -⟩ := c.parts
  have sf : bt G.a.s f = true := sf
  have se : bt G.b.s e = true := se
  have sf' : bt G.b.s f = false := by
    cases h : bt G.b.s f with
    | false => rfl
    | true => exact absurd (c.common hf (by unfold Gr.C; rw [bt_and, sf, h]; rfl)) (not_le.mpr wf)
  have se' : bt G.a.s e = false := by
    cases h : bt G.a.s e with
    | false => rfl
    | true => exact absurd (c.common he (by unfold Gr.C; rw [bt_and, se, h]; rfl)) (not_le.mpr we)
  have he' := ex_spec x1 he se' se
  have hf' := ex_spec x2 hf sf' sf
  have h := List.all_eq_true.mp (List.all_eq_true.mp o2 e he') f hf'
  rw [chk2, Bool.or_eq_true] at h
  rcases h with h | h
  · exact absurd (c.weak0 he we h) (not_le.mpr wf)
  obtain ⟨u, hu, m, hm, h⟩ := look_spec h
  simp only [Bool.and_eq_true, beq_iff, blt_iff] at h
  obtain ⟨⟨h1, h1'⟩, ⟨h4, h4'⟩, h2, h3⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := bare_spec h3
  refine c.kill hu hm h2 (fun e' he' hr h => ?_) (fun e' _ _ h => ?_) (fun e' _ _ h => ?_) (fun e' _ _ h => ?_) (fun e' _ _ h => ?_)
    (fun e' _ _ h => ?_) (by simp [b1]) (by simp [b2]) (.inl b3) (.inl b4)
  · replace h := (or_sp h).imp_left or_sp
    rcases h with (h | h) | h
    · rw [c.mask_c hu he'] at h; exact c.common hr h
    · exact c.weakA hu h4 (by rw [h1]; exact we) e' he' h
    · exact c.weakA hu h4' (by rw [h1']; exact wf) e' he' h
  · exact (zero_sp h).elim
  · exact (zero_sp h).elim
  · replace h := (or_sp h).imp one_sp one_sp
    rcases h with h | h
    · rw [← h, h1]; exact we
    · rw [← h, h1']; exact wf
  · exact (zero_sp h).elim
  · exact (zero_sp h).elim

theorem okA_parts (w : Bool) : zipAll (chk3 G w) (G.as w).mks (G.as w).h3 = true ∧
    (∀ e < 66, bt (G.as w).bd e = true → chk4 G w e (hn (G.as w).h4 e) = true) ∧
    (∀ e < 66, bt G.C e = true → bt (G.as w).bd e = false → chk6 G w e (hn (G.as w).h6 e) = true) ∧
    (G.single = false → zipAll (fun e o => chk5 G w o (hn (G.as w).h5 e)) (G.as w).eR (G.as w).ops = true ∧
      ∀ e < 66, bt (G.as w).s e = true → bt G.C e = false → bt (G.as w).bd e = false → chk7 G w e (hn (G.as w).h7 e) = true) := by
  have h : okA G w = true := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h1, h2⟩ := c.parts
    cases w
    exacts [h2, h1]
  simp only [okA, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  refine ⟨h1, fun e he hb => ?_, fun e he hC hb => ?_, fun hs => ?_⟩
  · have := allB_spec h2 e he; rw [hb] at this; simpa using this
  · have := allB_spec h3 e he; rw [hC, hb] at this; simpa using this
  · rw [hs, Bool.false_or, Bool.and_eq_true] at h4
    refine ⟨h4.1, fun e he h5 h6 h7 => ?_⟩
    have := allB_spec h4.2 e he; rw [h5, h6, h7] at this; simpa using this

variable {w : Bool}
/-- the boundary sides are at least `.60` -/
theorem bdry (hs : c.St w) {e : ℕ} (he : e < 66) (hb : bt (G.as w).bd e = true) : 0.60 ≤ c.T e := by
  by_contra hw; push Not at hw
  obtain ⟨u, hu, m, hm, h⟩ := look_spec ((c.okA_parts w).2.1 e he hb)
  simp only [Bool.and_eq_true, beq_iff, blt_iff] at h
  obtain ⟨⟨h1, h4⟩, h2, h3⟩ := h
  obtain ⟨b1, b2, b3, b4⟩ := bare_spec h3
  refine c.kill hu hm h2 (fun e' he' hr h => ?_) (fun e' _ _ h => ?_) (fun e' _ _ h => ?_) (fun e' _ _ h => ?_) (fun e' _ _ h => ?_)
    (fun e' _ _ h => ?_) (by simp [b1]) (by simp [b2]) (.inl b3) (.inl b4)
  · rw [c.mask_s hu w he'] at h; exact hs _ hr h
  · exact (zero_sp h).elim
  · exact (zero_sp h).elim
  · exact (zero_sp h).elim
  · exact (zero_sp h).elim
  · have h := one_sp h; rw [← h, h1]; exact hw.le

/-- the common sides are at least `.57` -/
theorem common57 (hs : c.St w) {e : ℕ} (he : e < 66) (hC : bt G.C e = true) : 0.57 ≤ c.T e := by
  cases hb : bt (G.as w).bd e with
  | true => linarith [c.bdry hs he hb]
  | false =>
    by_contra hw; push Not at hw
    obtain ⟨u, hu, m, hm, h⟩ := look_spec ((c.okA_parts w).2.2.1 e he hC hb)
    simp only [Bool.and_eq_true, beq_iff, blt_iff] at h
    obtain ⟨⟨h1, h4⟩, h2, h3⟩ := h
    obtain ⟨b1, b2, b3, b4⟩ := bare_spec h3
    refine c.kill hu hm h2 (fun e' he' hr h => ?_) (fun e' _ _ h => ?_) (fun e' he' hr h => ?_) (fun e' _ _ h => ?_) (fun e' _ _ h => ?_)
      (fun e' _ _ h => ?_) (by simp [b1]) (by simp [b2]) (.inl b3) (.inl b4)
    · rw [c.mask_s hu w he'] at h; exact hs _ hr h
    · exact (zero_sp h).elim
    · rw [c.mask_bd hu w he'] at h; exact c.bdry hs hr h
    · exact (zero_sp h).elim
    · have h := one_sp h; rw [← h, h1]; exact hw.le
    · exact (zero_sp h).elim

/-- the opposite pairs of the quadrilaterals are at least `.10` -/
theorem opp (hs : c.St w) (hn : G.single = false) {o : ℕ} (ho : o ∈ (G.as w).ops) : 0.10 ≤ pr (fun i => Y (σ i)) o := by
  by_contra hw; push Not at hw
  obtain ⟨r, -, h⟩ := (zip_spec ((c.okA_parts w).2.2.2 hn).1).2 o ho
  obtain ⟨u, hu, m, hm, h⟩ := look_spec h
  simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, beq_iff] at h
  obtain ⟨h2, ⟨b1, b3, b4⟩, h5⟩ := h
  refine c.kill hu hm h2 (fun e' he' hr h => ?_) (fun e' _ _ h => ?_) (fun e' he' hr h => ?_) (fun e' _ _ h => ?_) (fun e' _ _ h => ?_)
    (fun e' _ _ h => ?_) (by simp [b1]) (fun p hp => ?_) (.inl b3) (.inl b4)
  · rw [c.mask_s hu w he'] at h; exact hs _ hr h
  · exact (zero_sp h).elim
  · rw [c.mask_bd hu w he'] at h; exact c.bdry hs hr h
  · exact (zero_sp h).elim
  · exact (zero_sp h).elim
  · exact (zero_sp h).elim
  · rw [h5 p hp]; exact hw.le

/-- a side below `.57` forces the sides of the other assignment above `.57` -/
theorem other (hs : c.St w) (hn : G.single = false) {e : ℕ} (he : e < 66) (h1 : bt (G.as w).s e = true) (h2 : bt G.C e = false)
    (h3 : bt (G.as w).bd e = false) (hw : c.T e < 0.57) : ∀ g ∈ (G.as w).ex, 0.57 ≤ c.T g := by
  intro g hg; by_contra hw'; push Not at hw'
  obtain ⟨u, hu, m, hm, h⟩ := look_spec (((c.okA_parts w).2.2.2 hn).2 e he h1 h2 h3)
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.isEmpty_iff, List.all_eq_true, List.any_eq_true, beq_iff, blt_iff, List.elem_iff] at h
  obtain ⟨⟨k1, k4⟩, k2, ⟨b2, b4⟩, k5, k6⟩ := h
  refine c.kill hu hm k2 (fun e' he' hr h => ?_) (fun e' he' hr h => ?_) (fun e' he' hr h => ?_) (fun e' _ _ h => ?_) (fun e' _ _ h => ?_)
    (fun e' _ _ h => ?_) (fun p hp => c.opp hs hn (k5 p hp)) (by simp [b2]) ?_ (.inl b4)
  · rw [c.mask_s hu w he'] at h; exact hs _ hr h
  · rw [c.mask_c hu he'] at h; exact c.common57 hs hr h
  · rw [c.mask_bd hu w he'] at h; exact c.bdry hs hr h
  · exact (zero_sp h).elim
  · have h := one_sp h; rw [← h, k1]; exact hw.le
  · exact (zero_sp h).elim
  · rcases k6 with k6 | k6
    · exact .inl k6
    · obtain ⟨g', h1, h2, h3⟩ := k6 g hg
      exact .inr ⟨g', h1, h2, by rw [h3]; exact hw'⟩

/-- **D19.** One assignment has all sides at least `.57` and its boundary sides at least `.60`. -/
theorem good : ∃ w, (∀ e < 66, bt (G.as w).s e = true → 0.57 ≤ c.T e) ∧ ∀ e < 66, bt (G.as w).bd e = true → 0.60 ≤ c.T e := by
  obtain ⟨w, hs⟩ : ∃ w, c.St w := by
    rcases c.exists_strong with h | h
    exacts [⟨_, h⟩, ⟨_, h⟩]
  by_cases hall : ∀ e < 66, bt (G.as w).s e = true → 0.57 ≤ c.T e
  · exact ⟨w, hall, fun e he hb => c.bdry hs he hb⟩
  push Not at hall
  obtain ⟨e, he, h1, h2⟩ := hall
  obtain ⟨-, -, -, -, -, -, -, x1, x2, hsg, -⟩ := c.parts
  have hC : bt G.C e = false := by
    cases h : bt G.C e with
    | false => rfl
    | true => exact absurd (c.common57 hs he h) (not_le.mpr h2)
  have hb : bt (G.as w).bd e = false := by
    cases h : bt (G.as w).bd e with
    | false => rfl
    | true => have := c.bdry hs he h; linarith
  have hn : G.single = false := by
    cases h : G.single with
    | false => rfl
    | true =>
      have e1 := hsg h
      have : bt G.C e = true := by
        unfold Gr.C; rw [bt_and]
        cases w
        · have h1 : bt G.b.s e = true := h1
          rw [e1, h1]; rfl
        · have h1 : bt G.a.s e = true := h1
          rw [← e1, h1]; rfl
      rw [this] at hC; exact absurd hC (by decide)
  have ho := c.other hs hn he h1 hC hb h2
  have hall' : ∀ f < 66, bt (G.as !w).s f = true → 0.57 ≤ c.T f := by
    intro f hf h
    cases h' : bt (G.as w).s f with
    | true =>
      refine c.common57 hs hf ?_
      unfold Gr.C; rw [bt_and]
      cases w
      · have h : bt G.a.s f = true := h
        have h' : bt G.b.s f = true := h'
        rw [h, h']; rfl
      · have h : bt G.b.s f = true := h
        have h' : bt G.a.s f = true := h'
        rw [h, h']; rfl
    | false =>
      refine ho f ?_
      cases w
      · exact ex_spec x2 hf h' h
      · exact ex_spec x1 hf h' h
  have hs' : c.St !w := fun f hf h => by have := hall' f hf h; show _ ≤ c.T f; linarith
  exact ⟨!w, hall', fun f hf hb => c.bdry hs' hf hb⟩

/-- the four marked corners at the end of a diagonal have a large sum -/
theorem marked (hs : c.St w) {mk : List ℕ} (hk : mk ∈ (G.as w).mks) : 2 * Real.pi - 2.68 < (mk.map (ang fun i => Y (σ i))).sum := by
  by_contra hw; push Not at hw
  obtain ⟨r, -, h⟩ := (zip_spec (c.okA_parts w).1).1 mk hk
  obtain ⟨u, hu, m, hm, h⟩ := look_spec h
  simp only [Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨h2, ⟨b1, b2, b3⟩, -, h5⟩ := h
  refine c.kill hu hm h2 (fun e' he' hr h => ?_) (fun e' _ _ h => ?_) (fun e' he' hr h => ?_) (fun e' _ _ h => ?_) (fun e' _ _ h => ?_)
    (fun e' _ _ h => ?_) (by simp [b1]) (by simp [b2]) (.inl b3) (.inr ?_)
  · rw [c.mask_s hu w he'] at h; exact hs _ hr h
  · exact (zero_sp h).elim
  · exact (zero_sp h).elim
  · exact (zero_sp h).elim
  · exact (zero_sp h).elim
  · exact (zero_sp h).elim
  · have := ((List.isPerm_iff.mp h5).map (ang fun i => Y (σ i))).sum_eq
    rw [List.map_map] at this
    calc _ = _ := this
      _ ≤ _ := hw
end Ctx
end
end P24.Ang
