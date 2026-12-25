import P24.AngCells

/-! # All cells of the tables -/
set_option linter.style.longLine false
set_option maxRecDepth 100000
namespace P24.Ang
open T24.One T24.Nodes P24.Curv P24.CaseGeometry Set
open T24.Curv (Iv f13)
noncomputable section

/-- a stored cell: some word of hints passes -/
def Cel (I J L : Nd) : Prop := ∃ h, cellN I J L h = true
theorem allL_spec {I J : Nd} : ∀ (l : List Nd) (hs : List ℕ), allL I J l hs = true → ∀ L ∈ l, Cel I J L
  | [], _, _, L, h => absurd h (by simp)
  | L' :: l, [], g, L, h => absurd g (by show ¬(false = true); decide)
  | L' :: l, a :: t, g, L, h => by
    have g : T24.Curv.both (cellN I J L' a) (allL I J l t) = true := g
    obtain ⟨g1, g2⟩ := both_iff.mp g
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨a, g1⟩
    · exact allL_spec l t g2 L h
theorem allJ_spec {I : Nd} : ∀ (l : List Nd) (hs : List (List ℕ)), allJ I l hs = true → ∀ (a b : ℕ) (hb : b < l.length) (hab : a ≤ b), Cel I (l[a]'(by omega)) l[b]
  | [], _, _, a, b, hb, _ => absurd hb (by simp)
  | J :: l, [], g, _, _, _, _ => absurd g (by show ¬(false = true); decide)
  | J :: l, h :: t, g, a, b, hb, hab => by
    have g : T24.Curv.both (allL I J (J :: l) h) (allJ I l t) = true := g
    obtain ⟨g1, g2⟩ := both_iff.mp g
    cases a with
    | zero => exact allL_spec _ _ g1 _ (List.getElem_mem hb)
    | succ a =>
      cases b with
      | zero => omega
      | succ b => simpa using allJ_spec l t g2 a b (by simpa using hb) (by omega)

/-- the interval with number `n` -/
def nda (n : ℕ) : Nd := if n < 7 then ndL.getD n nd0 else ndL.getD (n - 1) nd0
theorem nda_mem : ∀ n < 25, n ≠ 7 → nda n ∈ ndL ∧ (nda n).m = n := by
  have h : (List.range 25).all (fun n => n == 7 || decide ((nda n).m = n)) = true := by decide +kernel
  intro n hn h7
  have := List.all_eq_true.mp h n (List.mem_range.mpr hn)
  simp only [Bool.or_eq_true, beq_iff_eq, h7, false_or, decide_eq_true_eq] at this
  refine ⟨?_, this⟩
  have l : ndL.length = 24 := rfl
  unfold nda; split_ifs with h
  · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  · rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
theorem nda_eq {N : Nd} (hN : N ∈ ndL) : nda N.m = N := by
  have h : ndL.map (fun N => nda N.m) = ndL := rfl
  have : ∀ (l : List Nd) (f : Nd → Nd), l.map f = l → ∀ N ∈ l, f N = N := by
    intro l f
    induction l with
    | nil => intro _ N h; exact absurd h (by simp)
    | cons a l ih =>
      intro h N hN
      rw [List.map_cons, List.cons.injEq] at h
      rcases List.mem_cons.mp hN with rfl | hN
      · exact h.1
      · exact ih h.2 N hN
  exact this _ _ h N hN
theorem strong_get (k : ℕ) (hk : k < strong.length) : strong[k] = nda (k + 8) := by
  have h : strong = (List.range 17).map (fun k => nda (k + 8)) := rfl
  have l : strong.length = 17 := rfl
  have : strong[k]? = ((List.range 17).map (fun k => nda (k + 8)))[k]? := by rw [← h]
  rw [List.getElem?_eq_getElem hk, List.getElem?_map, List.getElem?_range (by omega)] at this
  exact Option.some.inj this

theorem cel_all {i j l : ℕ} (hi : i < 25) (h7 : i ≠ 7) (hj : 8 ≤ j) (hij : i ≤ j) (hjl : j ≤ l) (hl : l < 25) : Cel (nda i) (nda j) (nda l) := by
  obtain ⟨mi, ei⟩ := nda_mem i hi h7
  have ex : ∃ hs, allJ (nda i) (List.drop (i - 8) strong) hs = true := by
    have k : ∀ N ∈ ndL, ∃ hs, allJ N (List.drop (N.m - 8) strong) hs = true := by
      intro N hN
      simp only [ndL, strong, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hN
      rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [⟨_, cells0⟩, ⟨_, cells1⟩, ⟨_, cells2⟩, ⟨_, cells3⟩, ⟨_, cells4⟩, ⟨_, cells5⟩, ⟨_, cells6⟩, ⟨_, cells8⟩, ⟨_, cells9⟩, ⟨_, cells10⟩, ⟨_, cells11⟩, ⟨_, cells12⟩,
        ⟨_, cells13⟩, ⟨_, cells14⟩, ⟨_, cells15⟩, ⟨_, cells16⟩, ⟨_, cells17⟩, ⟨_, cells18⟩, ⟨_, cells19⟩, ⟨_, cells20⟩, ⟨_, cells21⟩, ⟨_, cells22⟩, ⟨_, cells23⟩, ⟨_, cells24⟩]
    have := k _ mi
    rwa [ei] at this
  obtain ⟨hs, g⟩ := ex
  have ls : strong.length = 17 := rfl
  have r := allJ_spec _ hs g (j - 8 - (i - 8)) (l - 8 - (i - 8)) (by rw [List.length_drop, ls]; omega) (by omega)
  rw [List.getElem_drop, List.getElem_drop, strong_get, strong_get] at r
  rw [show i - 8 + (j - 8 - (i - 8)) + 8 = j by omega, show i - 8 + (l - 8 - (i - 8)) + 8 = l by omega] at r
  exact r
end
end P24.Ang
