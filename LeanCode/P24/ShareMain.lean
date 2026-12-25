import P24.ShareSum
import P24.ClassCom
/-! # All scores of a hull triangulation are below the thresholds (A26 with C15) -/
set_option linter.style.longLine false
namespace P24.Price
open Finset CaseGeometry Hull24 PriceCalc
open scoped RealInnerProductSpace
open T24.Price (Tb tbs tbAt dg)
noncomputable section
theorem known (h09 : S09) (h11 : S11) (h12 : S12) (h16 : S16) (h17 : S17) (h22 : S22) (h24 : S24) {Y : Config} (low : Low Y) (A : Faceted Y) : Known Y A := by
  have c := ctx h09 h11 h12 h16 h17 h22 low A
  refine { toCtx := c, ivl := fun i j ij n => ?_ }
  obtain ⟨h0, h1, h2, h3⟩ := (h24 Y low A).1 i j ij n
  have le := Class.s23 _ c.adm i j ij n
  have lo : -1 ≤ prod Y i j := by
    have := abs_real_inner_le_norm (Y i) (Y j)
    rw [low.1.2, low.1.2, one_mul] at this; exact (abs_le.mp this).1
  have : (com A.tab i j).card = 0 ∨ (com A.tab i j).card = 1 ∨ (com A.tab i j).card = 2 ∨ (com A.tab i j).card = 3 := by omega
  rcases this with h | h | h | h
  · exact .inl ⟨h, lo, h0 h⟩
  · exact .inr (.inl ⟨h, (h1 h).1, (h1 h).2.le⟩)
  · exact .inr (.inr (.inl ⟨h, (h2 h).1, (h2 h).2.le⟩))
  · exact .inr (.inr (.inr ⟨h, h3 h⟩))
/-! ### The labels of a class are labels of its table -/
theorem eq_of {a b : ℕ} (h : T24.Price.eq a b ≠ 0) : a = b := by
  unfold T24.Price.eq at h
  cases k : Nat.xor a b with
  | zero => exact Nat.xor_eq_zero_iff.mp k
  | succ n => rw [k] at h; exact absurd rfl h
theorem alli_of {f : ℕ → ℕ → ℕ} (l : List ℕ) (i : ℕ) (h : T24.Price.alli l f i ≠ 0) : ∀ a < T24.Price.len l, f (i + a) (T24.Price.nth l a) ≠ 0 := by
  induction l generalizing i with
  | nil => intro a ha; exact absurd ha (Nat.not_lt_zero a)
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := T24.Price.an_ne (show T24.Price.an (f i x) (T24.Price.alli l f (Nat.succ i)) ≠ 0 from h)
    intro a ha
    cases a with
    | zero => exact h1
    | succ a =>
      have := ih (Nat.succ i) h2 a (Nat.lt_of_succ_lt_succ ha)
      rw [show i + (a + 1) = Nat.succ i + a by omega]; exact this
theorem mem_of {x : ℕ} (l : List ℕ) (h : T24.Price.mem x l ≠ 0) : ∃ a < T24.Price.len l, T24.Price.nth l a = x := by
  induction l with
  | nil => exact absurd rfl h
  | cons y l ih =>
    have h : T24.Price.ifz (Nat.xor y x) 1 (T24.Price.mem x l) ≠ 0 := h
    cases k : Nat.xor y x with
    | zero => exact ⟨0, Nat.succ_pos _, Nat.xor_eq_zero_iff.mp k⟩
    | succ n =>
      rw [k] at h
      obtain ⟨a, h1, h2⟩ := ih h
      exact ⟨a + 1, Nat.succ_lt_succ h1, h2⟩
theorem rec_of {f : ℕ → ℕ} (n : ℕ) (h : Nat.rec (motive := fun _ => ℕ) 1 (fun x ih => T24.Price.an ih (f x)) n ≠ 0) : ∀ x < n, f x ≠ 0 := by
  induction n with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero x)
  | succ n ih =>
    obtain ⟨h1, h2⟩ := T24.Price.an_ne (show T24.Price.an (Nat.rec (motive := fun _ => ℕ) 1 (fun x ih => T24.Price.an ih (f x)) n) (f n) ≠ 0 from h)
    intro x hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with hx | rfl
    exacts [ih h1 x hx, h2]
theorem lb_of {c : T24.Cls} {T : Tb} {sk : ℕ} {ps : List ℕ} (h : T24.Price.lbOK c T sk ps ≠ 0) :
    (sk = 0 ∨ (c.n4 = 0 ∧ dg T 0 = 4)) ∧ T24.Price.len ps = T.n ∧ (∀ a < T24.Price.len ps, T24.Price.dgc c (T24.Price.nth ps a) = dg T a) ∧
      ∀ x < c.n, (∃ a < T24.Price.len ps, T24.Price.nth ps a = x) ∨ (c.n4 = 0 ∧ T24.Price.dgc c x = 4) := by
  unfold T24.Price.lbOK at h
  obtain ⟨h1, h⟩ := T24.Price.an_ne h
  obtain ⟨h2, h⟩ := T24.Price.an_ne h
  obtain ⟨h3, h4⟩ := T24.Price.an_ne h
  refine ⟨?_, eq_of h2, fun a ha => ?_, fun x hx => ?_⟩
  · cases sk with
    | zero => exact .inl rfl
    | succ n => obtain ⟨k1, k2⟩ := T24.Price.an_ne (show T24.Price.an (T24.Price.eq c.n4 0) (T24.Price.eq (dg T 0) 4) ≠ 0 from h1); exact .inr ⟨eq_of k1, eq_of k2⟩
  · have := eq_of (alli_of ps 0 h3 a ha); rwa [Nat.zero_add] at this
  · have k := rec_of (f := fun x => T24.Price.ifz (T24.Price.mem x ps) (T24.Price.an (T24.Price.eq c.n4 0) (T24.Price.eq (T24.Price.dgc c x) 4)) 1) c.n h4 x hx
    by_cases z : T24.Price.mem x ps = 0
    · rw [z] at k
      obtain ⟨k1, k2⟩ := T24.Price.an_ne (show T24.Price.an (T24.Price.eq c.n4 0) (T24.Price.eq (T24.Price.dgc c x) 4) ≠ 0 from k)
      exact .inr ⟨eq_of k1, eq_of k2⟩
    · exact .inl (mem_of ps z)
theorem at_mem (l : List Tb) (d : Tb) (i : ℕ) (h : i < l.length) :
    (List.rec (motive := fun _ => ℕ → Tb) (fun _ => d) (fun a _ ih i => Nat.rec (motive := fun _ => Tb) a (fun j _ => ih j) i) l i : Tb) ∈ l := by
  induction l generalizing i with
  | nil => exact absurd h (Nat.not_lt_zero i)
  | cons a l ih =>
    cases i with
    | zero => exact List.mem_cons_self
    | succ i => exact List.mem_cons_of_mem _ (ih i (Nat.lt_of_succ_lt_succ h))
theorem tbAt_mem {i : ℕ} (h : i < 33) : tbAt i ∈ tbs := at_mem tbs T24.Price.tb0 i h
section
variable {Y : Config} {A : Faceted Y} (K : Known Y A) (hF : ∀ T ∈ tbs, FaceP T) (hP : ∀ T ∈ tbs, PairP T) (hV : ∀ T ∈ tbs, VertP T)
include K hF hP hV
/-- a score whose labels are the labels of a table -/
theorem below_same {T : Tb} (hT : T ∈ tbs) (S : Score) {ps : List ℕ} {p0 f0 : ℕ} (hl : T24.Price.lk T 0 S.ln ps S.th p0 f0 ≠ 0) (hn : S.n = T.n)
    (hid : ∀ x < T.n, T24.Price.nth ps x = x ∧ dg T x = S.dg x) (a : Label → ℕ) (fit : S.Fits A.tab a) : S.val A.tab a < S.th := by
  have la (i) : a i < T.n := hn ▸ (fit i).1
  have h := score_lt K hT (hF T hT) (hP T hT) (hV T hT) hl (a := a) la (fun i => ((hid _ (la i)).2).trans (fit i).2) fun _ => .inl rfl
  simp only [fun i => (hid _ (la i)).1] at h
  exact h
theorem below_abc : BelowABC A.tab := by
  intro S hS a fit
  rcases hS with rfl | rfl | rfl
  · exact below_same K hF hP hV (T := T24.Price.tb0) (by unfold tbs; simp) scoreA (ps := [0, 1, 2, 3]) (p0 := 69571126465) (f0 := 6756038171925) (fun e => one_ne_zero (T24.Price.linkA.symm.trans e)) rfl
      (show ∀ x < 4, _ from by decide +kernel) a fit
  · exact below_same K hF hP hV (T := T24.Price.tb1) (by unfold tbs; simp) scoreB (ps := [0, 1, 2, 3]) (p0 := 69579437835) (f0 := 6793990797720) (fun e => one_ne_zero (T24.Price.linkB.symm.trans e)) rfl
      (show ∀ x < 4, _ from by decide +kernel) a fit
  · exact below_same K hF hP hV (T := T24.Price.tb2) (by unfold tbs; simp) scoreC (ps := [0, 1, 2, 3, 4, 5, 6]) (p0 := 69578186869) (f0 := 6789894837915) (fun e => one_ne_zero (T24.Price.linkC.symm.trans e)) rfl
      (show ∀ x < 7, _ from by decide +kernel) a fit
theorem below_cls : BelowCls A.tab := by
  intro c hc h4 b fit
  obtain ⟨k, hk, ok⟩ := T24.Price.lks_spec _ _ T24.Price.linkClasses c hc
  obtain ⟨h1, hl⟩ := T24.Price.an_ne (show T24.Price.an (T24.Price.lbOK c (tbAt k.i) k.sk k.ps) (T24.Price.lk (tbAt k.i) k.sk (T24.Price.lnC c) k.ps c.th k.p0 k.f0) ≠ 0 from ok)
  have hT := tbAt_mem (T24.Price.links_lt k hk)
  obtain ⟨s, ln, dgs, all⟩ := lb_of h1
  have no4 (z : c.n4 = 0) (i : Label) : deg A.tab i ≠ 4 := fun e => by
    rw [z] at h4
    have : i ∈ univ.filter fun i => deg A.tab i = 4 := mem_filter.mpr ⟨mem_univ _, e⟩
    rw [card_eq_zero.mp h4] at this; exact absurd this (notMem_empty i)
  have ex (i : Label) : ∃ x < T24.Price.len k.ps, T24.Price.nth k.ps x = b i := by
    rcases all (b i) (fit i).1 with h | h
    · exact h
    · exact absurd ((fit i).2.symm.trans h.2) (no4 h.1 i)
  choose a a1 a2 using ex
  have da (i) : dg (tbAt k.i) (a i) = deg A.tab i := by rw [← dgs _ (a1 i), a2]; exact (fit i).2
  have h := score_lt K hT (hF _ hT) (hP _ hT) (hV _ hT) hl (a := a) (fun i => ln ▸ a1 i) da fun i => by
    rcases s with s | ⟨z, d0⟩
    · exact .inl s
    · refine .inr fun e => no4 z i ?_
      rw [← da, e]; exact d0
  simp only [a2] at h
  exact h
end
/-- **A26 with C15**: `S26` from the validity of the 33 price tables -/
theorem s26_of (hF : ∀ T ∈ tbs, FaceP T) (hP : ∀ T ∈ tbs, PairP T) (hV : ∀ T ∈ tbs, VertP T)
    (h09 : S09) (h11 : S11) (h12 : S12) (h16 : S16) (h17 : S17) (h22 : S22) (h24 : S24) : S26 := by
  intro Y low A
  have K := known h09 h11 h12 h16 h17 h22 h24 low A
  exact ⟨below_abc K hF hP hV, below_cls K hF hP hV⟩
end
end P24.Price
