import P24.AngTree
import P24.AngFaces
import P24.WalkBits

/-! # Every edge of an angular case is a side of exactly two faces, once in each direction

`facesOK` compares the sum of the 132 powers of two of the directed sides with the word of the graph. That word is a sum of 132 different powers,
so the directed sides are different. -/

namespace P24.Ang
open P24 CaseGeometry Finset
noncomputable section

/-- a sum of powers of two which has the same value as a sum of different powers has more terms or the same terms -/
theorem pow_terms : ∀ (n : ℕ) (m : Multiset ℕ) (D : Finset ℕ), Multiset.card m = n → (m.map (2 ^ ·)).sum = ∑ d ∈ D, 2 ^ d → m = D.val ∨ D.card < n := by
  have nodup (m : Multiset ℕ) (D : Finset ℕ) (nd : m.Nodup) (h : (m.map (2 ^ ·)).sum = ∑ d ∈ D, 2 ^ d) : m = D.val := by
    have e : ∑ d ∈ (⟨m, nd⟩ : Finset ℕ), 2 ^ d = ∑ d ∈ D, 2 ^ d := h
    have : (⟨m, nd⟩ : Finset ℕ) = D := by
      ext t
      have a := P24.Walk.testBit_sum ⟨m, nd⟩ t
      rw [e, P24.Walk.testBit_sum D t] at a
      exact (decide_eq_decide.mp a).symm
    rw [← this]
  intro n
  induction n with
  | zero => intro m D hm h; exact .inl (nodup m D (by rw [Multiset.card_eq_zero.mp hm]; exact Multiset.nodup_zero) h)
  | succ n ih =>
    intro m D hm h
    by_cases nd : m.Nodup
    · exact .inl (nodup m D nd h)
    · right
      rw [Multiset.nodup_iff_le] at nd
      push Not at nd
      obtain ⟨a, ha⟩ := nd
      obtain ⟨t, rfl⟩ := Multiset.le_iff_exists_add.mp ha
      have ct : Multiset.card t + 2 = n + 1 := by rw [← hm]; simp
      have c1 : Multiset.card ((a + 1) ::ₘ t) = n := by rw [Multiset.card_cons]; omega
      rcases ih ((a + 1) ::ₘ t) D c1 (by
        rw [← h]; simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, Multiset.map_zero, Multiset.sum_zero, Multiset.cons_add, Multiset.zero_add]
        ring) with e | e
      · have : D.card = n := by rw [← c1, e]; rfl
        omega
      · omega
/-- the same for a finite family -/
theorem pow_inj {ι : Type*} [DecidableEq ι] (S : Finset ι) (g : ι → ℕ) (D : Finset ℕ) (hc : S.card = D.card) (h : ∑ i ∈ S, 2 ^ g i = ∑ d ∈ D, 2 ^ d) :
    Set.InjOn g S ∧ S.image g = D := by
  have e : S.val.map g = D.val := by
    refine (pow_terms S.card (S.val.map g) D (by rw [Multiset.card_map]; rfl) ?_).resolve_right (by omega)
    rw [Multiset.map_map, ← h]; rfl
  refine ⟨fun a ha b hb hab => Multiset.inj_on_of_nodup_map (by rw [e]; exact D.nodup) a ha b hb hab, ?_⟩
  ext t
  rw [← Finset.mem_val (s := D), ← e, Finset.mem_image, Multiset.mem_map]; rfl

/-- 0: the side `s` of face `f` runs from the smaller to the larger end -/
def sgn (F f s : ℕ) : ℕ := if s = 1 then 1 - fb F f 36 1 else fb F f 36 1
theorem sgn_lt (F f s : ℕ) : sgn F f s < 2 := by
  have : fb F f 36 1 < 2 := fb_lt F f 36 1
  unfold sgn; split_ifs <;> omega
/-- the directed edge: `t = 0` from the smaller to the larger end -/
def dcode (E e t : ℕ) : ℕ := if t = 0 then 32 * ea E e + eb E e else 32 * eb E e + ea E e

theorem edges_inc {E : ℕ} (h : T24.Ang.edgesOK E = true) : ∀ e < 66, ∀ e' < e, 32 * ea E e' + eb E e' < 32 * ea E e + eb E e := by
  unfold T24.Ang.edgesOK at h
  have h := (both_iff.mp h).2
  let step : ℕ → (ℕ → Bool) → ℕ → Bool := fun i ih last => T24.Ang.both (T24.Ang.both (Nat.ble (Nat.succ (T24.Ang.bits E (Nat.mul 10 i) 10)) last)
    (Nat.ble (Nat.succ (Nat.shiftRight (T24.Ang.bits E (Nat.mul 10 i) 10) 5)) (Nat.land (T24.Ang.bits E (Nat.mul 10 i) 10) 31))) (ih (T24.Ang.bits E (Nat.mul 10 i) 10))
  have key : ∀ n last, (Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true) step n : ℕ → Bool) last = true →
      (∀ e < n, 32 * ea E e + eb E e < last) ∧ ∀ e < n, ∀ e' < e, 32 * ea E e' + eb E e' < 32 * ea E e + eb E e := by
    intro n
    induction n with
    | zero => intro last _; exact ⟨fun f hf => absurd hf (by omega), fun f hf => absurd hf (by omega)⟩
    | succ n ih =>
      intro last h
      have h : step n _ last = true := h
      simp only [step, both_iff] at h
      obtain ⟨⟨h1, -⟩, h2⟩ := h
      have cd : T24.Ang.bits E (Nat.mul 10 n) 10 = 32 * ea E n + eb E n := ebits E n
      rw [cd] at h1 h2
      obtain ⟨i1, i2⟩ := ih _ h2
      have l1 : 32 * ea E n + eb E n < last := ble_iff.mp h1
      refine ⟨fun f hf => ?_, fun f hf f' hf' => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
        · exact (i1 f hf).trans l1
        · exact l1
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
        · exact i2 f hf f' hf'
        · exact i1 f' hf'
  exact (key 66 760 h).2

/-- the word of the graph is the sum of the powers of the directed sides -/
theorem faces_sum {F E A : ℕ} (h : T24.Ang.facesOK F E A = true) : ∑ f ∈ range 44, ∑ s ∈ range 3, 2 ^ dcode E (fe F f s) (sgn F f s) = A := by
  have fo := (faces_spec h).1
  unfold T24.Ang.facesOK at h
  let T : ℕ → ℕ := fun f => T24.Ang.ifz (T24.Ang.bits (fw F f) 36 1)
          (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (fv F f 0)) (fv F f 1))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (fv F f 1)) (fv F f 2)))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (fv F f 2)) (fv F f 0))))
          (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (fv F f 1)) (fv F f 0))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (fv F f 2)) (fv F f 1)))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (fv F f 0)) (fv F f 2))))
  let step : ℕ → (ℕ → ℕ → Bool) → ℕ → ℕ → Bool := fun f ih last s =>
    T24.Ang.both (Nat.ble (Nat.succ (Nat.add (Nat.add (Nat.shiftLeft (fv F f 0) 10) (Nat.shiftLeft (fv F f 1) 5)) (fv F f 2))) last)
      (T24.Ang.both (T24.Ang.both (Nat.ble (Nat.succ (fv F f 0)) (fv F f 1)) (Nat.ble (Nat.succ (fv F f 1)) (fv F f 2)))
       (T24.Ang.both (T24.Ang.both (Nat.beq (T24.Ang.bits E (Nat.mul 10 (fe F f 0)) 10) (Nat.add (Nat.shiftLeft (fv F f 1) 5) (fv F f 2)))
          (T24.Ang.both (Nat.beq (T24.Ang.bits E (Nat.mul 10 (fe F f 1)) 10) (Nat.add (Nat.shiftLeft (fv F f 0) 5) (fv F f 2)))
            (Nat.beq (T24.Ang.bits E (Nat.mul 10 (fe F f 2)) 10) (Nat.add (Nat.shiftLeft (fv F f 0) 5) (fv F f 1)))))
        (ih (Nat.add (Nat.add (Nat.shiftLeft (fv F f 0) 10) (Nat.shiftLeft (fv F f 1) 5)) (fv F f 2)) (Nat.add s (T f)))))
  have key : ∀ n last s, (Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ s => Nat.beq s A) step n : ℕ → ℕ → Bool) last s = true →
      s + ∑ f ∈ range n, T f = A := by
    intro n
    induction n with
    | zero => intro last s h; simpa using beq_iff.mp h
    | succ n ih =>
      intro last s h
      have h : step n _ last s = true := h
      simp only [step, both_iff] at h
      have := ih _ _ h.2.2.2
      rw [Finset.sum_range_succ, ← this]
      show _ = s + T n + _
      ring
  have k := key 44 32768 0 h
  rw [zero_add] at k
  rw [← k]
  refine Finset.sum_congr rfl fun f hf => ?_
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := (fo f (Finset.mem_range.mp hf)).ends
  have o2 : fb F f 36 1 < 2 := fb_lt F f 36 1
  have sh (x : ℕ) : Nat.shiftLeft 1 x = 2 ^ x := by show 1 <<< x = _; rw [Nat.shiftLeft_eq, one_mul]
  have To : T f = T24.Ang.ifz (fb F f 36 1) (2 ^ (32 * fv F f 0 + fv F f 1) + 2 ^ (32 * fv F f 1 + fv F f 2) + 2 ^ (32 * fv F f 2 + fv F f 0))
      (2 ^ (32 * fv F f 1 + fv F f 0) + 2 ^ (32 * fv F f 2 + fv F f 1) + 2 ^ (32 * fv F f 0 + fv F f 2)) := by
    simp only [T, sh]; rfl
  rw [To, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  unfold sgn dcode
  rw [a0, b0, a1, b1, a2, b2]
  generalize fb F f 36 1 = o at o2
  interval_cases o
  · rw [ifz_zero]; simp; ring
  · rw [ifz_pos one_ne_zero]; simp; ring

section
variable {F E A : ℕ}
/-- the directed sides of the faces are the directed edges, each once -/
theorem sides (he : T24.Ang.edgesOK E = true) (hf : T24.Ang.facesOK F E A = true) (hE : edgOK A E = true) :
    (∀ f < 44, ∀ s < 3, fe F f s < 66) ∧
    (∀ f < 44, ∀ s < 3, ∀ f' < 44, ∀ s' < 3, fe F f s = fe F f' s' → sgn F f s = sgn F f' s' → f = f' ∧ s = s') ∧
    ∀ e < 66, ∀ t < 2, ∃ f < 44, ∃ s < 3, fe F f s = e ∧ sgn F f s = t := by
  classical
  have top := edges_top he
  obtain ⟨fo, -⟩ := faces_spec hf
  obtain ⟨hlt, -⟩ := edg_spec hE
  have lt (f) (hf : f < 44) (s) (hs : s < 3) : fe F f s < 66 := (fo f hf).lt top hs
  obtain ⟨P, hP⟩ : ∃ P : Finset (ℕ × ℕ), P = range 44 ×ˢ range 3 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset (ℕ × ℕ), Q = range 66 ×ˢ range 2 := ⟨_, rfl⟩
  have mP (f s : ℕ) : (f, s) ∈ P ↔ f < 44 ∧ s < 3 := by rw [hP, mem_product, mem_range, mem_range]
  have mQ (f s : ℕ) : (f, s) ∈ Q ↔ f < 66 ∧ s < 2 := by rw [hQ, mem_product, mem_range, mem_range]
  let φ : ℕ × ℕ → ℕ × ℕ := fun p => (fe F p.1 p.2, sgn F p.1 p.2)
  let δ : ℕ × ℕ → ℕ := fun q => dcode E q.1 q.2
  have inc : ∀ e < 66, ∀ e' < 66, 32 * ea E e + eb E e = 32 * ea E e' + eb E e' → e = e' := by
    intro e h e' h' q
    rcases Nat.lt_trichotomy e e' with l | l | l
    · have := edges_inc he e' h' e l; omega
    · exact l
    · have := edges_inc he e h e' l; omega
  have dinj : Set.InjOn δ Q := by
    rintro ⟨e, t⟩ h ⟨e', t'⟩ h' q
    obtain ⟨h1, h2⟩ := (mQ e t).mp h; obtain ⟨h1', h2'⟩ := (mQ e' t').mp h'
    have l := hlt e h1; have l' := hlt e' h1'
    have q : dcode E e t = dcode E e' t' := q
    unfold dcode at q
    interval_cases t <;> interval_cases t' <;> simp only [if_true, one_ne_zero, if_false] at q
    · rw [inc e h1 e' h1' q]
    · omega
    · omega
    · rw [inc e h1 e' h1' (by omega)]
  have eA : ∑ d ∈ Q.image δ, 2 ^ d = A := by
    refine Nat.eq_of_testBit_eq fun t => ?_
    rw [P24.Walk.testBit_sum]
    have a := edgA_spec E (i := t / 32) (j := t % 32) (Nat.mod_lt _ (by norm_num))
    rw [← beq_iff.mp ((Bool.and_eq_true _ _).mp hE).1] at a
    have a' : adj A (t / 32) (t % 32) = A.testBit t := by
      show bt A (32 * (t / 32) + t % 32) = _; rw [Nat.div_add_mod, bt_eq]
    rw [a'] at a
    refine Bool.eq_iff_iff.mpr ?_
    rw [a, decide_eq_true_iff, mem_image]
    constructor
    · rintro ⟨⟨e, k⟩, h, h'⟩
      have h := (mQ e k).mp h
      have l := hlt e h.1
      have h' : dcode E e k = t := h'
      unfold dcode at h'
      refine ⟨e, h.1, ?_⟩
      split_ifs at h' <;> omega
    · rintro ⟨e, h, h' | h'⟩
      · refine ⟨(e, 0), (mQ _ _).mpr ⟨h, by norm_num⟩, ?_⟩
        show dcode E e 0 = t; unfold dcode; rw [if_pos rfl]; omega
      · refine ⟨(e, 1), (mQ _ _).mpr ⟨h, by norm_num⟩, ?_⟩
        show dcode E e 1 = t; unfold dcode; rw [if_neg one_ne_zero]; omega
  have cQ : (Q.image δ).card = 132 := by rw [card_image_of_injOn dinj, hQ, card_product, card_range, card_range]
  have cP : P.card = 132 := by rw [hP, card_product, card_range, card_range]
  have hs : ∑ p ∈ P, 2 ^ (δ (φ p)) = ∑ d ∈ Q.image δ, 2 ^ d := by
    rw [eA, ← faces_sum hf, hP, sum_product]
  obtain ⟨ij, -⟩ := pow_inj P (fun p => δ (φ p)) (Q.image δ) (by rw [cP, cQ]) hs
  have maps : ∀ p ∈ P, φ p ∈ Q := by
    rintro ⟨f, s⟩ h
    have h := (mP f s).mp h
    exact (mQ _ _).mpr ⟨lt f h.1 s h.2, sgn_lt F f s⟩
  have φinj : Set.InjOn φ P := fun p hp q hq h => ij hp hq (congrArg δ h)
  have im : P.image φ = Q := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr maps) ?_
    rw [card_image_of_injOn φinj, cP, hQ, card_product, card_range, card_range]
  refine ⟨lt, fun f hf s hs f' hf' s' hs' h h' => ?_, fun e he t ht => ?_⟩
  · have : (f, s) = (f', s') := φinj ((mP f s).mpr ⟨hf, hs⟩) ((mP f' s').mpr ⟨hf', hs'⟩) (Prod.ext h h')
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  · have : (e, t) ∈ P.image φ := by rw [im]; exact (mQ e t).mpr ⟨he, ht⟩
    obtain ⟨⟨f, s⟩, h, h'⟩ := mem_image.mp this
    have h := (mP f s).mp h
    exact ⟨f, h.1, s, h.2, congrArg Prod.fst h', congrArg Prod.snd h'⟩

/-- a bijection between two rectangles -/
theorem rect_sum {n m k l : ℕ} (u v : ℕ → ℕ → ℕ) (a : ∀ f < n, ∀ s < m, u f s < k ∧ v f s < l)
    (b : ∀ f < n, ∀ s < m, ∀ f' < n, ∀ s' < m, u f s = u f' s' → v f s = v f' s' → f = f' ∧ s = s')
    (c : ∀ e < k, ∀ t < l, ∃ f < n, ∃ s < m, u f s = e ∧ v f s = t) (ψ : ℕ → ℕ → ℝ) :
    ∑ f ∈ range n, ∑ s ∈ range m, ψ (u f s) (v f s) = ∑ e ∈ range k, ∑ t ∈ range l, ψ e t := by
  rw [← sum_product (range n) (range m) (fun p : ℕ × ℕ => ψ (u p.1 p.2) (v p.1 p.2)), ← sum_product (range k) (range l) (fun p : ℕ × ℕ => ψ p.1 p.2)]
  refine sum_bij (fun p _ => (u p.1 p.2, v p.1 p.2)) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨f, s⟩ h
    rw [mem_product, mem_range, mem_range] at h
    exact mem_product.mpr ⟨mem_range.mpr (a f h.1 s h.2).1, mem_range.mpr (a f h.1 s h.2).2⟩
  · rintro ⟨f, s⟩ h ⟨f', s'⟩ h' q
    rw [mem_product, mem_range, mem_range] at h h'
    obtain ⟨x, y⟩ := b f h.1 s h.2 f' h'.1 s' h'.2 (congrArg Prod.fst q) (congrArg Prod.snd q)
    exact Prod.ext x y
  · rintro ⟨e, t⟩ h
    rw [mem_product, mem_range, mem_range] at h
    obtain ⟨f, hf, s, hs, x, y⟩ := c e h.1 t h.2
    exact ⟨(f, s), mem_product.mpr ⟨mem_range.mpr hf, mem_range.mpr hs⟩, Prod.ext x y⟩

/-- **The 132 directed sides are the 66 edges in both directions.** -/
theorem two_sides (he : T24.Ang.edgesOK E = true) (hf : T24.Ang.facesOK F E A = true) (hE : edgOK A E = true) (ψ : ℕ → ℕ → ℝ) :
    ∑ f ∈ range 44, ∑ s ∈ range 3, ψ (fe F f s) (sgn F f s) = ∑ e ∈ range 66, (ψ e 0 + ψ e 1) := by
  obtain ⟨a, b, c⟩ := sides he hf hE
  rw [rect_sum (fe F) (sgn F) (fun f hf s hs => ⟨a f hf s hs, sgn_lt F f s⟩) b c ψ]
  exact sum_congr rfl fun e _ => by rw [sum_range_succ, sum_range_one]

/-- **The two faces at an edge.** -/
theorem pair_sum (he : T24.Ang.edgesOK E = true) (hf : T24.Ang.facesOK F E A = true) (hE : edgOK A E = true) (g : ℕ → ℕ → ℝ)
    (h : ∀ f < 44, ∀ f' < 44, ∀ s < 3, ∀ s' < 3, f ≠ f' → fe F f s = fe F f' s' → 0 ≤ g f s + g f' s') :
    0 ≤ ∑ f ∈ range 44, ∑ s ∈ range 3, g f s := by
  classical
  obtain ⟨-, b, c⟩ := sides he hf hE
  obtain ⟨fo, -⟩ := faces_spec hf
  choose! u hu v hv x y using c
  have r (f) (hf : f < 44) (s) (hs : s < 3) (l : fe F f s < 66) : g f s = g (u (fe F f s) (sgn F f s)) (v (fe F f s) (sgn F f s)) := by
    have k := sgn_lt F f s
    obtain ⟨p, q⟩ := b f hf s hs _ (hu _ l _ k) _ (hv _ l _ k) (x _ l _ k).symm (y _ l _ k).symm
    rw [← p, ← q]
  have e := two_sides he hf hE fun e t => g (u e t) (v e t)
  have e' : ∑ f ∈ range 44, ∑ s ∈ range 3, g f s = ∑ f ∈ range 44, ∑ s ∈ range 3, g (u (fe F f s) (sgn F f s)) (v (fe F f s) (sgn F f s)) :=
    sum_congr rfl fun f hf => sum_congr rfl fun s hs =>
      r f (mem_range.mp hf) s (mem_range.mp hs) ((fo f (mem_range.mp hf)).lt (edges_top he) (mem_range.mp hs))
  rw [e', e]
  refine sum_nonneg fun k hk => ?_
  have hk := mem_range.mp hk
  have z0 : (0:ℕ) < 2 := by norm_num
  have z1 : (1:ℕ) < 2 := by norm_num
  refine h _ (hu k hk 0 z0) _ (hu k hk 1 z1) _ (hv k hk 0 z0) _ (hv k hk 1 z1) (fun q => ?_) ((x k hk 0 z0).trans (x k hk 1 z1).symm)
  -- the three sides of one face are different edges
  have F0 := fo _ (hu k hk 0 z0)
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := F0.ends
  have v01 := F0.v01; have v12 := F0.v12
  have x0 := x k hk 0 z0; have x1 := x k hk 1 z1; have y0 := y k hk 0 z0; have y1 := y k hk 1 z1
  rw [← q] at x1 y1
  have s0 := hv k hk 0 z0; have s1 := hv k hk 1 z1
  have sv : v k 0 = v k 1 := by
    generalize v k 0 = s at x0 s0
    generalize v k 1 = s' at x1 s1
    have w := x0.trans x1.symm
    interval_cases s <;> interval_cases s' <;> first | rfl | (exfalso; rw [w] at a0 b0; omega) | (exfalso; rw [w] at a1 b1; omega) | (exfalso; rw [w] at a2 b2; omega)
  rw [sv, y1] at y0
  exact absurd y0 (by norm_num)
end
end
end P24.Ang
