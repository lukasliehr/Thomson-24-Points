import P24.AngExcl

/-! # Fields of the angular program: ranges, edges, faces -/

namespace P24.Ang
open P24 CaseGeometry Finset
open T24.Ang (Box Root Passed Tree)
noncomputable section

theorem both_iff {a b : Bool} : T24.Ang.both a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [T24.Ang.both]
theorem ifz_zero {α : Type} (a b : α) : T24.Ang.ifz 0 a b = a := rfl
theorem ifz_pos {α : Type} {x : ℕ} (h : x ≠ 0) (a b : α) : T24.Ang.ifz x a b = b := by
  cases x with
  | zero => exact absurd rfl h
  | succ n => rfl
/-- the test for equality -/
theorem ifz_eq {α : Type} (x y : ℕ) (a b : α) : T24.Ang.ifz (Nat.add (Nat.sub x y) (Nat.sub y x)) a b = if x = y then a else b := by
  by_cases h : x = y
  · subst h; rw [if_pos rfl, show Nat.add (Nat.sub x x) (Nat.sub x x) = 0 by simp]; rfl
  · rw [if_neg h, ifz_pos]
    show (x - y) + (y - x) ≠ 0; omega

theorem land_ones (x s : ℕ) : Nat.land x (2 ^ s - 1) = x % 2 ^ s := Nat.and_two_pow_sub_one_eq_mod x s
theorem bits_eq (F i s : ℕ) : T24.Ang.bits F i s = F / 2 ^ i % 2 ^ s := by
  show Nat.land (F >>> i) (2 ^ s - 1) = _
  rw [land_ones, Nat.shiftRight_eq_div_pow]
theorem rg_eq (R e : ℕ) : rg R e = R / 2 ^ (8 * e) % 256 := by
  show (R >>> (8 * e)) % 256 = _; rw [Nat.shiftRight_eq_div_pow]
theorem rng_rg (R e : ℕ) : T24.Ang.rng R e = rg R e := by
  rw [rg_eq]; show Nat.land (R >>> (8 * e)) (2 ^ 8 - 1) = _
  rw [land_ones, Nat.shiftRight_eq_div_pow]; norm_num
theorem rg_lt (R e : ℕ) : rg R e < 256 := Nat.mod_lt _ (by norm_num)

/-- changing one field -/
theorem rg_upd {R R' e v u r s : ℕ} (h : R = 2 ^ (8 * e) * (256 * u + r) + s) (h' : R' = 2 ^ (8 * e) * (256 * u + v) + s) (hr : r < 256) (hv : v < 256)
    (hs : s < 2 ^ (8 * e)) (f : ℕ) : rg R' f = if f = e then v else rg R f := by
  have q0 (n : ℕ) : 0 < 2 ^ n := Nat.pow_pos (by norm_num)
  rcases Nat.lt_trichotomy f e with hf | hf | hf
  · rw [if_neg hf.ne, rg_eq, rg_eq]
    obtain ⟨k, rfl⟩ : ∃ k, e = f + 1 + k := ⟨e - f - 1, by omega⟩
    have e1 : 2 ^ (8 * (f + 1 + k)) = 2 ^ (8 * f) * (256 * 2 ^ (8 * k)) := by
      rw [show 8 * (f + 1 + k) = 8 * f + (8 + 8 * k) by ring, pow_add, pow_add]; norm_num
    have key (w : ℕ) : (2 ^ (8 * (f + 1 + k)) * w + s) / 2 ^ (8 * f) % 256 = s / 2 ^ (8 * f) % 256 := by
      rw [e1, show 2 ^ (8 * f) * (256 * 2 ^ (8 * k)) * w + s = 2 ^ (8 * f) * (256 * (2 ^ (8 * k) * w)) + s by ring,
        Nat.mul_add_div (q0 _), Nat.mul_add_mod]
    rw [h, h', key, key]
  · subst hf
    rw [if_pos rfl, rg_eq, h', Nat.mul_add_div (q0 _), Nat.div_eq_of_lt hs]; omega
  · rw [if_neg hf.ne', rg_eq, rg_eq]
    obtain ⟨k, rfl⟩ : ∃ k, f = e + 1 + k := ⟨f - e - 1, by omega⟩
    have e1 : 2 ^ (8 * (e + 1 + k)) = 2 ^ (8 * e) * (256 * 2 ^ (8 * k)) := by
      rw [show 8 * (e + 1 + k) = 8 * e + (8 + 8 * k) by ring, pow_add, pow_add]; norm_num
    have key (w : ℕ) (hw : w < 256) : (2 ^ (8 * e) * (256 * u + w) + s) / 2 ^ (8 * (e + 1 + k)) = u / 2 ^ (8 * k) := by
      rw [e1, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_add_div (q0 _), Nat.div_eq_of_lt hs, Nat.add_zero,
        Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hw, Nat.add_zero]
    rw [h, h', key r hr, key v hv]
theorem rg_split (R e : ℕ) : ∃ u s, R = 2 ^ (8 * e) * (256 * u + rg R e) + s ∧ s < 2 ^ (8 * e) := by
  refine ⟨R / 2 ^ (8 * e) / 256, R % 2 ^ (8 * e), ?_, Nat.mod_lt _ (Nat.pow_pos (by norm_num))⟩
  rw [rg_eq, Nat.div_add_mod, Nat.div_add_mod]
theorem lower_spec (HI e c f : ℕ) : rg (T24.Ang.lower HI e c) f = if f = e then min (rg HI e) c else rg HI f := by
  obtain ⟨u, s, h, hs⟩ := rg_split HI e
  have hr := rg_lt HI e
  refine rg_upd h ?_ hr (by omega) hs f
  show HI - (T24.Ang.rng HI e - c) <<< (8 * e) = _
  rw [rng_rg, Nat.shiftLeft_eq]
  obtain ⟨d, hd⟩ : ∃ d, rg HI e = min (rg HI e) c + d := ⟨rg HI e - min (rg HI e) c, by omega⟩
  rw [show rg HI e - c = d by omega]
  conv_lhs => rw [h, hd]
  rw [show 2 ^ (8 * e) * (256 * u + (min (rg HI e) c + d)) + s = 2 ^ (8 * e) * (256 * u + min (rg HI e) c) + s + d * 2 ^ (8 * e) by ring]
  exact Nat.add_sub_cancel ..
theorem raise_spec (LO e : ℕ) {c : ℕ} (hc : c < 256) (f : ℕ) : rg (T24.Ang.raise LO e c) f = if f = e then max (rg LO e) c else rg LO f := by
  obtain ⟨u, s, h, hs⟩ := rg_split LO e
  have hr := rg_lt LO e
  refine rg_upd h ?_ hr (by omega) hs f
  show LO + (c - T24.Ang.rng LO e) <<< (8 * e) = _
  rw [rng_rg, Nat.shiftLeft_eq]
  rw [show max (rg LO e) c = rg LO e + (c - rg LO e) by omega]
  rw [show 2 ^ (8 * e) * (256 * u + (rg LO e + (c - rg LO e))) + s = 2 ^ (8 * e) * (256 * u + rg LO e) + s + (c - rg LO e) * 2 ^ (8 * e) by ring, ← h]

/-- the products lie in the ranges -/
structure Rge (E : ℕ) (Z : Config) (LO HI : ℕ) : Prop where
  grid : ∀ e < 66, rg LO e ≤ 25 ∧ rg HI e ≤ 25
  edge : ∀ e < 66, node (rg LO e) ≤ ed E Z e ∧ ed E Z e ≤ node (rg HI e)
  strict : ∀ e < 66, rg HI e ≤ 7 → ed E Z e < 0.54
theorem Rge.lower {E : ℕ} {Z : Config} {LO HI e c : ℕ} (r : Rge E Z LO HI) (h : e < 66 → c < rg HI e → ed E Z e ≤ node c ∧ (c ≤ 7 → ed E Z e < 0.54)) :
    Rge E Z LO (T24.Ang.lower HI e c) := by
  refine ⟨fun f hf => ⟨(r.grid f hf).1, ?_⟩, fun f hf => ⟨(r.edge f hf).1, ?_⟩, fun f hf => ?_⟩
  · rw [lower_spec]; split_ifs with hfe
    · subst hfe; exact (min_le_left _ _).trans (r.grid f hf).2
    · exact (r.grid f hf).2
  · rw [lower_spec]; split_ifs with hfe
    · subst hfe
      by_cases hc : c < rg HI f
      · rw [min_eq_right hc.le]; exact (h hf hc).1
      · rw [min_eq_left (not_lt.mp hc)]; exact (r.edge f hf).2
    · exact (r.edge f hf).2
  · rw [lower_spec]; split_ifs with hfe
    · subst hfe; intro h7
      by_cases hc : c < rg HI f
      · rw [min_eq_right hc.le] at h7; exact (h hf hc).2 h7
      · rw [min_eq_left (not_lt.mp hc)] at h7; exact r.strict f hf h7
    · exact r.strict f hf
theorem Rge.raise {E : ℕ} {Z : Config} {LO HI e c : ℕ} (r : Rge E Z LO HI) (hc : c ≤ 25) (h : e < 66 → node c ≤ ed E Z e) :
    Rge E Z (T24.Ang.raise LO e c) HI := by
  refine ⟨fun f hf => ⟨?_, (r.grid f hf).2⟩, fun f hf => ⟨?_, (r.edge f hf).2⟩, r.strict⟩
  · rw [raise_spec LO e (by omega)]; split_ifs with hfe
    · subst hfe; exact max_le (r.grid f hf).1 hc
    · exact (r.grid f hf).1
  · rw [raise_spec LO e (by omega)]; split_ifs with hfe
    · subst hfe
      rcases le_total (rg LO f) c with h1 | h1
      · rw [max_eq_right h1]; exact h hf
      · rw [max_eq_left h1]; exact (r.edge f hf).1
    · exact (r.edge f hf).1

/-! ### Faces -/
/-- the word of the face `f`, its vertices and its edges; the edge `i` is opposite to the vertex `i` -/
def fw (F f : ℕ) : ℕ := T24.Ang.bits F (40 * f) 40
def fv (F f i : ℕ) : ℕ := T24.Ang.bits (fw F f) (5 * i) 5
def fe (F f i : ℕ) : ℕ := T24.Ang.bits (fw F f) (15 + 7 * i) 7
theorem bits_lt (F i s : ℕ) : T24.Ang.bits F i s < 2 ^ s := by rw [bits_eq]; exact Nat.mod_lt _ (Nat.pow_pos (by norm_num))
theorem ebits (E k : ℕ) : T24.Ang.bits E (10 * k) 10 = 32 * ea E k + eb E k := by
  rw [bits_eq]
  show _ = 32 * ((E >>> (10 * k + 5)) % 32) + (E >>> (10 * k)) % 32
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul]
  norm_num; omega

/-- what the check of the faces gives -/
structure FaceOK (F E f : ℕ) : Prop where
  v01 : fv F f 0 < fv F f 1
  v12 : fv F f 1 < fv F f 2
  e0 : T24.Ang.bits E (10 * fe F f 0) 10 = 32 * fv F f 1 + fv F f 2
  e1 : T24.Ang.bits E (10 * fe F f 1) 10 = 32 * fv F f 0 + fv F f 2
  e2 : T24.Ang.bits E (10 * fe F f 2) 10 = 32 * fv F f 0 + fv F f 1
def code (F f : ℕ) : ℕ := 1024 * fv F f 0 + 32 * fv F f 1 + fv F f 2

theorem faces_spec {F E A : ℕ} (h : T24.Ang.facesOK F E A = true) : (∀ f < 44, FaceOK F E f) ∧ ∀ f < 44, ∀ f' < f, code F f' < code F f := by
  unfold T24.Ang.facesOK at h
  let step : ℕ → (ℕ → ℕ → Bool) → ℕ → ℕ → Bool := fun f ih last s =>
    T24.Ang.both (Nat.ble (Nat.succ (Nat.add (Nat.add (Nat.shiftLeft (fv F f 0) 10) (Nat.shiftLeft (fv F f 1) 5)) (fv F f 2))) last)
      (T24.Ang.both (T24.Ang.both (Nat.ble (Nat.succ (fv F f 0)) (fv F f 1)) (Nat.ble (Nat.succ (fv F f 1)) (fv F f 2)))
       (T24.Ang.both (T24.Ang.both (Nat.beq (T24.Ang.bits E (Nat.mul 10 (fe F f 0)) 10) (Nat.add (Nat.shiftLeft (fv F f 1) 5) (fv F f 2)))
          (T24.Ang.both (Nat.beq (T24.Ang.bits E (Nat.mul 10 (fe F f 1)) 10) (Nat.add (Nat.shiftLeft (fv F f 0) 5) (fv F f 2)))
            (Nat.beq (T24.Ang.bits E (Nat.mul 10 (fe F f 2)) 10) (Nat.add (Nat.shiftLeft (fv F f 0) 5) (fv F f 1)))))
        (ih (Nat.add (Nat.add (Nat.shiftLeft (fv F f 0) 10) (Nat.shiftLeft (fv F f 1) 5)) (fv F f 2)) (Nat.add s (T24.Ang.ifz (T24.Ang.bits (fw F f) 36 1)
          (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (fv F f 0)) (fv F f 1))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (fv F f 1)) (fv F f 2)))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (fv F f 2)) (fv F f 0))))
          (Nat.add (Nat.add (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (fv F f 1)) (fv F f 0))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (fv F f 2)) (fv F f 1)))) (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 (fv F f 0)) (fv F f 2)))))))))
  have key : ∀ n last s, (Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ s => Nat.beq s A) step n : ℕ → ℕ → Bool) last s = true →
      (∀ f < n, FaceOK F E f ∧ code F f < last) ∧ ∀ f < n, ∀ f' < f, code F f' < code F f := by
    intro n
    induction n with
    | zero => intro last s _; exact ⟨fun f hf => absurd hf (by omega), fun f hf => absurd hf (by omega)⟩
    | succ n ih =>
      intro last s h
      have h : step n _ last s = true := h
      simp only [step, both_iff] at h
      obtain ⟨h1, ⟨h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩ := h
      have cd : Nat.add (Nat.add (Nat.shiftLeft (fv F n 0) 10) (Nat.shiftLeft (fv F n 1) 5)) (fv F n 2) = code F n := by
        show (fv F n 0) <<< 10 + (fv F n 1) <<< 5 + fv F n 2 = _
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; unfold code; ring
      have sh (x y : ℕ) : Nat.add (Nat.shiftLeft x 5) y = 32 * x + y := by
        show x <<< 5 + y = _; rw [Nat.shiftLeft_eq]; ring
      rw [cd] at h1 h7
      obtain ⟨i1, i2⟩ := ih _ _ h7
      have fo : FaceOK F E n := ⟨ble_iff.mp h2, ble_iff.mp h3, (beq_iff.mp h4).trans (sh _ _), (beq_iff.mp h5).trans (sh _ _), (beq_iff.mp h6).trans (sh _ _)⟩
      have l1 : code F n < last := ble_iff.mp h1
      refine ⟨fun f hf => ?_, fun f hf f' hf' => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
        · exact ⟨(i1 f hf).1, (i1 f hf).2.trans l1⟩
        · exact ⟨fo, l1⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hf with hf | rfl
        · exact i2 f hf f' hf'
        · exact (i1 f' hf').2
  obtain ⟨k1, k2⟩ := key 44 32768 0 h
  exact ⟨fun f hf => (k1 f hf).1, k2⟩

theorem edges_top {E : ℕ} (h : T24.Ang.edgesOK E = true) : E < 2 ^ 660 := by
  unfold T24.Ang.edgesOK at h
  have h := beq_iff.mp (both_iff.mp h).1
  have h : E >>> 660 = 0 := h
  rw [Nat.shiftRight_eq_div_pow] at h
  exact (Nat.div_eq_zero_iff.mp h).resolve_left (by positivity)
theorem bits_top {E k : ℕ} (h : E < 2 ^ 660) (hk : 66 ≤ k) : T24.Ang.bits E (10 * k) 10 = 0 := by
  rw [bits_eq, Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; rfl
end
end P24.Ang
