import P24.AngFace

/-! # From the packed certificate to the inequalities of the 44 faces -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Ang
open Finset

/-- the six fields of the pair `i, j` in the Gram matrices -/
def xg (G : ℕ → ℕ) (i j l : ℕ) : ℕ := (G l >>> (36 * (24 * i + j))) &&& (2^36 - 1)
/-- the six coefficients of the function that is moved across edge `e` -/
def zg (P e l : ℕ) : ℕ := ((P >>> (3356 + 102 * e)) &&& (2^102 - 1)) >>> (17 * l) &&& 131071
theorem xg_lt (G : ℕ → ℕ) (i j l : ℕ) : xg G i j l < 2^36 := by
  unfold xg; rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)
theorem zg_lt (P e l : ℕ) : zg P e l < 2^17 := by
  unfold zg; rw [show 131071 = 2^17 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by decide)

/-- the lanes of a side inside its range -/
def Sid (Y : Fin 26 → ℕ) (sg : ℕ) (x z : ℕ → ℕ) (lb m lo hi : ℕ) : Prop :=
  ∀ n : Fin 26, Y n < 2^62 ∧ (lo ≤ n → n ≤ hi → (Y n : ℤ) = vv sg x z n - mc x lb m n)

theorem side_eq (G : ℕ → ℕ) (P LO HI sg i j e : ℕ) {lb m : ℕ} (hl : lb < 2^18) (hm : m < 2^18) :
    ∃ Y : Fin 26 → ℕ, T24.Ang.side (G 0) (G 1) (G 2) (G 3) (G 4) (G 5) P LO HI sg i j e lb m = pn 26 Y ∧
      Sid Y sg (xg G i j) (zg P e) lb m (T24.Ang.rng LO e) (T24.Ang.rng HI e) := by
  obtain ⟨Y, a, b⟩ := side2_eq (xg_lt G i j) (zg_lt P e) (sg := sg) hl hm (T24.Ang.rng LO e) (T24.Ang.rng HI e)
  exact ⟨Y, a, b⟩

/-- multipliers -/
def lam' (P v f : ℕ) : ℕ := (P >>> (17 * v)) % 2^17 + f * 7864
def mul' (P e : ℕ) : ℕ := (P >>> (408 + 18 * e)) % 2^18
def wf (P f : ℕ) : ℕ := (P >>> (1596 + 40 * f)) % 2^40
theorem lam_eq (P v f : ℕ) : T24.Ang.lam P v f = lam' P v f := by
  show ((P >>> (17 * v)) &&& 131071) + f * 7864 = _
  rw [show 131071 = 2^17 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl
theorem mul_eq' (P e : ℕ) : T24.Ang.mul P e = mul' P e := by
  show (P >>> (408 + 18 * e)) &&& 262143 = _
  rw [show 262143 = 2^18 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl
theorem lam_lt (P v : ℕ) {f : ℕ} (hf : f < 2) : lam' P v f < 2^18 := by
  have : (P >>> (17 * v)) % 2^17 < 2^17 := Nat.mod_lt _ (by decide)
  unfold lam'; omega
theorem mul_lt' (P e : ℕ) : mul' P e < 2^18 := Nat.mod_lt _ (by decide)
theorem wf_lt (P f : ℕ) : wf P f < 2^40 := Nat.mod_lt _ (by decide)

/-- **One face.**  `a, b, c` are the vertices, `ea, eb, ec` the opposite edges, `o` the orientation, `la, lb, lc` the angle multipliers. -/
structure FaceNodes (G : ℕ → ℕ) (P LO HI a b c ea eb ec o la lb lc f : ℕ) (Ya Yb Yc : Fin 26 → ℕ) (l0 t : ℕ) : Prop where
  hl0 : l0 = min la (min lb lc)
  ht : t + 3 * 2^59 + wf P f * 2^19 + (mul' P ea + mul' P eb + mul' P ec) * 2^37 = 2^63 + 2^58
  da : Sid Ya o (xg G b c) (zg P ea) l0 (mul' P ea) (T24.Ang.rng LO ea) (T24.Ang.rng HI ea)
  db : Sid Yb (1 - o) (xg G a c) (zg P eb) l0 (mul' P eb) (T24.Ang.rng LO eb) (T24.Ang.rng HI eb)
  dc : Sid Yc o (xg G a b) (zg P ec) l0 (mul' P ec) (T24.Ang.rng LO ec) (T24.Ang.rng HI ec)
  ra : ∀ n : Fin 26, T24.Ang.rng LO ea ≤ n → (n : ℕ) ≤ T24.Ang.rng HI ea → ∀ k,
    Nod (sb n) k (Yb (st' (rw' k)) + Yc (st' (cl' k)) + Ya n) t l0 (la - l0) (lb - l0) (lc - l0) (mul' P ea) (mul' P eb) (mul' P ec)
  rb : ∀ n : Fin 26, (n : ℕ) < 8 → T24.Ang.rng LO eb ≤ n → (n : ℕ) ≤ T24.Ang.rng HI eb → ∀ k,
    Nod (sb n) k (Yc (st' (rw' k)) + Ya (st' (cl' k)) + Yb n) t l0 (lb - l0) (lc - l0) (la - l0) (mul' P eb) (mul' P ec) (mul' P ea)
  rc : ∀ n : Fin 26, (n : ℕ) < 8 → T24.Ang.rng LO ec ≤ n → (n : ℕ) ≤ T24.Ang.rng HI ec → ∀ k,
    Nod (sb n) k (Ya (st' (rw' k)) + Yb (st' (cl' k)) + Yc n) t l0 (lc - l0) (la - l0) (lb - l0) (mul' P ec) (mul' P ea) (mul' P eb)

theorem face2_spec {G : ℕ → ℕ} {P LO HI a b c ea eb ec o la lb lc f : ℕ} (ha : la < 2^18) (hb : lb < 2^18) (hc : lc < 2^18)
    (h : T24.Ang.face2 (G 0) (G 1) (G 2) (G 3) (G 4) (G 5) P LO HI a b c ea eb ec o la lb lc f = true) :
    ∃ Ya Yb Yc l0 t, FaceNodes G P LO HI a b c ea eb ec o la lb lc f Ya Yb Yc l0 t := by
  have m2 (x y : ℕ) : T24.Ang.min2 x y = min x y := by show x - (x - y) = _; omega
  have w : (P >>> (1596 + 40 * f)) &&& T24.Ang.ones 40 = wf P f := by
    rw [show T24.Ang.ones 40 = 2^40 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; rfl
  unfold T24.Ang.face2 T24.Ang.face3 at h
  simp only [oa, om, os, ol, or', on, op] at h
  rw [w, m2, m2, mul_eq', mul_eq', mul_eq'] at h
  have ka := mul_lt' P ea; have kb := mul_lt' P eb; have kc := mul_lt' P ec; have kw := wf_lt P f
  have hl : min la (min lb lc) < 2^18 := lt_of_le_of_lt (min_le_left _ _) ha
  obtain ⟨Ya, ea', qa⟩ := side_eq G P LO HI o b c ea hl ka
  obtain ⟨Yb, eb', qb⟩ := side_eq G P LO HI (1 - o) a c eb hl kb
  obtain ⟨Yc, ec', qc⟩ := side_eq G P LO HI o a b ec hl kc
  rw [ea', eb', ec', Nat.shiftLeft_eq, Nat.shiftLeft_eq] at h
  obtain ⟨r1, r2, r3⟩ := face4_spec (fun i => (qa i).1) (fun i => (qb i).1) (fun i => (qc i).1) (by omega) hl (by omega) (by omega) (by omega) ka kb kc h
  exact ⟨Ya, Yb, Yc, _, _, rfl, by omega, qa, qb, qc, r1, r2, r3⟩

/-- fields of a face -/
def fb (F f i s : ℕ) : ℕ := T24.Ang.bits (T24.Ang.bits F (40 * f) 40) i s
theorem fb_lt (F f i s : ℕ) : fb F f i s < 2^s := by
  show ((T24.Ang.bits F (40 * f) 40) >>> i) &&& (2^s - 1) < 2^s
  rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos s)
def FN (G : ℕ → ℕ) (P LO HI F f : ℕ) (Ya Yb Yc : Fin 26 → ℕ) (l0 t : ℕ) : Prop :=
  FaceNodes G P LO HI (fv F f 0) (fv F f 1) (fv F f 2) (fe F f 0) (fe F f 1) (fe F f 2) (fb F f 36 1)
    (lam' P (fv F f 0) (fb F f 37 1)) (lam' P (fv F f 1) (fb F f 38 1)) (lam' P (fv F f 2) (fb F f 39 1)) f Ya Yb Yc l0 t

theorem allFaces_spec {G : ℕ → ℕ} {P LO HI F : ℕ} (h : T24.Ang.allFaces (G 0) (G 1) (G 2) (G 3) (G 4) (G 5) P LO HI F = true) :
    ∀ f < 44, ∃ Ya Yb Yc l0 t, FN G P LO HI F f Ya Yb Yc l0 t := by
  have r (N : ℕ) : Nat.rec (motive := fun _ => Bool) true
      (fun f ih => T24.Ang.both (T24.Ang.face1 (G 0) (G 1) (G 2) (G 3) (G 4) (G 5) P LO HI f (T24.Ang.bits F (Nat.mul 40 f) 40)) ih) N = true →
      ∀ f < N, T24.Ang.face1 (G 0) (G 1) (G 2) (G 3) (G 4) (G 5) P LO HI f (T24.Ang.bits F (40 * f) 40) = true := by
    induction N with
    | zero => intro _ f hf; exact absurd hf (Nat.not_lt_zero f)
    | succ N ih =>
      intro a f hf
      have a' := (both_iff' _ _).mp a
      rcases Nat.lt_succ_iff_lt_or_eq.mp hf with g|g
      · exact ih a'.2 f g
      · subst g; exact a'.1
  intro f hf
  have k := r 44 h f hf
  unfold T24.Ang.face1 at k
  rw [lam_eq, lam_eq, lam_eq] at k
  exact face2_spec (lam_lt _ _ (fb_lt F f 37 1)) (lam_lt _ _ (fb_lt F f 38 1)) (lam_lt _ _ (fb_lt F f 39 1)) k
end P24.Ang
