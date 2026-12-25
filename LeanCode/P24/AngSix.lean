import P24.AngPoint

/-! # The inequality of a face, whichever side is the short one -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
namespace P24.Ang
open T24.One P24.Curv P24.CaseGeometry
noncomputable section

/-- **One face.**  `N`, `W` : interval and position of every edge -/
theorem face_all {G : ℕ → ℕ} {P LO HI a b c ea eb ec o la lb lc f : ℕ} {Ya Yb Yc : Fin 26 → ℕ} {l0 t : ℕ}
    (F : FaceNodes G P LO HI a b c ea eb ec o la lb lc f Ya Yb Yc l0 t) {uu : ℕ → ℝ} {N : ℕ → ℕ} {W : ℕ → ℝ}
    (pa : Pick (rg LO ea) (rg HI ea) (uu ea) (N ea) (W ea)) (pb : Pick (rg LO eb) (rg HI eb) (uu eb) (N eb) (W eb)) (pc : Pick (rg LO ec) (rg HI ec) (uu ec) (N ec) (W ec))
    (ga : Gam (xg G b c)) (gb : Gam (xg G a c)) (gc : Gam (xg G a b))
    (ab : uu ea < 0.54 → 0.54 ≤ uu eb) (ac : uu ea < 0.54 → 0.54 ≤ uu ec) (bc : uu eb < 0.54 → 0.54 ≤ uu ec) :
    0 ≤ (2:ℝ)^58 - wf P f * 2^19 + 2^55 * (gf (xg G b c) (uu ea) + gf (xg G a c) (uu eb) + gf (xg G a b) (uu ec)) +
      (zv o (zg P ea) (N ea) (W ea) + zv (1 - o) (zg P eb) (N eb) (W eb) + zv o (zg P ec) (N ec) (W ec)) +
      2^39 * (la * angle (uu ea) (uu eb) (uu ec) + lb * angle (uu eb) (uu ec) (uu ea) + lc * angle (uu ec) (uu ea) (uu eb)) -
      2^39 * (mul' P ea * Ef hu (uu ea) (uu eb) (uu ec) + mul' P eb * Ef hu (uu eb) (uu ec) (uu ea) + mul' P ec * Ef hu (uu ec) (uu ea) (uu eb)) := by
  have ht : (t:ℝ) + 3 * 2^59 + wf P f * 2^19 + (mul' P ea + mul' P eb + mul' P ec) * 2^37 = 2^63 + 2^58 := by exact_mod_cast F.ht
  have l1 : l0 ≤ la := by rw [F.hl0]; exact min_le_left _ _
  have l2 : l0 ≤ lb := by rw [F.hl0]; exact (min_le_right _ _).trans (min_le_left _ _)
  have l3 : l0 ≤ lc := by rw [F.hl0]; exact (min_le_right _ _).trans (min_le_right _ _)
  have q (x : ℕ) (h : l0 ≤ x) : (l0:ℝ) + ((x - l0 : ℕ) : ℝ) = x := by rw [Nat.cast_sub h]; ring
  have da : ∀ p : Fin 26, Us (N ea) (W ea) p → (Ya p : ℤ) = vv o (xg G b c) (zg P ea) p - mc (xg G b c) l0 (mul' P ea) p := fun p hp => by
    have r := pa.rng p hp; exact (F.da p).2 (by rw [rng_rg]; exact r.1) (by rw [rng_rg]; exact r.2)
  have db : ∀ p : Fin 26, Us (N eb) (W eb) p → (Yb p : ℤ) = vv (1 - o) (xg G a c) (zg P eb) p - mc (xg G a c) l0 (mul' P eb) p := fun p hp => by
    have r := pb.rng p hp; exact (F.db p).2 (by rw [rng_rg]; exact r.1) (by rw [rng_rg]; exact r.2)
  have dc : ∀ p : Fin 26, Us (N ec) (W ec) p → (Yc p : ℤ) = vv o (xg G a b) (zg P ec) p - mc (xg G a b) l0 (mul' P ec) p := fun p hp => by
    have r := pc.rng p hp; exact (F.dc p).2 (by rw [rng_rg]; exact r.1) (by rw [rng_rg]; exact r.2)
  have lt8 {e : ℕ} (p : Pick (rg LO e) (rg HI e) (uu e) (N e) (W e)) (h : uu e < 0.54) (x : Fin 26) (hx : Us (N e) (W e) x) : (x : ℕ) < 8 := by
    have := p.weak h; rcases hx with ⟨e, -⟩ | ⟨e, -⟩ <;> omega
  by_cases hb : uu eb < 0.54
  · have ha' : 0.54 ≤ uu ea := by by_contra h; exact absurd (ab (not_le.mp h)) (not_le.mpr hb)
    have k := face_point pb.mem pc.mem pa.mem (pc.strong (bc hb)) (pa.strong ha') pb.wt pc.wt pa.wt gb gc ga db dc da fun p hp k => by
      have r := pb.rng p hp; exact F.rb p (lt8 pb hb p hp) (by rw [rng_rg]; exact r.1) (by rw [rng_rg]; exact r.2) k
    rw [← pa.eq, ← pb.eq, ← pc.eq, q _ l1, q _ l2, q _ l3] at k
    linarith
  · have hb := not_lt.mp hb
    by_cases hc : uu ec < 0.54
    · have ha' : 0.54 ≤ uu ea := by by_contra h; exact absurd (ac (not_le.mp h)) (not_le.mpr hc)
      have k := face_point pc.mem pa.mem pb.mem (pa.strong ha') (pb.strong hb) pc.wt pa.wt pb.wt gc ga gb dc da db fun p hp k => by
        have r := pc.rng p hp; exact F.rc p (lt8 pc hc p hp) (by rw [rng_rg]; exact r.1) (by rw [rng_rg]; exact r.2) k
      rw [← pa.eq, ← pb.eq, ← pc.eq, q _ l1, q _ l2, q _ l3] at k
      linarith
    · have hc := not_lt.mp hc
      have k := face_point pa.mem pb.mem pc.mem (pb.strong hb) (pc.strong hc) pa.wt pb.wt pc.wt ga gb gc da db dc fun p hp k => by
        have r := pa.rng p hp; exact F.ra p (by rw [rng_rg]; exact r.1) (by rw [rng_rg]; exact r.2) k
      rw [← pa.eq, ← pb.eq, ← pc.eq, q _ l1, q _ l2, q _ l3] at k
      linarith
end
end P24.Ang
