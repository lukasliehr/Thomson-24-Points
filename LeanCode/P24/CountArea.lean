import P24.CountArc
import P24.SepAreaDef

/-! # The check of a polynomial lower bound `gram3 * L` of the area on the supported part of a box

With `g = gram3`, `D = 2 (1+u) (1+v) (1+w)`: `45 g L² D³ ≤ 4 la² (45 D² + 15 g D + 8 g²)`, degree `5 + 2 deg L` in each variable. -/

namespace P24.Sep
noncomputable section

section
variable {α : Type} (o : Ops α)
/-- `10³⁶` times the difference of the two sides. -/
def areaV (la : ℤ) (h1 h2 h3 : Half) (L : List (List (List ℤ))) (x y z : α) : α :=
  let X := affV o h1.l h1.w x
  let Y := affV o h2.l h2.w y
  let Z := affV o h3.l h3.w z
  let D := o.con 1000
  let gr := o.add (o.add (o.con (1000*1000*1000)) (o.neg (o.mul D (o.add (o.mul X X) (o.add (o.mul Y Y) (o.mul Z Z)))))) (o.mul (o.con 2) (o.mul X (o.mul Y Z)))
  let E := o.mul (o.con 2) (o.mul (o.add D X) (o.mul (o.add D Y) (o.add D Z)))
  let R := hor3 o x y z L
  o.add (o.mul (o.con (4*(la*la)*1000^6)) (o.add (o.mul (o.con 45) (o.mul E E)) (o.mul gr (o.add (o.mul (o.con 15) E) (o.mul (o.con 8) gr)))))
    (o.neg (o.mul (o.mul (o.con 45) gr) (o.mul (o.mul R R) (o.mul E (o.mul E E)))))
end

theorem area_par (la : ℤ) (h1 h2 h3 : Half) (L) : Par fun _ o x y z => areaV o la h1 h2 h3 L x y z := fun _ _ _ _ _ h _ _ _ _ _ _ hx hy hz => by
  have hX := aff_rel h h1.l h1.w hx
  have hY := aff_rel h h2.l h2.w hy
  have hZ := aff_rel h h3.l h3.w hz
  have hD := h.con 1000
  have hG := h.add (h.add (h.con (1000*1000*1000)) (h.neg (h.mul hD (h.add (h.mul hX hX) (h.add (h.mul hY hY) (h.mul hZ hZ)))))) (h.mul (h.con 2) (h.mul hX (h.mul hY hZ)))
  have hE := h.mul (h.con 2) (h.mul (h.add hD hX) (h.mul (h.add hD hY) (h.add hD hZ)))
  have hR := hor3_rel h hx hy hz L
  exact h.add (h.mul (h.con _) (h.add (h.mul (h.con 45) (h.mul hE hE)) (h.mul hG (h.add (h.mul (h.con 15) hE) (h.mul (h.con 8) hG)))))
    (h.neg (h.mul (h.mul (h.con 45) hG) (h.mul (h.mul hR hR) (h.mul hE (h.mul hE hE)))))

def areaB (z : Siz) (tr : Tri) (h1 h2 h3 : Half) (s t : Bool) (la : ℕ) (L : List (List (List ℤ))) : Bool :=
  decide (0 < la) && decide (0 ≤ z.m) && (decide (0 < h1.w) && decide (0 < h2.w) && decide (0 < h3.w)) &&
  (faceBand h1 && faceBand h2 && faceBand h3) &&
  chk z s t (fun _ o x y w => areaV o (la : ℤ) h1 h2 h3 L x y w) (fun _ o x y w => supV o z.m h1 h2 h3 x y w) tr

theorem loc_box {h : Half} {t : ℝ} (w : 0 < h.w) (b : InBand h t) : (h.l:ℝ) + h.w * loc h t = 1000 * t ∧ 0 ≤ loc h t ∧ loc h t ≤ 1 := by
  have w' : (0:ℝ) < h.w := by exact_mod_cast w
  unfold loc
  refine ⟨by field_simp; ring, div_nonneg (by linarith [b.1]) w'.le, ?_⟩
  rw [div_le_one w']; linarith [b.2]

theorem area_le {z : Siz} {tr : Tri} {h1 h2 h3 : Half} {s t : Bool} {la : ℕ} {L : List (List (List ℤ))}
    (k : areaB z tr h1 h2 h3 s t la L = true) {o1 o2 : Prop} (e1 : s = true → h1.l = h2.l ∧ h1.w = h2.w ∧ o1) (e2 : t = true → h2.l = h3.l ∧ h2.w = h3.w ∧ o2) :
    AreaLe h1 h2 h3 o1 o2 la L := by
  intro u v w bu bv bw q1 q2 sup
  unfold areaB faceBand at k
  simp only [Bool.and_eq_true, decide_eq_true_eq] at k
  obtain ⟨⟨⟨⟨la0, m0⟩, ⟨⟨w1, w2⟩, w3⟩⟩, ⟨⟨⟨f1, -⟩, ⟨f2, -⟩⟩, ⟨f3, -⟩⟩⟩, ck⟩ := k
  obtain ⟨x1, x2, x3⟩ := loc_box w1 bu
  obtain ⟨y1, y2, y3⟩ := loc_box w2 bv
  obtain ⟨z1, z2, z3⟩ := loc_box w3 bw
  have mono {h k : Half} {a b : ℝ} (e : h.l = k.l) (e' : h.w = k.w) (w : 0 < k.w) (ab : a ≤ b) : loc h a ≤ loc k b := by
    unfold loc; rw [e, e']
    exact div_le_div_of_nonneg_right (by linarith) (by exact_mod_cast w.le)
  have m0' : (0:ℝ) ≤ z.m := by exact_mod_cast m0
  have p := chk_sound (area_par la h1 h2 h3 L) (sup_par z.m h1 h2 h3) ck ⟨x2, x3⟩ ⟨y2, y3⟩ ⟨z2, z3⟩
    (fun e => mono (e1 e).1 (e1 e).2.1 w2 (q1 (e1 e).2.2)) (fun e => mono (e2 e).1 (e2 e).2.1 w3 (q2 (e2 e).2.2)) (by
      simp only [supV, affV, oR]
      rw [x1, y1, z1]
      have := sup.2
      unfold gram3 at this
      push_cast
      have n : (1.4112 * ((1 - u) * (1 - v) * (1 - w)) - 0.2944 * (1 + 2 * u * v * w - u ^ 2 - v ^ 2 - w ^ 2)) ≤ 0 := by linarith
      have := mul_nonpos_of_nonneg_of_nonpos m0' n
      linarith)
  simp only [areaV, affV, oR] at p
  rw [x1, y1, z1] at p
  change (0:ℝ) ≤ _ at p
  have hR : hor3 (⟨(· + ·), (· * ·), fun a => -a, fun c => (c : ℝ)⟩ : Ops ℝ) (loc h1 u) (loc h2 v) (loc h3 w) L = hor3 oR (loc h1 u) (loc h2 v) (loc h3 w) L := rfl
  rw [hR] at p
  generalize hor3 oR (loc h1 u) (loc h2 v) (loc h3 w) L = R at *
  have f1' : (411:ℝ) ≤ h1.l := by exact_mod_cast f1
  have f2' : (411:ℝ) ≤ h2.l := by exact_mod_cast f2
  have f3' : (411:ℝ) ≤ h3.l := by exact_mod_cast f3
  have u0 : 0 < 1 + u := by linarith [bu.1]
  have v0 : 0 < 1 + v := by linarith [bv.1]
  have w0 : 0 < 1 + w := by linarith [bw.1]
  have l0 : (0:ℝ) < la := by exact_mod_cast la0
  have g0 := sup.1
  have main : 45 * gram3 u v w * R ^ 2 * (2 * (1 + u) * (1 + v) * (1 + w)) ^ 3 ≤
      4 * (la:ℝ) ^ 2 * (45 * (2 * (1 + u) * (1 + v) * (1 + w)) ^ 2 + 15 * gram3 u v w * (2 * (1 + u) * (1 + v) * (1 + w)) + 8 * gram3 u v w ^ 2) := by
    refine le_of_mul_le_mul_left ?_ (show (0:ℝ) < 1000 ^ 12 by positivity)
    refine le_of_sub_nonneg (p.trans_eq ?_)
    unfold gram3
    push_cast
    ring
  have o := P24.Count.om_lower (p := gram3 u v w * R / la) u0 v0 w0 g0 (by linarith [bu.1, bv.1, bw.1]) (by
    rw [show 45 * (gram3 u v w * R / la) ^ 2 * (2 * (1 + u) * (1 + v) * (1 + w)) ^ 3 =
      gram3 u v w * (45 * gram3 u v w * R ^ 2 * (2 * (1 + u) * (1 + v) * (1 + w)) ^ 3) / la ^ 2 by field_simp, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left main g0.le
    linarith)
  rw [div_le_iff₀ l0] at o
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

/-! ### A common factor of the coefficients -/
def scl (c : ℤ) (L : List (List (List ℤ))) : List (List (List ℤ)) := L.map fun a => a.map fun b => b.map fun x => c * x

theorem hor_scl (c : ℤ) (x : ℝ) (l : List ℤ) : hor oR x (l.map fun a => c * a) = c * hor oR x l := by
  induction l with
  | nil => simp [hor, oR]
  | cons a l ih =>
    cases l with
    | nil => simp [hor, oR]
    | cons b l =>
      have e : ∀ (a b : ℤ) (l : List ℤ), hor oR x (a :: b :: l) = (a:ℝ) + x * hor oR x (b :: l) := fun _ _ _ => rfl
      rw [List.map_cons, List.map_cons, e, e, ← List.map_cons, ih]; push_cast; ring

theorem horG_scl (c x : ℝ) (l : List ℝ) : horG oR x (l.map fun a => c * a) = c * horG oR x l := by
  induction l with
  | nil => simp [horG, oR]
  | cons a l ih =>
    cases l with
    | nil => simp [horG]
    | cons b l =>
      have e : ∀ (a b : ℝ) (l : List ℝ), horG oR x (a :: b :: l) = a + x * horG oR x (b :: l) := fun _ _ _ => rfl
      rw [List.map_cons, List.map_cons, e, e, ← List.map_cons, ih]; ring

theorem hor3_scl (c : ℤ) (x y z : ℝ) (L) : hor3 oR x y z (scl c L) = c * hor3 oR x y z L := by
  unfold hor3 scl
  rw [← horG_scl]
  congr 1
  simp only [List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp]
  rw [← horG_scl]
  congr 1
  simp only [List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp]
  exact hor_scl c z l

theorem area_scale {h1 h2 h3 : Half} {o1 o2 : Prop} {la : ℕ} {L} (k : AreaLe h1 h2 h3 o1 o2 la L) (c : ℕ) : AreaLe h1 h2 h3 o1 o2 (c * la) (scl c L) := by
  intro u v w bu bv bw q1 q2 sup
  have := mul_le_mul_of_nonneg_left (k u v w bu bv bw q1 q2 sup) (Nat.cast_nonneg c : (0:ℝ) ≤ c)
  rw [hor3_scl]
  push_cast
  calc _ = (c:ℝ) * (gram3 u v w * hor3 oR (loc h1 u) (loc h2 v) (loc h3 w) L / 2 ^ 60) := by ring
    _ ≤ _ := this
    _ = _ := by ring

/-- Only the bands of the halves matter. -/
theorem area_congr {h1 h2 h3 k1 k2 k3 : Half} {o1 o2 : Prop} {la : ℕ} {L} (k : AreaLe h1 h2 h3 o1 o2 la L)
    (e1 : k1.l = h1.l ∧ k1.w = h1.w) (e2 : k2.l = h2.l ∧ k2.w = h2.w) (e3 : k3.l = h3.l ∧ k3.w = h3.w) : AreaLe k1 k2 k3 o1 o2 la L := by
  unfold AreaLe InBand loc at *
  rw [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2]
  exact k
end
end P24.Sep
