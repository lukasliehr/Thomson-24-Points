import P24.PriceTree
import P24.PriceAreaS
import P24.SharePol
import P24.FaceBulkY
/-!
# The face function of a table, and the boxes with trees
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace P24.PriceCalc
open Finset P24.PC P24.CaseGeometry P24.Curv P24.Price

/-- the sizes of the entries -/
def szB (T : T24.Price.Tb) : Bool :=
  ((List.range T.n).all fun a => Nat.ble (T24.Price.nth T.lam a) 1099511627776 && (List.range T.n).all fun b => Nat.ble (T24.Price.hw T a b) 35184372088832) &&
  T.fcs.all fun f => (Nat.blt f.a T.n && (Nat.blt f.b T.n && Nat.blt f.c T.n)) && Nat.ble f.w 1099511627776
theorem sz_ok : T24.Price.tbs.all szB = true := by decide +kernel
theorem nth_eq (l : List ℕ) (i : ℕ) : P24.PC.nth l i = T24.Price.nth l i := rfl
section
variable {T : T24.Price.Tb} (hT : T ∈ T24.Price.tbs)
include hT
theorem lam_le {a : ℕ} (ha : a < T.n) : T24.Price.nth T.lam a ≤ 2^40 := by
  have h := List.all_eq_true.mp sz_ok T hT
  have h := (Bool.and_eq_true_iff.mp h).1
  exact Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp (range_all h ha)).1
theorem hw_le {a b : ℕ} (ha : a < T.n) (hb : b < T.n) : T24.Price.hw T a b ≤ 2^45 := by
  have h := List.all_eq_true.mp sz_ok T hT
  have h := (Bool.and_eq_true_iff.mp h).1
  exact Nat.le_of_ble_eq_true (range_all (Bool.and_eq_true_iff.mp (range_all h ha)).2 hb)
theorem fcs_sz {f : T24.Price.Fc} (hf : f ∈ T.fcs) : f.a < T.n ∧ f.b < T.n ∧ f.c < T.n ∧ f.w ≤ 2^40 := by
  have h := List.all_eq_true.mp sz_ok T hT
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 f hf
  obtain ⟨p, q⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨p1, p2⟩ := Bool.and_eq_true_iff.mp p
  obtain ⟨p2, p3⟩ := Bool.and_eq_true_iff.mp p2
  exact ⟨r_blt.mp p1, r_blt.mp p2, r_blt.mp p3, Nat.le_of_ble_eq_true q⟩
end
theorem Ze_comm (T : T24.Price.Tb) (a b : ℕ) (x : T24.Price.Fa) : Ze T a b x = Ze T b a x := by
  have e1 : (x.z.map fun r => P24.Price.ent r a * P24.Price.ent r b) = x.z.map fun r => P24.Price.ent r b * P24.Price.ent r a := List.map_congr_left fun r _ => by ring
  have e2 : (x.pq.map fun r => P24.Price.ent r a * P24.Price.ent r (T.n + b) + P24.Price.ent r (T.n + a) * P24.Price.ent r b + 2 * (P24.Price.ent r (T.n + a) * P24.Price.ent r (T.n + b))) =
      x.pq.map fun r => P24.Price.ent r b * P24.Price.ent r (T.n + a) + P24.Price.ent r (T.n + b) * P24.Price.ent r a + 2 * (P24.Price.ent r (T.n + b) * P24.Price.ent r (T.n + a)) := List.map_congr_left fun r _ => by ring
  have e3 : (x.pq.map fun r => rs T r a * rs T r b) = x.pq.map fun r => rs T r b * rs T r a := List.map_congr_left fun r _ => by ring
  rw [Ze, Ze, e1, e2, e3]
theorem side_comm (T : T24.Price.Tb) (a b : ℕ) (t : ℝ) : side T a b t = side T b a t := by
  rw [side, side, show Ze T a b = Ze T b a from funext fun x => Ze_comm T a b x]
theorem side_ord {T : T24.Price.Tb} (hT : T ∈ T24.Price.tbs) {a b : ℕ} (ha : a < T.n) (hb : b < T.n) :
    ∃ c, Cw (ord a b fun p q => T24.Price.polE T p q) c ∧ ∀ t, fE t / 2 + cpv c YD t = side T a b t := by
  rw [ord, r_cnd]; split_ifs with g
  · obtain ⟨c, h1, h2⟩ := polE_spec hT ha hb
    exact ⟨c, h1, fun t => by rw [h2, side, pot, fE]; ring⟩
  · obtain ⟨c, h1, h2⟩ := polE_spec hT hb ha
    exact ⟨c, h1, fun t => by rw [side_comm, h2, side, pot, fE]; ring⟩
/-- **one side of a face**: the polynomial of the certificate and the check of its lanes -/
theorem side_poly {T : T24.Price.Tb} (hT : T ∈ T24.Price.tbs) {C Y : List ℕ} (hy : ysOK T C Y = true) {a b : ℕ} (ha : a < T.n) (hb : b < T.n) :
    ∃ c, Cw (ord a b fun p q => P24.PC.nth C (pix T.n p q)) c ∧ yOK (ord a b fun p q => P24.PC.nth C (pix T.n p q)) (ord a b fun p q => P24.PC.nth Y (pix T.n p q)) = true ∧
      ∀ t, side T a b t = fE t / 2 + cpv c YD t := by
  rcases le_total a b with h | h
  · obtain ⟨c, h1, h2⟩ := polE_spec hT ha hb
    obtain ⟨g1, g2⟩ := ysOK_sound hy h hb
    have o (k : ℕ → ℕ → ℕ) : ord a b k = k a b := by rw [ord, r_cnd, if_pos (r_ble.mpr h)]
    rw [o, o]
    refine ⟨c, g1 ▸ h1, g2, fun t => ?_⟩
    rw [h2, side, pot, fE]; ring
  · obtain ⟨c, h1, h2⟩ := polE_spec hT hb ha
    obtain ⟨g1, g2⟩ := ysOK_sound hy h ha
    have o (k : ℕ → ℕ → ℕ) : ord a b k = k b a := by
      rw [ord, r_cnd]; split_ifs with g
      · have := le_antisymm h (r_ble.mp g); rw [this]
      · rfl
    rw [o, o]
    refine ⟨c, g1 ▸ h1, g2, fun t => ?_⟩
    rw [side_comm, h2, side, pot, fE]; ring
theorem upd_spec (w x : ℕ) : (w : ℝ) * x / 10^9 ≤ (upd w x : ℕ) := by
  have h : w * x ≤ upd w x * 10^9 := by
    rw [upd]; simp only [r_div, r_add, r_mul]
    omega
  rw [div_le_iff₀ (by norm_num)]; exact_mod_cast h
theorem upd_le {w x : ℕ} : upd w x ≤ w * x + 1 := by
  rw [upd]; simp only [r_div, r_add, r_mul]; omega
theorem yd_le : 24 * 2^68 ≤ YD := by decide +kernel
theorem w0_le : Nat.shiftLeft 16 78 ≤ 2^100 := by decide +kernel
theorem pw_c (k : ℕ) : ((pw k : ℕ) : ℝ) = 2^k := by rw [r_pw, Nat.cast_pow, Nat.cast_ofNat]
theorem sh_c (a k : ℕ) : ((Nat.shiftLeft a k : ℕ) : ℝ) = a * 2^k := by rw [r_shl, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
/-- the function of the trees is at most the face function minus the price -/
theorem mkF_ok {T : T24.Price.Tb} (hT : T ∈ T24.Price.tbs) {C Y : List ℕ} (hy : ysOK T C Y = true) {f : T24.Price.Fc} (hf : f ∈ T.fcs) :
    ∃ c1 c2 c3, FnOk (mkF T C f.a f.b f.c f.w) c1 c2 c3 ∧ ∀ u v w, Fv (mkF T C f.a f.b f.c f.w) c1 c2 c3 u v w ≤ faceF T f.a f.b f.c u v w - ((f.w : ℝ) - 16 * 10^9) / 10^9 := by
  obtain ⟨ha, hb, hc, hw'⟩ := fcs_sz hT hf
  obtain ⟨c1, p1, -, e1⟩ := side_poly hT hy hb hc
  obtain ⟨c2, p2, -, e2⟩ := side_poly hT hy hc ha
  obtain ⟨c3, p3, -, e3⟩ := side_poly hT hy ha hb
  refine ⟨c1, c2, c3, ⟨p1, p2, p3, le_rfl, yd_le, (lam_le hT ha).trans (by norm_num), (lam_le hT hb).trans (by norm_num), (lam_le hT hc).trans (by norm_num), hw_le hT hb hc, hw_le hT hc ha, hw_le hT ha hb, ?_, w0_le⟩, fun u v w => ?_⟩
  · have q : pw 78 = 2^78 := r_pw 78
    show upd f.w (pw 78) ≤ 2^100
    rw [upd]; simp only [r_div, r_add, r_mul, q]
    have := Nat.mul_le_mul_right (2^78) hw'
    omega
  · have q : ((pw 78 : ℕ) : ℝ) = 2^78 := pw_c 78
    have U := upd_spec f.w (pw 78)
    rw [q] at U
    have w0 : ((Nat.shiftLeft 16 78 : ℕ) : ℝ) = 16 * 2^78 := sh_c 16 78
    have U' : ((f.w : ℝ) - 16 * 10^9) / 10^9 ≤ (((upd f.w (pw 78) : ℕ) : ℝ) - 16 * 2^78) / 2^78 := by
      rw [sub_div, sub_div, mul_div_assoc, div_self (by norm_num), mul_div_assoc, div_self (by norm_num)]
      refine sub_le_sub_right ?_ _
      rw [le_div_iff₀ (by norm_num)]
      refine le_trans (le_of_eq ?_) U
      ring
    rw [Fv, faceF, e1, e2, e3, hE_eq, hE_eq, hE_eq, lam, lam, lam, hin, hin, hin]
    simp only [mkF, nth_eq, Nat.cast_one, one_mul]
    rw [w0]
    generalize ((upd f.w (pw 78) : ℕ) : ℝ) = W at *
    linarith
/-- **the boxes of a face** -/
theorem box_face {T : T24.Price.Tb} (hT : T ∈ T24.Price.tbs) {C Y : List ℕ} (hy : ysOK T C Y = true) {f : T24.Price.Fc} (hf : f ∈ T.fcs) {t : BT} {a1 b1 a2 b2 a3 b3 : ℕ}
    (h : t.ok (mkF T C f.a f.b f.c f.w) false a1 b1 a2 b2 a3 b3 = true) {u v w : ℝ} (u1 : (a1:ℝ) ≤ 40000 * u) (u2 : 40000 * u ≤ b1) (v1 : (a2:ℝ) ≤ 40000 * v) (v2 : 40000 * v ≤ b2)
    (w1 : (a3:ℝ) ≤ 40000 * w) (w2 : 40000 * w ≤ b3) : 0 < gram3 u v w ∧ ((f.w : ℝ) - 16 * 10^9) / 10^9 ≤ faceF T f.a f.b f.c u v w := by
  obtain ⟨c1, c2, c3, ok, le⟩ := mkF_ok hT hy hf
  have no {p : Prop} : (false = true → p) := fun h => absurd h (by decide)
  obtain ⟨d, p⟩ := tree_sound ok (su := false) (u := u) (v := v) (w := w) no t h ⟨u1, no, u2⟩ ⟨v1, no, v2⟩ ⟨w1, no, w2⟩
  have := le u v w
  exact ⟨by rw [gram_Dl]; exact d, by linarith⟩
end P24.PriceCalc
