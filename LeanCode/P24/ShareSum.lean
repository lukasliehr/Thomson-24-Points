import P24.ShareGram
import P24.ShareTab
import P24.PriceCalcHpos
/-! # The energy is at least the sum of the prices (A26), and the score is below the threshold -/
set_option linter.style.longLine false
namespace P24.Price
open Finset CaseGeometry Hull24 PriceCalc
open scoped RealInnerProductSpace
open T24.Price (Tb Fa Fc Ne tbs dg hw)
noncomputable section
/-! ### One face -/
theorem Ze_symm (T : Tb) (a b : ℕ) (x : Fa) : Ze T a b x = Ze T b a x := by
  unfold Ze
  have h1 : (x.z.map fun r => ent r a * ent r b) = x.z.map fun r => ent r b * ent r a := List.map_congr_left fun r _ => mul_comm _ _
  have h2 : (x.pq.map fun r => rs T r a * rs T r b) = x.pq.map fun r => rs T r b * rs T r a := List.map_congr_left fun r _ => mul_comm _ _
  have h3 : (x.pq.map fun r => ent r a * ent r (T.n + b) + ent r (T.n + a) * ent r b + 2 * (ent r (T.n + a) * ent r (T.n + b))) =
      x.pq.map fun r => ent r b * ent r (T.n + a) + ent r (T.n + b) * ent r a + 2 * (ent r (T.n + b) * ent r (T.n + a)) := List.map_congr_left fun r _ => by ring
  rw [h1, h2, h3]
theorem Zm_symm (T : Tb) (m a b : ℕ) (x : Fa) : Zm T m a b x = Zm T m b a x := by
  unfold Zm
  have h1 : (x.z.map fun r => ent r a * ent r b) = x.z.map fun r => ent r b * ent r a := List.map_congr_left fun r _ => mul_comm _ _
  have h2 : (x.pq.map fun r => rs T r a * rs T r b) = x.pq.map fun r => rs T r b * rs T r a := List.map_congr_left fun r _ => mul_comm _ _
  have h3 : (x.pq.map fun r => ent r (T.n + a) * ent r (T.n + b)) = x.pq.map fun r => ent r (T.n + b) * ent r (T.n + a) := List.map_congr_left fun r _ => mul_comm _ _
  rw [h1, h2, h3]
theorem side_symm (T : Tb) (a b : ℕ) (t : ℝ) : side T a b t = side T b a t := by
  unfold side; rw [show Ze T a b = Ze T b a from funext (Ze_symm T a b)]
theorem hin_symm {T : Tb} (h : T ∈ tbs) {a b : ℕ} (ha : a < T.n) (hb : b < T.n) : hin T a b = hin T b a := by unfold hin; rw [hw_symm h ha hb]
/-- negated price of a vertex, per face -/
def vv (T : Tb) (a : ℕ) : ℝ := (T24.Price.nth T.v a : ℝ) / dg T a
/-- bound of the face entry of a score -/
def cap (T : Tb) (f0 : ℕ) (a b c : ℕ) (u v w : ℝ) : ℝ := 10^9 * faceF T a b c u v w - (vv T a + vv T b + vv T c) - ((f0 : ℝ) / 420 - 16 * 10^9)
section
variable {T : Tb} (hT : T ∈ tbs) (f0 : ℕ) {a b c : ℕ} (ha : a < T.n) (hb : b < T.n) (hc : c < T.n) (u v w : ℝ)
include hT ha hb hc
theorem cap_12 : cap T f0 b a c v u w = cap T f0 a b c u v w := by
  unfold cap faceF
  rw [side_symm T a c, side_symm T c b, side_symm T b a, angle_sw v u w, angle_sw u w v, angle_sw w v u, hinge_sw v u w, hinge_sw u w v, hinge_sw w v u, angle_sw v w u,
    hin_symm hT ha hc, hin_symm hT hc hb, hin_symm hT hb ha, hinge_sw v w u, angle_sw u v w, angle_sw w u v, hinge_sw u v w, hinge_sw w u v]; ring
theorem cap_23 : cap T f0 a c b u w v = cap T f0 a b c u v w := by
  unfold cap faceF
  rw [side_symm T c b, side_symm T b a, side_symm T a c, angle_sw u w v, angle_sw w v u, angle_sw v u w, hinge_sw u w v, hinge_sw w v u, hinge_sw v u w, angle_sw v w u,
    hin_symm hT ha hc, hin_symm hT hc hb, hin_symm hT hb ha, hinge_sw v w u, angle_sw u v w, angle_sw w u v, hinge_sw u v w, hinge_sw w u v]; ring
end
theorem dom_12 {u v w : ℝ} (h : FaceDom u v w) : FaceDom v u w := ⟨h.2.1, h.1, h.2.2.1, h.2.2.2.1.symm, h.2.2.2.2.2, h.2.2.2.2.1⟩
theorem dom_23 {u v w : ℝ} (h : FaceDom u v w) : FaceDom u w v := ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.symm⟩
theorem vd_val {T : Tb} {a : ℕ} (h4 : 4 ≤ dg T a) (h7 : dg T a ≤ 7) : (T24.Price.vd T a : ℝ) = 420 * vv T a := by
  unfold T24.Price.vd vv
  change ((T24.Price.nth T.v a * (420 / dg T a) : ℕ) : ℝ) = _
  have : dg T a = 4 ∨ dg T a = 5 ∨ dg T a = 6 ∨ dg T a = 7 := by omega
  rcases this with h | h | h | h <;> rw [h] <;> norm_num <;> ring
section
variable {T : Tb} (hT : T ∈ tbs) (hF : FaceP T) {sk : ℕ} {ln : ℕ → ℕ → ℕ → ℕ} {ps : List ℕ} {th p0 f0 : ℕ} (hl : T24.Price.lk T sk ln ps th p0 f0 ≠ 0)
include hT hF hl
/-- all six orders at once, sorted labels -/
theorem face_sorted {a b c : ℕ} (hc : c < T.n) (ab : a ≤ b) (bc : b ≤ c) (four : is4 T a + is4 T b + is4 T c ≤ 1) (ua : Used sk a) (ub : Used sk b) (uc : Used sk c)
    (da : 4 ≤ dg T a ∧ dg T a ≤ 7) (db : 4 ≤ dg T b ∧ dg T b ≤ 7) (dc : 4 ≤ dg T c ∧ dg T c ≤ 7) {u v w : ℝ} (d : FaceDom u v w) :
    let A := T24.Price.nth ps a; let B := T24.Price.nth ps b; let C := T24.Price.nth ps c; let R := cap T f0 a b c u v w
    ((ln (4 + A) B C : ℝ) ≤ R ∧ (ln (4 + A) C B : ℝ) ≤ R ∧ (ln (4 + B) A C : ℝ) ≤ R) ∧ ((ln (4 + B) C A : ℝ) ≤ R ∧ (ln (4 + C) A B : ℝ) ≤ R ∧ (ln (4 + C) B A : ℝ) ≤ R) := by
  obtain ⟨f, hf, rfl, rfl, rfl⟩ := fcs_ex hT (by omega) (by omega) hc ab bc four
  have p := (hF f hf u v w d).2
  have k := lk_fcs hl hf ua ub uc
  have va := vd_val da.1 da.2; have vb := vd_val db.1 db.2; have vc := vd_val dc.1 dc.2
  have go {x : ℕ} (h : 420 * x + (f0 + (T24.Price.vd T f.a + (T24.Price.vd T f.b + T24.Price.vd T f.c))) ≤ 420 * f.w) : (x : ℝ) ≤ cap T f0 f.a f.b f.c u v w := by
    have h : ((420 * x + (f0 + (T24.Price.vd T f.a + (T24.Price.vd T f.b + T24.Price.vd T f.c))) : ℕ) : ℝ) ≤ ((420 * f.w : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at h
    rw [va, vb, vc] at h
    rw [div_le_iff₀ (by norm_num)] at p
    unfold cap; linarith
  exact ⟨⟨go k.1.1, go k.1.2.1, go k.1.2.2⟩, go k.2.1, go k.2.2.1, go k.2.2.2⟩
theorem face_any {a b c : ℕ} (ha : a < T.n) (hb : b < T.n) (hc : c < T.n) (four : is4 T a + is4 T b + is4 T c ≤ 1) (ua : Used sk a) (ub : Used sk b) (uc : Used sk c)
    (da : 4 ≤ dg T a ∧ dg T a ≤ 7) (db : 4 ≤ dg T b ∧ dg T b ≤ 7) (dc : 4 ≤ dg T c ∧ dg T c ≤ 7) {u v w : ℝ} (d : FaceDom u v w) :
    (ln (4 + T24.Price.nth ps c) (T24.Price.nth ps a) (T24.Price.nth ps b) : ℝ) ≤ cap T f0 a b c u v w := by
  rcases le_total a b with ab | ab <;> rcases le_total b c with bc | bc <;> rcases le_total a c with ac | ac
  · exact (face_sorted hT hF hl hc ab bc four ua ub uc da db dc d).2.2.1
  · exact (face_sorted hT hF hl hc ab bc four ua ub uc da db dc d).2.2.1
  · -- a ≤ c ≤ b
    rw [← cap_23 hT f0 ha hb hc]
    exact (face_sorted hT hF hl hb ac bc (by omega) ua uc ub da dc db (dom_23 d)).1.2.2
  · -- c ≤ a ≤ b
    rw [← cap_23 hT f0 ha hb hc, ← cap_12 hT f0 ha hc hb]
    exact (face_sorted hT hF hl hb ac ab (by omega) uc ua ub dc da db (dom_12 (dom_23 d))).1.1
  · -- b ≤ a ≤ c
    rw [← cap_12 hT f0 ha hb hc]
    exact (face_sorted hT hF hl hc ab ac (by omega) ub ua uc db da dc (dom_12 d)).2.2.2
  · -- b ≤ c ≤ a
    rw [← cap_12 hT f0 ha hb hc, ← cap_23 hT f0 hb ha hc]
    exact (face_sorted hT hF hl ha bc ac (by omega) ub uc ua db dc da (dom_23 (dom_12 d))).2.1
  · -- c ≤ b ≤ a
    rw [← cap_12 hT f0 ha hb hc, ← cap_23 hT f0 hb ha hc, ← cap_12 hT f0 hb hc ha]
    exact (face_sorted hT hF hl ha bc ab (by omega) uc ub ua dc db da (dom_12 (dom_23 (dom_12 d)))).1.2.1
  · rw [← cap_12 hT f0 ha hb hc, ← cap_23 hT f0 hb ha hc, ← cap_12 hT f0 hb hc ha]
    exact (face_sorted hT hF hl ha bc ab (by omega) uc ub ua dc db da (dom_12 (dom_23 (dom_12 d)))).1.2.1
end
/-! ### One nonadjacent pair -/
/-- the interval for `m` common neighbours -/
def InI (m : ℕ) (t : ℝ) : Prop := (m = 0 ∧ -1 ≤ t ∧ t ≤ 0.251) ∨ (m = 1 ∧ -0.662 ≤ t ∧ t ≤ 0.486) ∨ (m = 2 ∧ -0.501 ≤ t ∧ t ≤ 0.54) ∨ (m = 3 ∧ -0.501 ≤ t ∧ t ≤ 0.4866)
section
variable {T : Tb} (hT : T ∈ tbs) (hP : PairP T) {sk : ℕ} {ln : ℕ → ℕ → ℕ → ℕ} {ps : List ℕ} {th p0 f0 : ℕ} (hl : T24.Price.lk T sk ln ps th p0 f0 ≠ 0)
include hT hP hl
theorem pair_sorted {a b : ℕ} (hb : b < T.n) (ab : a ≤ b) (ua : Used sk a) (ub : Used sk b) {m : ℕ} {t : ℝ} (h : InI m t) :
    let R := 3 * (10^9 * (pot t - 2 * leg T (Zm T m a b) t) - ((p0 : ℝ) - 68719476736))
    (ln m (T24.Price.nth ps a) (T24.Price.nth ps b) : ℝ) ≤ R ∧ (ln m (T24.Price.nth ps b) (T24.Price.nth ps a) : ℝ) ≤ R := by
  obtain ⟨e, he, rfl, rfl⟩ := non_ex hT (by omega) hb ab
  obtain ⟨⟨a0, a1, a2, a3⟩, b0, b1, b2, b3⟩ := lk_non hl he ua ub
  obtain ⟨q0, q1, q2, q3⟩ := hP e he
  have go {x q : ℕ} {r : ℝ} (h : x + 3 * p0 ≤ 3 * (q + 68719476736)) (k : (q : ℝ) / 10^9 ≤ r) : (x : ℝ) ≤ 3 * (10^9 * r - ((p0 : ℝ) - 68719476736)) := by
    have h : ((x + 3 * p0 : ℕ) : ℝ) ≤ ((3 * (q + 68719476736) : ℕ) : ℝ) := Nat.cast_le.mpr h
    push_cast at h
    rw [div_le_iff₀ (by norm_num)] at k
    linarith
  rcases h with ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · exact ⟨go a0 (q0 t h1 h2), go b0 (q0 t h1 h2)⟩
  · exact ⟨go a1 (q1 t h1 h2), go b1 (q1 t h1 h2)⟩
  · exact ⟨go a2 (q2 t h1 h2), go b2 (q2 t h1 h2)⟩
  · exact ⟨go a3 (q3 t h1 h2), go b3 (q3 t h1 h2)⟩
theorem pair_any {a b : ℕ} (ha : a < T.n) (hb : b < T.n) (ua : Used sk a) (ub : Used sk b) {m : ℕ} {t : ℝ} (h : InI m t) :
    (ln m (T24.Price.nth ps a) (T24.Price.nth ps b) : ℝ) ≤ 3 * (10^9 * (pot t - 2 * leg T (Zm T m a b) t) - ((p0 : ℝ) - 68719476736)) := by
  rcases le_total a b with ab | ab
  · exact (pair_sorted hT hP hl hb ab ua ub h).1
  · rw [show Zm T m a b = Zm T m b a from funext (Zm_symm T m a b)]
    exact (pair_sorted hT hP hl ha ab ub ua h).2
end
/-! ### The sums -/
/-- sum over the ordered pairs of different vertices that are not adjacent -/
def T0s (G : AdjTable) (f : Label → Label → ℝ) : ℝ := ∑ i, ∑ j, if i = j ∨ G i j = true then 0 else f i j
theorem split3 {G : AdjTable} (m : Mesh G) (A : Label → ℝ) (B C : Label → Label → ℝ) : ∑ i, ∑ j, tri3 G A B C i j = ∑ i, A i + T2s G B + T0s G C := by
  unfold T2s T0s
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have : A i = ∑ j, if i = j then A i else 0 := by rw [sum_ite_eq]; simp
  rw [this, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold tri3
  by_cases ij : i = j
  · subst ij; simp [m.loop]
  · by_cases k : G i j = true <;> simp [ij, k]
theorem T0s_mono {G : AdjTable} {f g : Label → Label → ℝ} (h : ∀ i j, i ≠ j → G i j = false → f i j ≤ g i j) : T0s G f ≤ T0s G g := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split_ifs with t
  · exact le_rfl
  · obtain ⟨t1, t2⟩ := not_or.mp t; exact h i j t1 (by simpa using t2)
theorem T0s_lin (G : AdjTable) (x y : ℝ) (f g : Label → Label → ℝ) : T0s G (fun i j => x * f i j + y * g i j) = x * T0s G f + y * T0s G g := by
  unfold T0s
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> ring
theorem T2s_lin (G : AdjTable) (x y : ℝ) (f g : Label → Label → ℝ) : T2s G (fun i j => x * f i j + y * g i j) = x * T2s G f + y * T2s G g := by
  unfold T2s
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs <;> ring
/-- there are 420 ordered pairs -/
theorem T0s_one {G : AdjTable} (A : Adm G) (x : ℝ) : T0s G (fun _ _ => x) = 420 * x := by
  have h := split3 A.mesh (fun _ => x) (fun _ _ => x) (fun _ _ => x)
  have t2 : T2s G (fun _ _ => x) = 132 * x := by
    have e : T2s G (fun _ _ => x) = ∑ i, (deg G i : ℝ) * x := by
      unfold T2s; refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
    rw [e, ← sum_mul]
    have : (∑ i, (deg G i : ℝ)) = 132 := by exact_mod_cast A.sum
    rw [this]
  have l : ∑ i, ∑ j, tri3 G (fun _ => x) (fun _ _ => x) (fun _ _ => x) i j = 576 * x := by
    simp only [tri3, ite_self, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rw [l, t2] at h
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  push_cast at h; linarith
theorem pot_dist {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (i j : Label) : ‖Y i - Y j‖⁻¹ = pot (prod Y i j) := by
  unfold pot prod
  have : ‖Y i - Y j‖ ^ 2 = 2 - 2 * ⟪Y i, Y j⟫ := by rw [norm_sub_sq_real, hY, hY]; ring
  rw [← this, Real.sqrt_sq (norm_nonneg _), one_div]
theorem energy_two {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) {G : AdjTable} (m : Mesh G) : 2 * energy Y = T2s G (fun i j => pot (prod Y i j)) + T0s G (fun i j => pot (prod Y i j)) := by
  have h := split3 m (fun _ => 0) (fun i j => pot (prod Y i j)) (fun i j => pot (prod Y i j))
  rw [sum_const_zero, zero_add] at h
  rw [← h]; unfold energy
  rw [half_sum' (fun i j => ‖Y i - Y j‖⁻¹) (fun i j => by rw [norm_sub_rev]) fun i => by simp]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold tri3
  by_cases ij : i = j
  · subst ij; simp
  · rw [if_neg ij, ite_self, pot_dist hY]
/-- everything that is known about the configuration -/
structure Known (Y : Config) (A : Faceted Y) : Prop extends Ctx Y A where
  ivl : ∀ i j, i ≠ j → A.tab i j = false → InI (com A.tab i j).card (prod Y i j)
section
variable {Y : Config} {A : Faceted Y} (K : Known Y A) {T : Tb} (hT : T ∈ tbs) (hF : FaceP T) (hP : PairP T) (hV : VertP T)
  {sk : ℕ} {ln : ℕ → ℕ → ℕ → ℕ} {ps : List ℕ} {th p0 f0 : ℕ} (hl : T24.Price.lk T sk ln ps th p0 f0 ≠ 0)
  {a : Label → ℕ} (la : ∀ i, a i < T.n) (da : ∀ i, dg T (a i) = deg A.tab i) (ua : ∀ i, Used sk (a i))
include K hT hF hP hV hl la da ua
/-- sum of the face functions -/
theorem face_total : T3s A.tab (fun i j k => faceF T (a i) (a j) (a k) (prod Y j k) (prod Y k i) (prod Y i j)) ≤
    6 * T2s A.tab (fun i j => side T (a i) (a j) (prod Y i j)) + 12 * Real.pi * ∑ i, lam T (a i) := by
  have m := K.adm.mesh
  set g : Label → Label → Label → ℝ := fun i j k => side T (a j) (a k) (prod Y j k) + lam T (a i) * angle (prod Y j k) (prod Y k i) (prod Y i j) -
    hin T (a j) (a k) * polyH (prod Y j k) * hinge (prod Y j k) (prod Y k i) (prod Y i j) with hg
  have e : (fun i j k => faceF T (a i) (a j) (a k) (prod Y j k) (prod Y k i) (prod Y i j)) = fun i j k => (g i j k + g j k i) + g k i j := by
    funext i j k; simp only [hg, faceF]; ring
  have r1 := T3s_rot A.tab g
  have r2 := T3s_rot A.tab (fun i j k => g j k i)
  have sp : T3s A.tab (fun i j k => faceF T (a i) (a j) (a k) (prod Y j k) (prod Y k i) (prod Y i j)) = 3 * T3s A.tab g := by
    rw [e, T3s_add, T3s_add, r1]; rw [r2, r1]; ring
  have eg : T3s A.tab g = 2 * T2s A.tab (fun i j => side T (a i) (a j) (prod Y i j)) + 4 * Real.pi * ∑ i, lam T (a i) -
      T3s A.tab (fun i j k => hin T (a j) (a k) * polyH (prod Y j k) * hinge (prod Y j k) (prod Y k i) (prod Y i j)) := by
    rw [← K.angle_sum fun i => lam T (a i), ← T3s_pair m, ← T3s_rot A.tab fun i j k => side T (a i) (a j) (prod Y i j), ← T3s_add, ← T3s_sub]
  have hh := K.hinge_sum (h := fun i j => hin T (a i) (a j) * polyH (prod Y i j)) fun i j h =>
    mul_nonneg (by unfold hin; positivity) (PriceH.polyH_nonneg (K.lo i j h).le (K.hi i j (m.distinct h)))
  rw [sp, eg]; linarith
/-- **A26**: the score is below the threshold -/
theorem score_lt : (∑ i, ∑ j, if i = j then 0 else if A.tab i j = true then ∑ k ∈ com A.tab i j, ln (4 + T24.Price.nth ps (a k)) (T24.Price.nth ps (a i)) (T24.Price.nth ps (a j))
    else ln (com A.tab i j).card (T24.Price.nth ps (a i)) (T24.Price.nth ps (a j))) < th := by
  have m := K.adm.mesh
  have hY := K.low.1.2
  have dd (i) : 4 ≤ dg T (a i) ∧ dg T (a i) ≤ 7 := by rw [da]; exact ⟨K.adm.low i, K.adm.high i⟩
  -- the score as two sums
  have sc : (((∑ i, ∑ j, if i = j then 0 else if A.tab i j = true then ∑ k ∈ com A.tab i j, ln (4 + T24.Price.nth ps (a k)) (T24.Price.nth ps (a i)) (T24.Price.nth ps (a j))
      else ln (com A.tab i j).card (T24.Price.nth ps (a i)) (T24.Price.nth ps (a j)) : ℕ)) : ℝ) =
      T3s A.tab (fun i j k => (ln (4 + T24.Price.nth ps (a k)) (T24.Price.nth ps (a i)) (T24.Price.nth ps (a j)) : ℝ)) +
      T0s A.tab (fun i j => (ln (com A.tab i j).card (T24.Price.nth ps (a i)) (T24.Price.nth ps (a j)) : ℝ)) := by
    have h := split3 m (fun _ => 0) (fun i j => ∑ k ∈ com A.tab i j, (ln (4 + T24.Price.nth ps (a k)) (T24.Price.nth ps (a i)) (T24.Price.nth ps (a j)) : ℝ))
      (fun i j => (ln (com A.tab i j).card (T24.Price.nth ps (a i)) (T24.Price.nth ps (a j)) : ℝ))
    rw [sum_const_zero, zero_add] at h
    rw [T3s_edge m]; refine Eq.trans ?_ h
    push_cast; rfl
  -- faces
  have hf : T3s A.tab (fun i j k => (ln (4 + T24.Price.nth ps (a k)) (T24.Price.nth ps (a i)) (T24.Price.nth ps (a j)) : ℝ)) ≤
      T3s A.tab (fun i j k => cap T f0 (a i) (a j) (a k) (prod Y j k) (prod Y k i) (prod Y i j)) := by
    refine T3s_mono fun i j k h1 h2 h3 => face_any hT hF hl (la i) (la j) (la k) ?_ (ua i) (ua j) (ua k) (dd i) (dd j) (dd k) (K.dom h1 h2 h3).1
    have f := K.adm.four
    unfold is4; rw [da, da, da]
    by_cases d1 : deg A.tab i = 4
    · rw [if_pos d1, if_neg (f i j h1 d1), if_neg (f i k ((m.sym _ _).trans h3) d1)]
    · rw [if_neg d1]
      by_cases d2 : deg A.tab j = 4
      · rw [if_pos d2, if_neg (f j k h2 d2)]
      · rw [if_neg d2]; split <;> decide
  have v3 : T3s A.tab (fun i j k => vv T (a i) + vv T (a j) + vv T (a k)) = 6 * ∑ i, (T24.Price.nth T.v (a i) : ℝ) := by
    have r1 := T3s_rot A.tab (fun i _ _ => vv T (a i))
    have r2 := T3s_rot A.tab (fun _ j _ => vv T (a j))
    have q := T3s_vert m (fun i => vv T (a i))
    have q' : ∑ i, (deg A.tab i : ℝ) * vv T (a i) = ∑ i, (T24.Price.nth T.v (a i) : ℝ) := by
      refine sum_congr rfl fun i _ => ?_
      unfold vv; rw [da]
      have : (deg A.tab i : ℝ) ≠ 0 := by have := K.adm.low i; exact_mod_cast (by omega : deg A.tab i ≠ 0)
      field_simp
    rw [T3s_add, T3s_add]
    beta_reduce at r1 r2
    rw [r2, r1, q, q']; ring
  have ff : T3s A.tab (fun i j k => cap T f0 (a i) (a j) (a k) (prod Y j k) (prod Y k i) (prod Y i j)) =
      10^9 * T3s A.tab (fun i j k => faceF T (a i) (a j) (a k) (prod Y j k) (prod Y k i) (prod Y i j)) - 6 * ∑ i, (T24.Price.nth T.v (a i) : ℝ) - 264 * ((f0 : ℝ) / 420 - 16 * 10^9) := by
    unfold cap
    rw [T3s_sub, T3s_sub, T3s_smul, v3, K.count]
  have ft := face_total K hT hF hP hV hl la da ua
  -- pairs
  have hp : T0s A.tab (fun i j => (ln (com A.tab i j).card (T24.Price.nth ps (a i)) (T24.Price.nth ps (a j)) : ℝ)) ≤
      3 * 10^9 * (T0s A.tab (fun i j => pot (prod Y i j)) - 2 * T0s A.tab (fun i j => leg T (Zm T (com A.tab i j).card (a i) (a j)) (prod Y i j))) - 1260 * ((p0 : ℝ) - 68719476736) := by
    refine (T0s_mono fun i j ij n => pair_any hT hP hl (la i) (la j) (ua i) (ua j) (K.ivl i j ij n)).trans_eq ?_
    have e : (fun i j => 3 * (10^9 * (pot (prod Y i j) - 2 * leg T (Zm T (com A.tab i j).card (a i) (a j)) (prod Y i j)) - ((p0 : ℝ) - 68719476736))) =
        fun i j => (3 * 10^9) * (1 * pot (prod Y i j) + (-2) * leg T (Zm T (com A.tab i j).card (a i) (a j)) (prod Y i j)) + (-1) * (3 * ((p0 : ℝ) - 68719476736)) := by
      funext i j; ring
    rw [e, T0s_lin A.tab _ _ (fun i j => 1 * pot (prod Y i j) + (-2) * leg T (Zm T (com A.tab i j).card (a i) (a j)) (prod Y i j)) (fun _ _ => 3 * ((p0 : ℝ) - 68719476736)), T0s_lin, T0s_one K.adm]; ring
  -- vertices
  have hv : -(∑ i, (T24.Price.nth T.v (a i) : ℝ)) ≤ 10^9 * (-(∑ i, leg T (Zd T (a i)) 1) - 2 * Real.pi * ∑ i, lam T (a i)) := by
    have : ∀ i ∈ univ, -(T24.Price.nth T.v (a i) : ℝ) ≤ 10^9 * (-leg T (Zd T (a i)) 1 - 2 * Real.pi * lam T (a i)) := fun i _ => by
      have := hV (a i) (la i)
      rw [div_le_iff₀ (by norm_num)] at this; linarith
    have := sum_le_sum this
    rw [sum_neg_distrib, ← mul_sum, sum_sub_distrib, sum_neg_distrib, ← mul_sum] at this
    exact this
  -- harmonics and energy
  have hg := leg_pos m da hY
  rw [split3 m] at hg
  have he := energy_two hY m
  have sd : T2s A.tab (fun i j => side T (a i) (a j) (prod Y i j)) = 1/2 * T2s A.tab (fun i j => pot (prod Y i j)) + (-1) * T2s A.tab (fun i j => leg T (Ze T (a i) (a j)) (prod Y i j)) := by
    rw [← T2s_lin]; congr 1; funext i j; unfold side; ring
  have hE := K.low.2.2
  have hth := lk_th hl
  have hth : ((2520 * 223347074052 + 264 * 6720000000000 + 529200 * 68719476736 : ℕ) : ℝ) < ((420 * th + (529200 * p0 + 264 * f0) : ℕ) : ℝ) := Nat.cast_lt.mpr hth
  push_cast at hth
  rw [U] at hE
  have fin : (((∑ i, ∑ j, if i = j then 0 else if A.tab i j = true then ∑ k ∈ com A.tab i j, ln (4 + T24.Price.nth ps (a k)) (T24.Price.nth ps (a i)) (T24.Price.nth ps (a j))
      else ln (com A.tab i j).card (T24.Price.nth ps (a i)) (T24.Price.nth ps (a j)) : ℕ)) : ℝ) < th := by
    rw [sc]; rw [ff] at hf; rw [sd] at ft
    linarith
  exact_mod_cast fin
end
end
end P24.Price
