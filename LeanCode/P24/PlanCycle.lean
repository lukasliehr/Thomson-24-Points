import P24.PlanPlane
import P24.HullCliqueTile

/-! A vertex of the hull has at least four neighbours, and every 3-cycle is a face (A11, A16). No assumption about
the 3-cycles is used for the degree. -/

namespace P24.Plan
open Finset CaseGeometry
open scoped RealInnerProductSpace
noncomputable section

variable {Y : Config} (A : Faceted Y) (hy : admissible Y) (cap : ∀ n : V, ‖n‖ = 1 → ∃ i, 0.84 < ⟪n, Y i⟫)
  (sep : ∀ i j, i ≠ j → ⟪Y i, Y j⟫ < 0.811)

theorem tile_ne {i j k : Label} (t : {i, j, k} ∈ A.tiles) : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  have c := A.tile_card t
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · have := card_le_two (a := i) (b := k); simp at c; omega
  · have := card_le_two (a := i) (b := j)
    rw [show ({i, j, i} : Finset Label) = {i, j} by ext; simp; tauto] at c; omega
  · have := card_le_two (a := i) (b := j); simp at c; omega

theorem four_card {x y z w : Label} (a : x ≠ y) (b : x ≠ z) (c : x ≠ w) (d : y ≠ z) (e : y ≠ w) (f : z ≠ w) :
    ({x, y, z, w} : Finset Label).card = 4 := by
  rw [card_insert_of_notMem (by simp [a, b, c]), card_insert_of_notMem (by simp [d, e]),
    card_insert_of_notMem (by simp [f]), card_singleton]

include hy cap in
theorem edge_low {i j : Label} (e : adjacent A.mask i j = true) : 0.4112 < ⟪Y i, Y j⟫ := by
  obtain ⟨n, d, hn, hd, ni, nj, -⟩ := A.edge_support cap e
  have := edge_product_of_support hn (hy.2 i) (hy.2 j) (by norm_num) (hd.trans_eq ni.symm) (hd.trans_eq nj.symm)
  norm_num at this ⊢; linarith

include hy cap sep in
theorem tile_sector {i j k : Label} (t : {i, j, k} ∈ A.tiles) : -(1 / 2) < ⟪hat (Y i) (Y j), hat (Y i) (Y k)⟫ := by
  obtain ⟨ij, ik, jk⟩ := tile_ne A t
  obtain ⟨n, s, hn, hs, on, -⟩ := A.tile_plane cap t
  have T := A.tile_triangle ij ik jk t
  have ni := on i (by simp); have nj := on j (by simp); have nk := on k (by simp)
  have s1 : s < 1 := by
    by_contra! bad
    have f {a : Label} (na : ⟪n, Y a⟫ = s) : n = Y a := by
      have g := norm_sub_sq_real n (Y a)
      rw [hn, hy.2 a, na] at g
      have : ‖n - Y a‖ = 0 := by nlinarith [norm_nonneg (n - Y a), sq_nonneg ‖n - Y a‖]
      exact sub_eq_zero.mp (norm_eq_zero.mp this)
    exact ij (hy.1 ((f ni).symm.trans (f nj)))
  have a := edge_low A hy cap T.2.2.2.1
  have b := edge_low A hy cap ((A.mask_sym ..).trans T.2.2.2.2.2)
  exact sector_wide (hy.2 i) hn (hy.2 j) (hy.2 k) hs s1 ni nj nk (sep i j ij) (by linarith) (sep i k ik) (by linarith)

include hy cap sep in
/-- The degree bound of A11. -/
theorem four_neighbors (i : Label) : 4 ≤ (A.neighbors i).card := by
  have hh : (0:ℝ) ≤ 0.84 := by norm_num
  obtain ⟨x, hx⟩ := A.neighbors_nonempty hy hh cap i
  have ex := (A.neighbor_iff ..).mp hx
  obtain ⟨ix, s, hs, si, sx⟩ := (A.edge ..).mp ex
  obtain ⟨y, iy, xy, rfl⟩ := third_of_tile (A.tile_card hs) ix si sx
  obtain ⟨z, iz, xz, yz, t2, o2⟩ := A.other_side hy hh cap hs ix iy xy
  have hs' : {i, y, x} ∈ A.tiles := by rw [show ({i, y, x} : Finset Label) = {i, x, y} by ext; simp; tauto]; exact hs
  obtain ⟨w, iw, yw, xw, t3, o3⟩ := A.other_side hy hh cap hs' iy ix xy.symm
  have nb {a b : Label} (ab : i ≠ a) (t : {i, a, b} ∈ A.tiles) : a ∈ A.neighbors i :=
    (A.neighbor_iff ..).mpr ((A.edge ..).mpr ⟨ab, _, t, by simp, by simp⟩)
  have nb' {a b : Label} (ab : i ≠ b) (t : {i, a, b} ∈ A.tiles) : b ∈ A.neighbors i :=
    (A.neighbor_iff ..).mpr ((A.edge ..).mpr ⟨ab, _, t, by simp, by simp⟩)
  by_cases e : w = z
  · subst e
    exfalso
    have nz : sideMap (Y i) (Y x) (Y y) ≠ 0 := A.side_nonzero hy hh cap hs ix iy xy
    have ex := basis_expand (Y i) (Y x) (Y y) (Y w) nz
    have flip (a b c : V) : sideMap a b c = -sideMap a c b := by
      change PhysicalFace.oriented _ _ _ = -PhysicalFace.oriented _ _ _
      unfold PhysicalFace.oriented; ring
    have o3' : sideMap (Y i) (Y x) (Y y) * sideMap (Y i) (Y w) (Y y) < 0 := by
      rw [flip (Y i) (Y x), flip (Y i) (Y w)]; linarith
    set D := sideMap (Y i) (Y x) (Y y)
    have neg {q : ℝ} (h : D * q < 0) : q / D < 0 := by
      rcases mul_neg_iff.mp h with ⟨a, b⟩ | ⟨a, b⟩
      · exact div_neg_of_neg_of_pos b a
      · exact div_neg_of_pos_of_neg b a
    have n1 := neg o2
    have n2 := neg o3'
    set α := sideMap (Y w) (Y x) (Y y) / D
    set β := sideMap (Y i) (Y w) (Y y) / D
    set γ := sideMap (Y i) (Y x) (Y w) / D
    have un := hy.2
    have small (a : Label) (ha : i ≠ a) (m : a ∈ A.neighbors i) : (⟪Y i, Y a⟫ : ℝ) ^ 2 < 1 := by
      have lo := edge_low A hy cap ((A.neighbor_iff ..).mp m)
      have up := sep i a ha
      nlinarith
    have sx := small x ix hx
    have sy := small y iy (nb' iy hs)
    have sw := small w iw (nb' iw t2)
    have pr : perp (Y i) (Y w) = β • perp (Y i) (Y x) + γ • perp (Y i) (Y y) := by
      have h : perp (Y i) (Y w) = α • perp (Y i) (Y i) + β • perp (Y i) (Y x) + γ • perp (Y i) (Y y) := by
        conv_lhs => rw [ex]
        simp only [perp, inner_add_right, real_inner_smul_right]
        module
      rw [h, perp_self (un i), smul_zero, zero_add]
    rw [perp_hat (un i) (un w) sw, perp_hat (un i) (un x) sx, perp_hat (un i) (un y) sy] at pr
    refine no_triple (hat_norm (un i) (un x) sx) (hat_norm (un i) (un y) sy) (hat_norm (un i) (un w) sw)
      (mul_pos (neg_pos.mpr n2) (perp_pos (un i) (un x) sx)) (mul_pos (neg_pos.mpr n1) (perp_pos (un i) (un y) sy))
      (perp_pos (un i) (un w) sw) ?_ (tile_sector A hy cap sep hs) (tile_sector A hy cap sep t2)
      (tile_sector A hy cap sep t3)
    rw [pr]; module
  · have sub : ({x, y, z, w} : Finset Label) ⊆ A.neighbors i := by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hx
      · exact nb' iy hs
      · exact nb' iz t2
      · exact nb' iw t3
    have c : ({x, y, z, w} : Finset Label).card = 4 := four_card xy xz (Ne.symm (fun h => xw h.symm)) yz yw (Ne.symm e)
    exact c ▸ card_le_card sub

/-! ## Points inside a 3-cycle -/

theorem inside_strong {x y z p q r : ℝ} (x0 : 0 < x) (y0 : 0 < y) (z0 : 0 < z) (hp : 0.4112 < p) (hq : 0.4112 < q)
    (hr : 0.4112 < r) (one : x ^ 2 + y ^ 2 + z ^ 2 + 2 * x * y * p + 2 * x * z * q + 2 * y * z * r = 1) {a b c : ℝ}
    (hb : b < 0.811) (hc : c < 0.811) (s : x * a + y * b + z * c = 1) : 0.54 < a := by
  by_contra! ha
  have h1 : 1 ≤ 0.54 * x + 0.811 * (y + z) := by
    nlinarith [mul_le_mul_of_nonneg_left ha x0.le, mul_le_mul_of_nonneg_left hb.le y0.le, mul_le_mul_of_nonneg_left hc.le z0.le]
  have h2 : 1 ≤ (0.54 * x + 0.811 * (y + z)) ^ 2 := by nlinarith
  have h3 : x ^ 2 + y ^ 2 + z ^ 2 + 0.8224 * (x * y + x * z + y * z) < 1 := by
    nlinarith [mul_lt_mul_of_pos_left hp (mul_pos x0 y0), mul_lt_mul_of_pos_left hq (mul_pos x0 z0),
      mul_lt_mul_of_pos_left hr (mul_pos y0 z0)]
  nlinarith [sq_nonneg (y - z), sq_nonneg (x - 0.04 * (y + z)), sq_nonneg (y + z)]

/-- No fourth point in the cone of `l, a, b` when `l a`, `l b` are strong. -/
theorem no_fourth {l a b p : V} (hl : ‖l‖ = 1) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hp : ‖p‖ = 1) (la : 0.54 < ⟪l, a⟫)
    (lb : 0.54 < ⟪l, b⟫) (ab : 0.4112 < ⟪a, b⟫) (pl : ⟪p, l⟫ < 0.811) (pa : ⟪p, a⟫ < 0.811) (pb : ⟪p, b⟫ < 0.811)
    {x y z : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (e : p = x • l + y • a + z • b) : False := by
  have h1 : x * ⟪p, l⟫ + y * ⟪p, a⟫ + z * ⟪p, b⟫ = 1 := by
    have h := congrArg (fun v => ⟪p, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, self_one hp] at h
    linarith
  have h2 : x ^ 2 + y ^ 2 + z ^ 2 + 2 * x * y * ⟪l, a⟫ + 2 * x * z * ⟪l, b⟫ + 2 * y * z * ⟪a, b⟫ = 1 := by
    have h := self_one hp
    rw [e] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, self_one hl, self_one ha,
      self_one hb, real_inner_comm l a, real_inner_comm l b, real_inner_comm a b] at h
    linarith
  have s1 : 1 ≤ 0.811 * (x + y + z) := by
    nlinarith [mul_le_mul_of_nonneg_left pl.le x0, mul_le_mul_of_nonneg_left pa.le y0, mul_le_mul_of_nonneg_left pb.le z0]
  have q : x ^ 2 + y ^ 2 + z ^ 2 + 1.08 * (x * y + x * z) + 0.8224 * (y * z) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left la.le (mul_nonneg x0 y0), mul_le_mul_of_nonneg_left lb.le (mul_nonneg x0 z0),
      mul_le_mul_of_nonneg_left ab.le (mul_nonneg y0 z0)]
  have q2 : 0.66 * (x + y + z) ^ 2 ≤ x ^ 2 + y ^ 2 + z ^ 2 + 1.08 * (x * y + x * z) + 0.8224 * (y * z) := by
    nlinarith [sq_nonneg (y - z), sq_nonneg (x - 0.353 * (y + z)), sq_nonneg (y + z)]
  nlinarith [sq_nonneg (0.811 * (x + y + z) - 1)]

include hy cap sep in
theorem empty_cycle {i j k : Label} (cy : triangle A.mask i j k) : EmptyCycle Y i j k := by
  intro l il jl kl x y z x0 y0 z0 e
  have hh : (0:ℝ) ≤ 0.84 := by norm_num
  have un := hy.2
  have eij := edge_low A hy cap cy.2.2.2.1
  have ejk := edge_low A hy cap cy.2.2.2.2.1
  have eki := edge_low A hy cap cy.2.2.2.2.2
  have h1 : x * ⟪Y l, Y i⟫ + y * ⟪Y l, Y j⟫ + z * ⟪Y l, Y k⟫ = 1 := by
    have h := congrArg (fun v => ⟪Y l, v⟫) e
    simp only [inner_add_right, real_inner_smul_right, self_one (un l)] at h
    linarith
  have h2 : x ^ 2 + y ^ 2 + z ^ 2 + 2 * x * y * ⟪Y i, Y j⟫ + 2 * x * z * ⟪Y k, Y i⟫ + 2 * y * z * ⟪Y j, Y k⟫ = 1 := by
    have h := self_one (un l)
    rw [e] at h
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, self_one (un i), self_one (un j),
      self_one (un k), real_inner_comm (Y i) (Y j), real_inner_comm (Y k) (Y i), real_inner_comm (Y j) (Y k)] at h
    linarith
  have bi := sep l i il.symm; have bj := sep l j jl.symm; have bk := sep l k kl.symm
  have si : 0.54 < ⟪Y l, Y i⟫ := inside_strong x0 y0 z0 eij eki ejk h2 bj bk h1
  have sj : 0.54 < ⟪Y l, Y j⟫ := inside_strong y0 x0 z0 eij ejk eki (by linarith) bi bk (by linarith)
  have sk : 0.54 < ⟪Y l, Y k⟫ := inside_strong z0 x0 y0 eki ejk eij (by linarith) bi bj (by linarith)
  -- every neighbour of `l` is a corner
  have nz : sideMap (Y i) (Y j) (Y k) ≠ 0 :=
    A.clique_side_nonzero hy (fun n hn => let ⟨i, hi⟩ := cap n hn; ⟨i, by linarith⟩) cy
  have corner (p : Label) (hp : adjacent A.mask l p = true) : p = i ∨ p = j ∨ p = k := by
    by_contra! out
    obtain ⟨pi, pj, pk⟩ := out
    have lp : l ≠ p := ((A.edge ..).mp hp).1
    have ex := basis_expand (Y i) (Y j) (Y k) (Y p) nz
    set a := sideMap (Y p) (Y j) (Y k) / sideMap (Y i) (Y j) (Y k)
    set b := sideMap (Y i) (Y p) (Y k) / sideMap (Y i) (Y j) (Y k)
    set c := sideMap (Y i) (Y j) (Y p) / sideMap (Y i) (Y j) (Y k)
    -- the arc to a point outside leaves through the side `u v`
    have leave (u v w : Label) (euv : adjacent A.mask u v = true) (lu : l ≠ u) (lv : l ≠ v) (lw : l ≠ w) (pu : p ≠ u)
        (pv : p ≠ v) (pw : p ≠ w) {xu xv xw au av aw : ℝ} (xw0 : 0 < xw)
        (el : Y l = xu • Y u + xv • Y v + xw • Y w) (ep : Y p = au • Y u + av • Y v + aw • Y w) (neg : aw < 0)
        (h1 : 0 ≤ xu * -aw + xw * au) (h2 : 0 ≤ xv * -aw + xw * av) : False := by
      have com : (-aw) • Y l + xw • Y p = (xu * -aw + xw * au) • Y u + (xv * -aw + xw * av) • Y v := by
        rw [el, ep]; module
      rcases h1.eq_or_lt with h1 | h1 <;> rcases h2.eq_or_lt with h2 | h2
      · rw [← h1, ← h2, zero_smul, zero_smul, add_zero] at com
        have g := congrArg (fun v => ⟪Y l, v⟫) com
        have g' := congrArg (fun v => ⟪Y p, v⟫) com
        simp only [inner_add_right, real_inner_smul_right, self_one (un l), self_one (un p), inner_zero_right] at g g'
        rw [real_inner_comm] at g'
        have := edge_low A hy cap hp
        nlinarith [mul_pos xw0 (show (0:ℝ) < ⟪Y l, Y p⟫ by linarith)]
      · rw [← h1, zero_smul, zero_add] at com
        refine A.not_edge_cone hy hh cap hp lv.symm pv.symm
          (mul_pos (inv_pos.mpr h2) (neg_pos.mpr neg)) (mul_pos (inv_pos.mpr h2) xw0) ?_
        rw [mul_smul, mul_smul, ← smul_add, com, smul_smul, inv_mul_cancel₀ h2.ne', one_smul]
      · rw [← h2, zero_smul, add_zero] at com
        refine A.not_edge_cone hy hh cap hp lu.symm pu.symm
          (mul_pos (inv_pos.mpr h1) (neg_pos.mpr neg)) (mul_pos (inv_pos.mpr h1) xw0) ?_
        rw [mul_smul, mul_smul, ← smul_add, com, smul_smul, inv_mul_cancel₀ h1.ne', one_smul]
      · exact A.no_crossing_edges hy hh cap hp euv lu lv pu pv (neg_pos.mpr neg) xw0 h1 h2 com
    -- a point of the closed triangle lies in one of three smaller ones
    have within (u v w : Label) (slu : 0.54 < ⟪Y l, Y u⟫) (slv : 0.54 < ⟪Y l, Y v⟫) (uv : 0.4112 < ⟪Y u, Y v⟫)
        (pu : p ≠ u) (pv : p ≠ v) {xu xv xw au av aw : ℝ} (xw0 : 0 < xw)
        (el : Y l = xu • Y u + xv • Y v + xw • Y w) (ep : Y p = au • Y u + av • Y v + aw • Y w) (pos : 0 ≤ aw)
        (h1 : 0 ≤ xu * -aw + xw * au) (h2 : 0 ≤ xv * -aw + xw * av) : False := by
      refine no_fourth (un l) (un u) (un v) (un p) slu slv uv (sep p l lp.symm) (sep p u pu) (sep p v pv)
        (div_nonneg pos xw0.le) (div_nonneg h1 xw0.le) (div_nonneg h2 xw0.le) ?_
      have : xw • Y p = xw • ((aw / xw) • Y l + ((xu * -aw + xw * au) / xw) • Y u + ((xv * -aw + xw * av) / xw) • Y v) := by
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, mul_div_cancel₀ _ xw0.ne', mul_div_cancel₀ _ xw0.ne',
          mul_div_cancel₀ _ xw0.ne', el, ep]
        module
      exact smul_right_injective _ xw0.ne' this
    have both (u v w : Label) (euv : adjacent A.mask u v = true) (slu : 0.54 < ⟪Y l, Y u⟫) (slv : 0.54 < ⟪Y l, Y v⟫)
        (lu : l ≠ u) (lv : l ≠ v) (lw : l ≠ w) (pu : p ≠ u) (pv : p ≠ v) (pw : p ≠ w) {xu xv xw au av aw : ℝ} (xw0 : 0 < xw)
        (el : Y l = xu • Y u + xv • Y v + xw • Y w) (ep : Y p = au • Y u + av • Y v + aw • Y w)
        (h1 : 0 ≤ xu * -aw + xw * au) (h2 : 0 ≤ xv * -aw + xw * av) : False := by
      rcases lt_or_ge aw 0 with n | n
      · exact leave u v w euv lu lv lw pu pv pw xw0 el ep n h1 h2
      · exact within u v w slu slv (edge_low A hy cap euv) pu pv xw0 el ep n h1 h2
    have li := il.symm; have lj := jl.symm; have lk := kl.symm
    have eki' : adjacent A.mask i k = true := (A.mask_sym ..).trans cy.2.2.2.2.2
    -- the least of the quotients `a / x`, `b / y`, `c / z`
    have e1 : Y l = x • Y i + z • Y k + y • Y j := by rw [e]; abel
    have e2 : Y l = y • Y j + z • Y k + x • Y i := by rw [e]; abel
    have f1 : Y p = a • Y i + c • Y k + b • Y j := by rw [ex]; abel
    have f2 : Y p = b • Y j + c • Y k + a • Y i := by rw [ex]; abel
    rcases le_total (a * y) (b * x) with ab | ab
    · rcases le_total (a * z) (c * x) with ac | ac
      · exact both j k i cy.2.2.2.2.1 sj sk lj lk li pj pk pi x0 e2 f2 (by linarith) (by linarith)
      · refine both i j k cy.2.2.2.1 si sj li lj lk pi pj pk z0 e ex (by linarith) ?_
        have : c * y * x ≤ b * z * x := by nlinarith [mul_le_mul_of_nonneg_right ac y0.le, mul_le_mul_of_nonneg_right ab z0.le]
        linarith [le_of_mul_le_mul_right this x0]
    · rcases le_total (b * z) (c * y) with bc | bc
      · exact both i k j eki' si sk li lk lj pi pk pj y0 e1 f1 (by linarith) (by linarith)
      · refine both i j k cy.2.2.2.1 si sj li lj lk pi pj pk z0 e ex ?_ (by linarith)
        have : c * x * y ≤ a * z * y := by nlinarith [mul_le_mul_of_nonneg_right bc x0.le, mul_le_mul_of_nonneg_right ab z0.le]
        linarith [le_of_mul_le_mul_right this y0]
  have sub : A.neighbors l ⊆ {i, j, k} := by
    intro p hp
    have := corner p ((A.neighbor_iff ..).mp hp)
    simpa using this
  have := four_neighbors A hy cap sep l
  have := (card_le_card sub).trans card_le_three
  omega

include hy cap sep in
/-- A16. -/
theorem facial : faces A.mask ⊆ A.tiles := by
  intro s member
  obtain ⟨sz, adj⟩ := mem_filter.mp member
  obtain ⟨i, j, k, ij, ik, jk, rfl⟩ := card_eq_three.mp (mem_powersetCard.mp sz).2
  have cy : triangle A.mask i j k := ⟨ij, jk, ik.symm, adj i (by simp) j (by simp) ij,
    adj j (by simp) k (by simp) jk, adj k (by simp) i (by simp) ik.symm⟩
  exact A.cycle_tile hy (fun n hn => let ⟨i, hi⟩ := cap n hn; ⟨i, by linarith⟩) cy (empty_cycle A hy cap sep cy)

end
end P24.Plan
