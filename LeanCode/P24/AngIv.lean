import P24.AngOneB
import P24.CurvFin

/-! # The hinge polynomial and its derivatives on the intervals, with the checks `ranges` -/
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000
namespace P24.Ang
open T24.One T24.Nodes P24.Curv
open T24.Curv (Iv MM)

/-- weights of the Bernstein basis -/
noncomputable def bw (d : ℕ) (s : ℝ) (j : ℕ) : ℝ := (T24.One.ch d j : ℝ) * s^j * (1 - s)^(d - j)
def mon (d k : ℕ) (a b : ℤ) (j : ℕ) : ℤ := ((60 / T24.One.ch d k : ℕ) : ℤ) * 2100^(d-k) *
  ((List.range (k+1)).foldl (fun s i => s + (T24.One.ch (d-j) (k-i) * T24.One.ch j i : ℕ) * a^(k-i) * b^i) 0)
theorem bw_nn {d j : ℕ} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : 0 ≤ bw d s j := by
  have := sub_nonneg.mpr h1; unfold bw; positivity

theorem mon4 (a b : ℤ) (s : ℝ) : ∀ k < 5, ∑ j ∈ Finset.range 5, bw 4 s j * (mon 4 k a b j : ℝ) = 60 * 2100^4 * ((((1-s)*a + s*b)/2100)^k) := by
  intro k hk
  interval_cases k <;> simp [Finset.sum_range_succ, bw, mon, List.range_succ, T24.One.ch] <;> ring
theorem mon5 (a b : ℤ) (s : ℝ) : ∀ k < 6, ∑ j ∈ Finset.range 6, bw 5 s j * (mon 5 k a b j : ℝ) = 60 * 2100^5 * ((((1-s)*a + s*b)/2100)^k) := by
  intro k hk
  interval_cases k <;> simp [Finset.sum_range_succ, bw, mon, List.range_succ, T24.One.ch] <;> ring
theorem mon6 (a b : ℤ) (s : ℝ) : ∀ k < 7, ∑ j ∈ Finset.range 7, bw 6 s j * (mon 6 k a b j : ℝ) = 60 * 2100^6 * ((((1-s)*a + s*b)/2100)^k) := by
  intro k hk
  interval_cases k <;> simp [Finset.sum_range_succ, bw, mon, List.range_succ, T24.One.ch] <;> ring

/-- the property of `bco` for one degree -/
def BcoOK (d : ℕ) : Prop := ∀ (p : List ℤ), p.length = d + 1 → ∀ (a b : ℤ) (s : ℝ),
  ∑ j ∈ Finset.range (d+1), bw d s j * (bco p a b j : ℝ) = 60 * 2100^d * pe (p.map fun i : ℤ => (i:ℝ)) (((1-s)*a + s*b)/2100)
theorem fold_sum (f : ℕ → ℤ) (n : ℕ) : (List.range n).foldl (fun s k => s + f k) 0 = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; rfl
theorem bco_mon (p : List ℤ) (d : ℕ) (hp : p.length = d + 1) (a b : ℤ) (j : ℕ) : bco p a b j = ∑ k ∈ Finset.range (d+1), at' p k * mon d k a b j := by
  have e : p.length - 1 = d := by omega
  unfold bco; rw [e, ← fold_sum]; unfold mon; dsimp only
  congr 1; funext s k; ring
theorem pe_sum' : ∀ (p : List ℤ) (t : ℝ), pe (p.map fun i : ℤ => (i:ℝ)) t = ∑ k ∈ Finset.range p.length, (at' p k : ℝ) * t^k
  | [], t => by simp [pe]
  | c :: p, t => by
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.map_cons, pe, pe_sum' p t, at', List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [Finset.mul_sum, add_comm]; congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
theorem bco_ok {d : ℕ} (h : ∀ (a b : ℤ) (s : ℝ), ∀ k < d+1, ∑ j ∈ Finset.range (d+1), bw d s j * (mon d k a b j : ℝ) = 60 * 2100^d * ((((1-s)*a + s*b)/2100)^k)) : BcoOK d := by
  intro p hp a b s
  rw [pe_sum', hp, Finset.mul_sum]
  simp only [bco_mon p d hp, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have := h a b s k (Finset.mem_range.mp hk)
  calc _ = (at' p k : ℝ) * ∑ j ∈ Finset.range (d+1), bw d s j * (mon d k a b j : ℝ) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [this]; ring
theorem bw_one4 (s : ℝ) : ∑ j ∈ Finset.range 5, bw 4 s j = 1 := by simp [Finset.sum_range_succ, bw, T24.One.ch]; ring
theorem bw_one5 (s : ℝ) : ∑ j ∈ Finset.range 6, bw 5 s j = 1 := by simp [Finset.sum_range_succ, bw, T24.One.ch]; ring
theorem bw_one6 (s : ℝ) : ∑ j ∈ Finset.range 7, bw 6 s j = 1 := by simp [Finset.sum_range_succ, bw, T24.One.ch]; ring

theorem inR_sound {d : ℕ} (B : BcoOK d) (O : ∀ s : ℝ, ∑ j ∈ Finset.range (d+1), bw d s j = 1) {p : List ℤ} (hp : p.length = d+1) {m : ℕ} {a b : ℤ} {lo hi : ℕ}
    (h : inR p m a b lo hi = true) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    (sg lo : ℝ) ≤ 2^24 * ((100/21)^m * pe (p.map fun i : ℤ => (i:ℝ)) (((1-s)*a + s*b)/2100) / 10^12) ∧
      2^24 * ((100/21)^m * pe (p.map fun i : ℤ => (i:ℝ)) (((1-s)*a + s*b)/2100) / 10^12) ≤ (sg hi : ℝ) := by
  have e := B p hp a b s
  have o := O s
  have g (j) (hj : j < d+1) : (sg lo : ℝ) * (60 * 2100^d * 21^m * 10^12) ≤ bco p a b j * 100^m * 2^24 ∧ (bco p a b j : ℝ) * 100^m * 2^24 ≤ sg hi * (60 * 2100^d * 21^m * 10^12) := by
    have := List.all_eq_true.mp h j (by rw [hp]; exact List.mem_range.mpr hj)
    simp only [Bool.and_eq_true, decide_eq_true_eq, show p.length - 1 = d by omega] at this
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  have k : (0:ℝ) < 60 * 2100^d * 21^m * 10^12 := by positivity
  have l1 := Finset.sum_le_sum fun j (hj : j ∈ Finset.range (d+1)) => mul_le_mul_of_nonneg_left (g j (Finset.mem_range.mp hj)).1 (bw_nn (d := d) (j := j) h0 h1)
  have l2 := Finset.sum_le_sum fun j (hj : j ∈ Finset.range (d+1)) => mul_le_mul_of_nonneg_left (g j (Finset.mem_range.mp hj)).2 (bw_nn (d := d) (j := j) h0 h1)
  have mid : ∑ j ∈ Finset.range (d+1), bw d s j * (bco p a b j * 100^m * 2^24) = 60 * 2100^d * pe (p.map fun i : ℤ => (i:ℝ)) (((1-s)*a + s*b)/2100) * 100^m * 2^24 := by
    rw [← e, Finset.sum_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [mid, ← Finset.sum_mul, o, one_mul] at l1 l2
  have q : 2^24 * ((100/21)^m * pe (p.map fun i : ℤ => (i:ℝ)) (((1-s)*a + s*b)/2100) / 10^12) * (60 * 2100^d * 21^m * 10^12) = 60 * 2100^d * pe (p.map fun i : ℤ => (i:ℝ)) (((1-s)*a + s*b)/2100) * 100^m * 2^24 := by
    rw [div_pow]; field_simp
  exact ⟨le_of_mul_le_mul_right (l1.trans_eq q.symm) k, le_of_mul_le_mul_right (q.le.trans l2) k⟩

/-- the hinge function and its derivatives -/
noncomputable def hu (u : ℝ) : ℝ := pe (hp.map fun i : ℤ => (i:ℝ)) ((100*u - 61)/21) / 10^12
noncomputable def hu1 (u : ℝ) : ℝ := (100/21) * pe ((der hp).map fun i : ℤ => (i:ℝ)) ((100*u - 61)/21) / 10^12
noncomputable def hu2 (u : ℝ) : ℝ := (100/21)^2 * pe ((der (der hp)).map fun i : ℤ => (i:ℝ)) ((100*u - 61)/21) / 10^12
theorem der1 : d1 (hp.map fun i : ℤ => (i:ℝ)) = (der hp).map fun i : ℤ => (i:ℝ) := by
  simp [d1, wt, hp, der, List.range_succ]; norm_num
theorem der2 : d1 ((der hp).map fun i : ℤ => (i:ℝ)) = (der (der hp)).map fun i : ℤ => (i:ℝ) := by
  simp [d1, wt, hp, der, List.range_succ]; norm_num
theorem d_hu (u : ℝ) : HasDerivAt hu (hu1 u) u := by
  have i : HasDerivAt (fun t : ℝ => (100*t - 61)/21) (100/21) u := by simpa using (((hasDerivAt_id u).const_mul 100).sub_const 61).div_const 21
  exact (((d_pe (hp.map fun i : ℤ => (i:ℝ)) _).comp u i).div_const (10^12)).congr_deriv (by rw [der1]; unfold hu1; ring)
theorem d_hu1 (u : ℝ) : HasDerivAt hu1 (hu2 u) u := by
  have i : HasDerivAt (fun t : ℝ => (100*t - 61)/21) (100/21) u := by simpa using (((hasDerivAt_id u).const_mul 100).sub_const 61).div_const 21
  exact ((((d_pe ((der hp).map fun i : ℤ => (i:ℝ)) _).comp u i).const_mul (100/21)).div_const (10^12)).congr_deriv (by rw [der2]; unfold hu2; ring)

theorem Re_sg {x k : ℕ} (hx : x < 2^512) (h : |sg x| ≤ 2^k) : Re x (sg x) k := by
  refine ⟨?_, h⟩
  have e : (MM : ℤ) = 2^512 := by rw [MM_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; exact (pow_succ' (2:ℤ) 511).symm
  rw [e]; unfold sg
  split_ifs
  · exact ⟨0, by ring⟩
  · exact ⟨1, by ring⟩
/-- sizes of the interval data -/
def ivSize (I : Iv) : Bool := [Iv.l0 I, Iv.h0 I, Iv.l1 I, Iv.h1 I, Iv.l2 I, Iv.h2 I].all (fun x => decide (x < 2^512) && decide (ab (sg x) ≤ 2^50)) &&
  decide (Iv.h0 I ≤ 2^50) && decide (Iv.kh I ≤ 2^60) && decide (Iv.v I ≤ 2^30) && decide (0 < Iv.v I)
theorem iv_size : ndL.all (fun N => ivSize N.iv) = true := by decide +kernel
theorem ab_abs (a : ℤ) : ab a = |a| := by unfold ab; split_ifs with h <;> [rw [abs_of_neg h]; rw [abs_of_nonneg (not_lt.mp h)]]

theorem sz {N : Nd} (hN : N ∈ ndL) : (∀ x ∈ [Iv.l0 N.iv, Iv.h0 N.iv, Iv.l1 N.iv, Iv.h1 N.iv, Iv.l2 N.iv, Iv.h2 N.iv], Re x (sg x) 50) ∧
    Iv.h0 N.iv ≤ 2^50 ∧ Iv.kh N.iv ≤ 2^60 ∧ Iv.v N.iv ≤ 2^30 ∧ 0 < Iv.v N.iv := by
  have h := List.all_eq_true.mp iv_size N hN
  unfold ivSize at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun x hx => ?_, of_decide_eq_true h.1.1.1.2, of_decide_eq_true h.1.1.2, of_decide_eq_true h.1.2, of_decide_eq_true h.2⟩
  have := h.1.1.1.1 x hx
  rw [Bool.and_eq_true] at this
  have g := of_decide_eq_true this.2
  rw [ab_abs] at g
  exact Re_sg (of_decide_eq_true this.1) g
theorem sg_small {x : ℕ} (h : x ≤ 2^50) : sg x = x := by
  unfold sg; rw [if_pos (lt_of_le_of_lt h (pow_lt_pow_right₀ (by norm_num) (by norm_num)))]
/-- the interval data as needed by the corner test -/
def ivOK {N : Nd} (hN : N ∈ ndL) : IvOK N.iv where
  L0 := sg N.iv.l0
  H0 := sg N.iv.h0
  L1 := sg N.iv.l1
  H1 := sg N.iv.h1
  L2 := sg N.iv.l2
  H2 := sg N.iv.h2
  l0 := (sz hN).1 _ (by simp)
  h0 := (sz hN).1 _ (by simp)
  l1 := (sz hN).1 _ (by simp)
  h1 := (sz hN).1 _ (by simp)
  l2 := (sz hN).1 _ (by simp)
  h2 := (sz hN).1 _ (by simp)
  hh := (sz hN).2.1
  he := sg_small (sz hN).2.1
  hk := (sz hN).2.2.1
  hv := (sz hN).2.2.2.1

theorem m_mem {N : Nd} (hN : N ∈ ndL) : N.m ∈ ivs := by
  have : ndL.all (fun N => decide (N.m ∈ ivs)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp this N hN)
theorem abs_max {l h x : ℝ} (h1 : l ≤ x) (h2 : x ≤ h) : |x| ≤ max |l| |h| := by
  rcases le_total 0 x with p | p
  · rw [abs_of_nonneg p]; exact h2.trans ((le_abs_self h).trans (le_max_right _ _))
  · rw [abs_of_nonpos p]; exact (neg_le_neg h1).trans ((neg_le_abs l).trans (le_max_left _ _))

theorem h_ok {N : Nd} (hN : N ∈ ndL) : HOK (ivOK hN) hu hu1 hu2 (xn N.m) (xn (N.m+1)) := by
  have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ranges).1 N hN
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨r0, r1⟩, r2⟩, p0⟩, k0⟩, _⟩, _⟩, _⟩ := h
  have X := X_mono N.m (m_mem hN)
  have ab : xn N.m < xn (N.m+1) := by unfold xn; have : (at' T24.One.X N.m : ℝ) < at' T24.One.X (N.m+1) := by exact_mod_cast X.2.1
                                      linarith
  have key (x) (hx : x ∈ Set.Icc (xn N.m) (xn (N.m+1))) : ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ (100*x - 61)/21 = ((1-s)*((at' T24.One.X N.m - 6100 : ℤ):ℝ) + s*((at' T24.One.X (N.m+1) - 6100 : ℤ):ℝ))/2100 := by
    have q : 0 < xn (N.m+1) - xn N.m := sub_pos.mpr ab
    refine ⟨(x - xn N.m)/(xn (N.m+1) - xn N.m), div_nonneg (sub_nonneg.mpr hx.1) q.le, (div_le_one q).mpr (by linarith [hx.2]), ?_⟩
    have e : (at' T24.One.X N.m : ℝ) = 10000 * xn N.m := by unfold xn; ring
    have e' : (at' T24.One.X (N.m+1) : ℝ) = 10000 * xn (N.m+1) := by unfold xn; ring
    push_cast; rw [e, e']; field_simp; ring
  have R (x) (hx : x ∈ Set.Icc (xn N.m) (xn (N.m+1))) : Rg (ivOK hN) (hu x) (hu1 x) (hu2 x) := by
    obtain ⟨s, s0, s1, e⟩ := key x hx
    have a0 := inR_sound (bco_ok mon6) bw_one6 (p := hp) rfl r0 s0 s1
    have a1 := inR_sound (bco_ok mon5) bw_one5 (p := der hp) (by decide) r1 s0 s1
    have a2 := inR_sound (bco_ok mon4) bw_one4 (p := der (der hp)) (by decide) r2 s0 s1
    rw [← e] at a0 a1 a2
    rw [pow_zero, one_mul] at a0; rw [pow_one] at a1
    exact ⟨a0, a1, a2⟩
  refine ⟨fun x _ => d_hu x, fun x _ => d_hu1 x, R, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨g0, g1, g2⟩ := R x hx
    have b1 := abs_max g1.1 g1.2; have b2 := abs_max g2.1 g2.2
    have k1 : (20:ℝ) * max |(sg N.iv.l2 : ℝ)| |(sg N.iv.h2 : ℝ)| + 56 * max |(sg N.iv.l1 : ℝ)| |(sg N.iv.h1 : ℝ)| + 50 * sg N.iv.h0 ≤ 10 * N.iv.kh := by
      rw [ab_abs, ab_abs, ab_abs, ab_abs] at k0; exact_mod_cast k0
    have z : 0 ≤ hu x := by have : (0:ℝ) ≤ sg N.iv.l0 := by exact_mod_cast p0
                            have := this.trans g0.1; linarith
    rw [abs_mul, abs_of_pos (show (0:ℝ) < 2^24 by positivity)] at b1 b2
    have c0 := g0.2
    change 2^24 * |hu1 x| ≤ max |(sg N.iv.l1 : ℝ)| |(sg N.iv.h1 : ℝ)| at b1
    change 2^24 * |hu2 x| ≤ max |(sg N.iv.l2 : ℝ)| |(sg N.iv.h2 : ℝ)| at b2
    change 2^24 * hu x ≤ (sg N.iv.h0 : ℝ) at c0
    rw [abs_of_nonneg z, le_div_iff₀ (by positivity)]
    linarith
  · have g0 := (R x hx).1
    have : (0:ℝ) ≤ sg N.iv.l0 := by exact_mod_cast p0
    have := this.trans g0.1; linarith

/-- the arithmetic data of an interval -/
theorem iv_x {N : Nd} (hN : N ∈ ndL) : (N.iv.x0 : ℤ) = at' T24.One.X N.m ∧ (N.iv.x1 : ℤ) = at' T24.One.X (N.m+1) ∧ (N.iv.w : ℤ) = (at' T24.One.X (N.m+1) - at' T24.One.X N.m)^2 := by
  have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ranges).1 N hN
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.2, h.1.2, h.2.trans (by unfold T24.One.sq; ring)⟩
/-- the data of a node: coordinate, sine square, bounds of the hinge function -/
theorem nv_ok {N : Nv} (hN : N ∈ nvL) : (N.x : ℤ) = at' T24.One.X N.m ∧ (N.s : ℤ) = 10000^2 - (N.x:ℤ)^2 ∧ (N.l : ℝ) ≤ 2^60 * hu (xn N.m) ∧ 2^60 * hu (xn N.m) ≤ (N.h : ℝ) := by
  have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ranges).2 N hN
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have e := ev_pe hp (at' T24.One.X N.m - 6100) 2100 (by decide) (by norm_num)
  have t : (((at' T24.One.X N.m - 6100 : ℤ)) : ℝ) / ((2100:ℤ):ℝ) = (100 * xn N.m - 61)/21 := by unfold xn; push_cast; ring
  rw [t, show hp.length - 1 = 6 from rfl] at e
  have e2 : ((T24.One.ev hp (at' T24.One.X N.m - 6100) 2100 : ℤ) : ℝ) * 2^60 = (2^60 * hu (xn N.m)) * (2100^6 * 10^12) := by rw [e]; unfold hu; push_cast; ring
  have k : (0:ℝ) < 2100^6 * 10^12 := by positivity
  have h1' : (N.l : ℝ) * (2100^6 * 10^12) ≤ ((T24.One.ev hp (at' T24.One.X N.m - 6100) 2100 : ℤ) : ℝ) * 2^60 := by exact_mod_cast h1
  have h2' : ((T24.One.ev hp (at' T24.One.X N.m - 6100) 2100 : ℤ) : ℝ) * 2^60 ≤ (N.h : ℝ) * (2100^6 * 10^12) := by exact_mod_cast h2
  rw [e2] at h1' h2'
  exact ⟨h3, by rw [h4, h3]; unfold T24.One.sq; ring, le_of_mul_le_mul_right h1' k, le_of_mul_le_mul_right h2' k⟩
end P24.Ang
