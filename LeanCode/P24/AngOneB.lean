import P24.AngOne
import P24.AngSide

/-! # The one-variable part: potential and Legendre polynomials -/
namespace P24.Ang
open T24.One P24.Curv

/-- `(2 - 2u)^(-1/2)` -/
noncomputable def pf (u : ℝ) : ℝ := (√(2 - 2*u))⁻¹
theorem pf_pos {u : ℝ} (h : u < 1) : 0 < pf u := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
theorem sf_pf (u : ℝ) : sf u = pf u / 2 := by unfold sf pf; rw [one_div, mul_inv]; ring
theorem d_pf {u : ℝ} (h : u < 1) : HasDerivAt pf (pf u^3) u := by
  have p : 0 < 2 - 2*u := by linarith
  have r := Real.sqrt_pos.mpr p
  have q := ((((hasDerivAt_id u).const_mul 2).const_sub 2).sqrt p.ne').inv r.ne'
  refine q.congr_deriv ?_
  unfold pf
  have e := Real.sq_sqrt p.le
  simp only [id]
  field_simp
theorem d_pf_pow {u : ℝ} (h : u < 1) (k : ℕ) (c : ℝ) : HasDerivAt (fun t => c * pf t^(k+1)) (c * (k+1) * pf u^(k+3)) u :=
  (((d_pf h).fun_pow (k+1)).const_mul c).congr_deriv (by rw [Nat.add_sub_cancel]; push_cast; ring)
theorem pf_mono {u v : ℝ} (h : u ≤ v) (hv : v < 1) : pf u ≤ pf v := by
  unfold pf
  exact inv_anti₀ (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt (by linarith))
theorem Er_sf {a b : ℝ} (ab : a < b) (hb : b < 1) : Er sf a b (641501 / 80000000 * (960 * sf b^7)) := by
  have e : sf = fun t => 1/2 * pf t^(0+1) := by funext t; rw [sf_pf]; ring
  have l {x : ℝ} (hx : x ∈ Set.Icc a b) : x < 1 := hx.2.trans_lt hb
  rw [e]
  refine Er.of ab (fun x hx => d_pf_pow (l hx) 0 (1/2)) (fun x hx => d_pf_pow (l hx) 2 _) (fun x hx => d_pf_pow (l hx) 4 _) fun x hx => ?_
  have p := pf_pos (l hx)
  have m := pow_le_pow_left₀ p.le (pf_mono hx.2 hb) 7
  rw [abs_of_nonneg (by positivity)]
  push_cast; norm_num
  nlinarith

/-- the Legendre polynomials (`l` counts from 0) -/
noncomputable def Lp (l : ℕ) (u : ℝ) : ℝ := pe ((P16.getD l []).map fun i : ℤ => (i:ℝ)) u / 16

theorem ev_pe : ∀ (l : List ℤ) (x u : ℤ), l ≠ [] → u ≠ 0 → ((T24.One.ev l x u : ℤ) : ℝ) = (u:ℝ)^(l.length - 1) * pe (l.map fun i : ℤ => (i:ℝ)) ((x:ℝ)/u)
  | [], _, _, h, _ => absurd rfl h
  | [c], x, u, _, _ => by simp [T24.One.ev, pe]
  | c :: d :: cs, x, u, _, hu => by
    have := ev_pe (d :: cs) x u (by simp) hu
    have u0 : (u:ℝ) ≠ 0 := by exact_mod_cast hu
    simp only [T24.One.ev, List.map_cons, pe] at this ⊢
    push_cast at this ⊢
    rw [this]
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [pow_succ]; field_simp

theorem pe_split (p : List ℤ) (t : ℝ) : pe (p.map fun i : ℤ => (i:ℝ)) t = pe ((p.map fun c => max c 0).map fun i : ℤ => (i:ℝ)) t - pe ((p.map fun c => max (-c) 0).map fun i : ℤ => (i:ℝ)) t := by
  induction p with
  | nil => simp [pe]
  | cons c p ih =>
    simp only [List.map_cons, pe] at ih ⊢; rw [ih]
    have : (c:ℝ) = ((max c 0 : ℤ):ℝ) - ((max (-c) 0 : ℤ):ℝ) := by
      rw [← Int.cast_sub]; congr 1; omega
    rw [this]; ring
theorem pe_mono : ∀ (l : List ℝ), (∀ c ∈ l, 0 ≤ c) → ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → 0 ≤ pe l s ∧ pe l s ≤ pe l t
  | [], _, _, _, _, _ => by simp [pe]
  | c :: l, h, s, t, h0, h1 => by
    have i := pe_mono l (fun c hc => h c (List.mem_cons_of_mem _ hc)) h0 h1
    have c0 := h c List.mem_cons_self
    simp only [pe]
    exact ⟨by have := mul_nonneg h0 i.1; linarith, by have := mul_le_mul h1 i.2 i.1 (h0.trans h1); linarith⟩
theorem bd_sound {p : List ℤ} (hp : p ≠ []) {A B : ℤ} (hA : 0 ≤ A) {t : ℝ} (h1 : (A:ℝ)/10000 ≤ t) (h2 : t ≤ (B:ℝ)/10000) :
    (10000:ℝ)^(p.length - 1) * |pe (p.map fun i : ℤ => (i:ℝ)) t| ≤ (bd p A B : ℤ) := by
  have a0 : 0 ≤ (A:ℝ)/10000 := by have : (0:ℝ) ≤ A := by exact_mod_cast hA
                                  positivity
  have q0 : ∀ c ∈ (p.map fun c => max c 0).map (fun i : ℤ => (i:ℝ)), (0:ℝ) ≤ c := by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨d, ⟨e, _, rfl⟩, rfl⟩ := hc; exact_mod_cast le_max_right _ _
  have r0 : ∀ c ∈ (p.map fun c => max (-c) 0).map (fun i : ℤ => (i:ℝ)), (0:ℝ) ≤ c := by
    intro c hc; simp only [List.mem_map] at hc; obtain ⟨d, ⟨e, _, rfl⟩, rfl⟩ := hc; exact_mod_cast le_max_right _ _
  have q1 := pe_mono _ q0 a0 h1; have q2 := pe_mono _ q0 (a0.trans h1) h2
  have r1 := pe_mono _ r0 a0 h1; have r2 := pe_mono _ r0 (a0.trans h1) h2
  have E (g : ℤ → ℤ) (x : ℤ) := ev_pe (p.map g) x 10000 (by simpa using hp) (by norm_num)
  have K : (0:ℝ) < 10000^(p.length - 1) := by positivity
  rw [pe_split]
  unfold bd
  push_cast
  rw [E, E, E, E]
  simp only [List.length_map]
  push_cast
  set Q := pe ((p.map fun c => max c 0).map fun i : ℤ => (i:ℝ))
  set R := pe ((p.map fun c => max (-c) 0).map fun i : ℤ => (i:ℝ))
  rcases le_total 0 (Q t - R t) with h|h
  · rw [abs_of_nonneg h]
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_left _ _))
    have := mul_le_mul_of_nonneg_left (show Q t - R t ≤ Q (B/10000) - R (A/10000) by linarith) K.le
    linarith
  · rw [abs_of_nonpos h]
    refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
    have := mul_le_mul_of_nonneg_left (show -(Q t - R t) ≤ R (B/10000) - Q (A/10000) by linarith) K.le
    linarith

theorem P16_len : ∀ l < 6, (P16.getD l []).length = l + 2 := by decide
theorem d3_len : ∀ l < 6, 2 ≤ l → (d3 (P16.getD l [])).length = l - 1 := by decide
theorem d3_eq : ∀ l < 6, d1 (d1 (d1 ((P16.getD l []).map fun i : ℤ => (i:ℝ)))) = (d3 (P16.getD l [])).map fun i : ℤ => (i:ℝ) := by
  intro l hl
  interval_cases l <;> simp [P16, d3, d1, wt, List.range, List.range.loop] <;> norm_num
/-- bound of the third derivative of `16 P_l`, times `10^12` -/
def M3 (n l : ℕ) : ℤ := if l < 2 then 0 else bd (d3 (P16.getD l [])) (at' X n) (at' X (n+1)) * 10000^(5-l)
theorem Er_Lp {n l : ℕ} (hn : n ∈ ivs) (hl : l < 6) (sg : ℝ) (hs : |sg| = 1) : Er (fun t => sg * Lp l t) (xn n) (xn (n+1)) (641501 / 80000000 * ((M3 n l : ℝ) / (16 * 10000^3))) := by
  have X := X_mono n hn
  have ab : xn n < xn (n+1) := by unfold xn; have : (at' T24.One.X n : ℝ) < at' T24.One.X (n+1) := by exact_mod_cast X.2.1
                                  linarith
  have d (L : List ℝ) (c : ℝ) (x : ℝ) : HasDerivAt (fun t => c * pe L t) (c * pe (d1 L) x) x := (d_pe L x).const_mul c
  have e : (fun t => sg * Lp l t) = fun t => (sg/16) * pe ((P16.getD l []).map fun i : ℤ => (i:ℝ)) t := by funext t; unfold Lp; ring
  rw [e]
  refine Er.of ab (fun x _ => d _ _ x) (fun x _ => d _ _ x) (fun x _ => d _ _ x) fun x hx => ?_
  rw [d3_eq l hl, abs_mul, abs_div, hs]
  unfold M3
  split_ifs with h
  · have : d3 (P16.getD l []) = [] := by interval_cases l <;> rfl
    rw [this]; simp [pe]
  · have len := d3_len l hl (by omega)
    have b := bd_sound (p := d3 (P16.getD l [])) (by intro e; rw [e] at len; simp at len; omega) (by omega : 0 ≤ at' T24.One.X n) (B := at' T24.One.X (n+1)) hx.1 hx.2
    rw [len] at b
    have p : (10000:ℝ)^3 = 10000^(l-1-1) * 10000^(5-l) := by rw [← pow_add]; congr 1; omega
    push_cast
    rw [show |(16:ℝ)| = 16 by norm_num, p, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right b (show (0:ℝ) ≤ 10000^(5-l) by positivity)
    linarith
end P24.Ang
