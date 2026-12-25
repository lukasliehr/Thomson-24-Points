import P24.PlanPoly

/-! The Legendre polynomials of degrees 1 to 13 times 1024 (`work/plan/leg.py`), checked by the recurrence of the derivatives,
and the energy bound for weights that depend on classes of labels. -/

namespace P24.Plan
open Finset

def leg : List Poly := [
  [0, 1024],
  [-512, 0, 1536],
  [0, -1536, 0, 2560],
  [384, 0, -3840, 0, 4480],
  [0, 1920, 0, -8960, 0, 8064],
  [-320, 0, 6720, 0, -20160, 0, 14784],
  [0, -2240, 0, 20160, 0, -44352, 0, 27456],
  [280, 0, -10080, 0, 55440, 0, -96096, 0, 51480],
  [0, 2520, 0, -36960, 0, 144144, 0, -205920, 0, 97240],
  [-252, 0, 13860, 0, -120120, 0, 360360, 0, -437580, 0, 184756],
  [0, -2772, 0, 60060, 0, -360360, 0, 875160, 0, -923780, 0, 352716],
  [231, 0, -18018, 0, 225225, 0, -1021020, 0, 2078505, 0, -1939938, 0, 676039],
  [0, 3003, 0, -90090, 0, 765765, 0, -2771340, 0, 4849845, 0, -4056234, 0, 1300075]]

/-- `q0, q1` are the derivatives of order `k, k+1`; `m + k = n`. -/
def legSteps (n : Int) : Nat → Int → Poly → Poly → Bool
  | 0, _, q0, q1 => decide (0 < q0.headD 0) && ((q0.tail).isEmpty && isZero q1)
  | m + 1, k, q0, q1 =>
    match der q1 with
    | q2 => isZero (sub (smul ((n - k) * (n + k + 1)) q0)
        (sub (smul (2 * (k + 1)) (0 :: q1)) (mul [1, 0, -1] q2))) && legSteps n m (k + 1) q1 q2
def legAll : Nat → List Poly → Bool
  | _, [] => true
  | n, q :: l => ((hom [1] [1] q).1.headD 0 == 1024) && (legSteps n n 0 q (der q) && legAll (n + 1) l)

set_option Elab.async false in
theorem legAll_ok : legAll 1 leg = true := by decide +kernel

noncomputable section
open Zonal

theorem D_deriv_all (n k : ℕ) (x : ℝ) : HasDerivAt (D n k) (D n (k+1) x) x := by
  rcases Nat.lt_or_ge n k with h | h
  · have e : D n k = fun _ => 0 := funext (D_hi h)
    rw [e, D_hi (by omega)]; exact hasDerivAt_const x 0
  · exact D_deriv h x

theorem legSteps_sound (n m k : ℕ) (hk : m + k = n) (q0 : Poly) (h : legSteps n m k q0 (der q0) = true) :
    ∃ c : ℝ, ∀ x, D n k x = c * ev q0 x ∧ D n (k+1) x = c * ev (der q0) x := by
  induction m generalizing k q0 with
  | zero =>
    obtain rfl : k = n := by omega
    simp only [legSteps, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, h1, h2⟩ := h
    cases q0 with
    | nil => simp at h0
    | cons a t =>
      obtain rfl : t = [] := by simpa using h1
      have a0 : (a : ℝ) ≠ 0 := by
        have : (0 : ℤ) < a := by simpa using h0
        exact_mod_cast this.ne'
      refine ⟨top k k / a, fun x => ⟨?_, ?_⟩⟩
      · rw [D_eq_top]; simp [a0]
      · rw [D_hi (Nat.lt_succ_self k), ev_zero h2, mul_zero]
  | succ m ih =>
    simp only [legSteps, Bool.and_eq_true] at h
    obtain ⟨c, hc⟩ := ih (k+1) (by omega) (der q0) (by exact_mod_cast h.2)
    refine ⟨c, fun x => ⟨?_, (hc x).1⟩⟩
    have z := ev_zero h.1 x
    simp only [ev_sub, ev_smul, ev_mul, ev_cons, ev_nil] at z
    push_cast at z
    have kn : k < n := by omega
    rw [D_step kn, (hc x).1, (hc x).2, div_eq_iff (μ_pos kn).ne', μ]
    linear_combination (-c) * z

theorem legAll_sound (n : ℕ) (l : List Poly) (h : legAll n l = true) (i : ℕ) (hi : i < l.length) (x : ℝ) :
    ev l[i] x = 1024 * P (n + i) x := by
  induction l generalizing n i with
  | nil => simp at hi
  | cons q l ih =>
    simp only [legAll, Bool.and_eq_true, beq_iff_eq] at h
    cases i with
    | zero =>
      obtain ⟨c, hc⟩ := legSteps_sound n n 0 (by omega) q (by exact_mod_cast h.2.1)
      have one : ev q 1 = 1024 := by
        have e := hom_fst [1] [1] q 0 (y := 1) (by simp)
        have b : ev (hom [1] [1] q).1 0 = ((hom [1] [1] q).1.headD 0 : ℤ) := by
          cases (hom [1] [1] q).1 <;> simp
        rw [b, h.1] at e; simpa using e.symm
      have p := (hc 1).1
      rw [D_one (Nat.zero_le n), one] at p
      have t : top n 0 = 1 := by simp [top]
      have c1 : c = 1 / 1024 := by rw [t] at p; linarith
      have g := (hc x).1
      simp only [List.getElem_cons_zero, add_zero]
      rw [P, g, c1]; ring
    | succ i =>
      have g := ih (n + 1) h.2.2 i (by simpa using hi)
      simpa [add_assoc, add_comm 1 i] using g

theorem leg_eq (i : ℕ) (hi : i < leg.length) (x : ℝ) : ev leg[i] x = 1024 * P (1 + i) x :=
  legAll_sound 1 leg legAll_ok i hi x

/-! ## Weights for classes of labels

`rows` has for every degree a list of vectors `r`; the matrix of the degree is `∑ r rᵀ / 2^44`. -/

def mat (rs : List (List Int)) (a b : Nat) : Int := (rs.map fun r => nth r a * nth r b).sum
/-- `2^53` times twice the class kernel. -/
def hp (rows : List (List (List Int))) (a b : Nat) : Poly := lin (rows.map fun rs => mat rs a b) leg

theorem mat_comm (rs : List (List Int)) (a b : ℕ) : mat rs a b = mat rs b a := by
  unfold mat; simp_rw [mul_comm]
theorem hp_comm (rows : List (List (List Int))) (a b : ℕ) : hp rows a b = hp rows b a := by
  unfold hp; simp_rw [mat_comm]

theorem mat_psd {Y : Config} (hu : ∀ i, ‖Y i‖ = 1) (c : Label → ℕ) (n : ℕ) (rs : List (List Int)) :
    0 ≤ ∑ i, ∑ j, (mat rs (c i) (c j) : ℝ) * P n (inner ℝ (Y i) (Y j)) := by
  induction rs with
  | nil => simp [mat]
  | cons r rs ih =>
    have h := P24.zonal_weights (fun i => (nth r (c i) : ℝ)) hu n
    have e : ∀ i j, (mat (r :: rs) (c i) (c j) : ℝ) * P n (inner ℝ (Y i) (Y j)) =
        (nth r (c i) : ℝ) * nth r (c j) * P n (inner ℝ (Y i) (Y j)) + mat rs (c i) (c j) * P n (inner ℝ (Y i) (Y j)) := by
      intro i j; simp only [mat, List.map_cons, List.sum_cons]; push_cast; ring
    simp_rw [e, sum_add_distrib]
    exact add_nonneg h ih

theorem lin_psd {Y : Config} (hu : ∀ i, ‖Y i‖ = 1) (c : Label → ℕ) (rows : List (List (List Int))) (ps : List Poly) (n : ℕ)
    (hp : ∀ i (hi : i < ps.length), ∀ x, ev ps[i] x = 1024 * P (n + i) x) :
    0 ≤ ∑ i, ∑ j, ev (lin (rows.map fun rs => mat rs (c i) (c j)) ps) (inner ℝ (Y i) (Y j)) := by
  induction rows generalizing ps n with
  | nil => simp [lin]
  | cons rs rows ih =>
    cases ps with
    | nil => simp [lin]
    | cons p ps =>
      have h0 := hp 0 (by simp)
      simp only [List.getElem_cons_zero, add_zero] at h0
      have t := ih ps (n + 1) (fun i hi x => by
        have := hp (i + 1) (by simpa using hi) x
        simpa [add_assoc, add_comm 1 i] using this)
      have m := mat_psd hu c n rs
      simp only [List.map_cons, lin, ev_add, ev_smul, h0, sum_add_distrib]
      refine add_nonneg ?_ t
      have e : ∀ i j, (mat rs (c i) (c j) : ℝ) * (1024 * P n (inner ℝ (Y i) (Y j))) =
        1024 * (mat rs (c i) (c j) * P n (inner ℝ (Y i) (Y j))) := fun i j => by ring
      simp_rw [e, ← mul_sum]
      exact mul_nonneg (by norm_num) m

/-- The potential minus the class kernel. -/
def gk (rows : List (List (List Int))) (a b : ℕ) (t : ℝ) : ℝ := cf t - ev (hp rows a b) t / 2 ^ 53

theorem gk_comm (rows : List (List (List Int))) (a b : ℕ) (t : ℝ) : gk rows a b t = gk rows b a t := by
  unfold gk; rw [hp_comm]

theorem inv_dist {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖x - y‖⁻¹ = cf (inner ℝ x y) := by
  have e : ‖x - y‖ ^ 2 = 2 - 2 * inner ℝ x y := by rw [norm_sub_sq_real, hx, hy]; ring
  rw [cf, ← e, Real.sqrt_sq (norm_nonneg _), one_div]

/-- The energy bound: twice the energy is at least the sum of `gk` over ordered pairs minus the diagonal. -/
theorem class_energy {Y : Config} (hu : ∀ i, ‖Y i‖ = 1) (c : Label → ℕ) (rows : List (List (List Int))) :
    (∑ i, ∑ j, if i = j then 0 else gk rows (c i) (c j) (inner ℝ (Y i) (Y j))) ≤
      2 * energy Y + ∑ i, ev (hp rows (c i) (c i)) 1 / 2 ^ 53 := by
  have psd : 0 ≤ ∑ i, ∑ j, ev (hp rows (c i) (c j)) (inner ℝ (Y i) (Y j)) := lin_psd hu c rows leg 1 leg_eq
  have en : 2 * energy Y = ∑ i, ∑ j, if i = j then 0 else cf (inner ℝ (Y i) (Y j)) := by
    have h1 : energy Y = ∑ i, ∑ j, if i < j then cf (inner ℝ (Y i) (Y j)) else 0 := by
      unfold energy
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [inv_dist (hu i) (hu j)]
    have h2 : energy Y = ∑ i, ∑ j, if j < i then cf (inner ℝ (Y i) (Y j)) else 0 := by
      rw [h1, sum_comm]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [real_inner_comm]
    rw [two_mul]; nth_rw 1 [h1]; rw [h2, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have split : ∀ i j, (if i = j then 0 else gk rows (c i) (c j) (inner ℝ (Y i) (Y j))) =
      (if i = j then 0 else cf (inner ℝ (Y i) (Y j))) - ev (hp rows (c i) (c j)) (inner ℝ (Y i) (Y j)) / 2 ^ 53 +
        if i = j then ev (hp rows (c i) (c i)) 1 / 2 ^ 53 else 0 := by
    intro i j
    by_cases h : i = j
    · subst h
      rw [if_pos rfl, if_pos rfl, if_pos rfl, real_inner_self_eq_norm_sq, hu i]; norm_num
    · rw [if_neg h, if_neg h, if_neg h, gk, add_zero]
  simp_rw [split, sum_add_distrib, sum_sub_distrib, ← sum_div]
  rw [← en]
  simp only [sum_ite_eq, mem_univ, if_true]
  have : 0 ≤ (∑ i, ∑ j, ev (hp rows (c i) (c j)) (inner ℝ (Y i) (Y j))) / 2 ^ 53 := by positivity
  rw [← sum_div]
  linarith

end
end P24.Plan
