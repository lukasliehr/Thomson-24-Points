import P24.TermEx
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators

/-! # The same expressions in one variable

`Ex.check1` is the check of `TermEx` for expressions in the variable `x` only: the polynomial is evaluated at `2 ^ W`
modulo `2 ^ (W (D + 1))`.  The columns of squares are packed without gaps. -/

namespace P24.Term
open CAP CAP.Wsos Finset Polynomial

structure Lay1 where
  W : ℕ
  D : ℕ
  w0 : ℕ

namespace Ex
/-- digit `j` of a column, minus the offset -/
def cf (w0 c j : ℕ) : ℤ := ((c >>> (w0 * j) &&& mask w0 : ℕ) : ℤ) - 2 ^ (w0 - 1)

noncomputable def poly1 (w0 : ℕ) : Ex → ℤ[X]
  | n c => C (c : ℤ)
  | x => X
  | y => 0
  | z => 0
  | add a b => poly1 w0 a + poly1 w0 b
  | sub a b => poly1 w0 a - poly1 w0 b
  | mul a b => poly1 w0 a * poly1 w0 b
  | sq d r col => ∑ i ∈ range r, (∑ j ∈ range (d + 1), C (cf w0 (col i) j) * X ^ j) ^ 2

noncomputable def ev1 (t : ℝ) : ℤ[X] →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) t
noncomputable def val1 (w0 : ℕ) (t : ℝ) (e : Ex) : ℝ := ev1 t (poly1 w0 e)

theorem isVal1 (w0 : ℕ) (t : ℝ) : IsVal (val1 w0 t) where
  n k := by simp [val1, poly1, ev1]
  add a b := by simp [val1, poly1]
  sub a b := by simp [val1, poly1]
  mul a b := by simp [val1, poly1]
  sq d r c := by
    unfold val1
    rw [poly1, map_sum]
    exact sum_nonneg fun i _ => by rw [map_pow]; positivity
theorem val1_x (w0 : ℕ) (t : ℝ) : val1 w0 t x = t := by simp [val1, poly1, ev1]

/-! ## Evaluation -/
/-- `∑ i ≤ j, digit i * 2 ^ (W i)` -/
def cnum (W w0 c : ℕ) : ℕ → ℕ
  | 0 => Nat.land (Nat.shiftRight c (Nat.mul w0 0)) (mask w0)
  | j + 1 => Nat.add (cnum W w0 c j) (Nat.shiftLeft (Nat.land (Nat.shiftRight c (Nat.mul w0 (Nat.succ j))) (mask w0)) (Nat.mul W (Nat.succ j)))
def ones (W : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => Nat.add (ones W j) (Nat.shiftLeft 1 (Nat.mul W (Nat.succ j)))
/-- `(a - b) ^ 2` -/
def dsq (a b : ℕ) : ℕ := Nat.mul (Nat.add (Nat.sub a b) (Nat.sub b a)) (Nat.add (Nat.sub a b) (Nat.sub b a))
def sqs (W w0 d : ℕ) (col : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => Nat.add (sqs W w0 d col i) (dsq (cnum W w0 (col i) d) (Nat.mul (Nat.pow 2 (Nat.sub w0 1)) (ones W d)))

def num1 (L : Lay1) (pM mM : ℕ) : Ex → ℕ
  | n c => c
  | x => Nat.shiftLeft 1 L.W
  | y => 0
  | z => 0
  | add a b => Nat.add (num1 L pM mM a) (num1 L pM mM b)
  | sub a b => Nat.land (subM pM mM (num1 L pM mM a) (num1 L pM mM b)) mM
  | mul a b => mulM mM (num1 L pM mM a) (num1 L pM mM b)
  | sq d r col => sqs L.W L.w0 d col r

def bd1 (w0 : ℕ) : Ex → ℕ × ℕ
  | n c => (c, 0)
  | x => (1, 1)
  | y => (0, 0)
  | z => (0, 0)
  | add a b => (Nat.add (bd1 w0 a).1 (bd1 w0 b).1, max (bd1 w0 a).2 (bd1 w0 b).2)
  | sub a b => (Nat.add (bd1 w0 a).1 (bd1 w0 b).1, max (bd1 w0 a).2 (bd1 w0 b).2)
  | mul a b => (Nat.mul (bd1 w0 a).1 (bd1 w0 b).1, Nat.add (bd1 w0 a).2 (bd1 w0 b).2)
  | sq d r _ => (Nat.mul r (Nat.pow (Nat.mul (Nat.succ d) (Nat.pow 2 (Nat.sub w0 1))) 2), Nat.mul d 2)

/-- the `n` slots of `N` are smaller than `2 ^ w` -/
def dig1 (W w : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, N => Nat.ble (Nat.land N (mask W)) (mask w) && dig1 W w k (Nat.shiftRight N W)

def check1 (L : Lay1) (w : ℕ) (e : Ex) : Bool :=
  Nat.ble 1 L.w0 && Nat.ble 1 w && Nat.ble w L.W && Nat.ble (bd1 L.w0 e).2 L.D &&
    Nat.blt (Nat.add (bd1 L.w0 e).1 (Nat.pow 2 w)) (Nat.pow 2 L.W) &&
    dig1 L.W w (Nat.succ L.D) (Nat.land (Nat.add (num1 L (Nat.shiftLeft 1 (Nat.mul L.W (Nat.succ L.D)))
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul L.W (Nat.succ L.D))) 1) e) (Nat.mul (Nat.pow 2 (Nat.sub w 1)) (ones L.W L.D)))
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul L.W (Nat.succ L.D))) 1))

/-! ## Soundness -/
/-- coefficients bounded by those of a polynomial with nonnegative coefficients -/
def Dom (f : ℤ[X]) (B d : ℕ) : Prop := ∃ G : ℕ[X], (∀ i, |f.coeff i| ≤ (G.coeff i : ℤ)) ∧ G.eval 1 ≤ B ∧ G.natDegree ≤ d

theorem Dom.add {f g : ℤ[X]} {B B' d d' : ℕ} (h : Dom f B d) (h' : Dom g B' d') : Dom (f + g) (B + B') (max d d') := by
  obtain ⟨G, a1, a2, a3⟩ := h
  obtain ⟨H, b1, b2, b3⟩ := h'
  refine ⟨G + H, fun i => ?_, by rw [eval_add]; exact Nat.add_le_add a2 b2, (natDegree_add_le _ _).trans (max_le_max a3 b3)⟩
  rw [coeff_add, coeff_add]; push_cast
  exact (abs_add_le _ _).trans (add_le_add (a1 i) (b1 i))
theorem Dom.neg {f : ℤ[X]} {B d : ℕ} (h : Dom f B d) : Dom (-f) B d := by
  obtain ⟨G, a1, a2⟩ := h
  exact ⟨G, fun i => by rw [coeff_neg, abs_neg]; exact a1 i, a2⟩
theorem Dom.mul {f g : ℤ[X]} {B B' d d' : ℕ} (h : Dom f B d) (h' : Dom g B' d') : Dom (f * g) (B * B') (d + d') := by
  obtain ⟨G, a1, a2, a3⟩ := h
  obtain ⟨H, b1, b2, b3⟩ := h'
  refine ⟨G * H, fun i => ?_, by rw [eval_mul]; exact Nat.mul_le_mul a2 b2, natDegree_mul_le.trans (Nat.add_le_add a3 b3)⟩
  rw [coeff_mul, coeff_mul]; push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (a1 _) (b1 _) (abs_nonneg _) (by positivity)
theorem Dom.mono {f : ℤ[X]} {B B' d d' : ℕ} (h : Dom f B d) (h1 : B ≤ B') (h2 : d ≤ d') : Dom f B' d' := by
  obtain ⟨G, a1, a2, a3⟩ := h
  exact ⟨G, a1, a2.trans h1, a3.trans h2⟩
theorem Dom.zero : Dom 0 0 0 := ⟨0, fun i => by simp, by simp, by simp⟩
theorem Dom.nat (c : ℕ) : Dom (C (c : ℤ)) c 0 := by
  refine ⟨C c, fun i => ?_, by simp, by simp⟩
  rw [coeff_C, coeff_C]; split_ifs <;> simp
theorem Dom.X : Dom Polynomial.X 1 1 := by
  refine ⟨Polynomial.X, fun i => ?_, by simp, natDegree_X_le⟩
  rw [coeff_X, coeff_X]; split_ifs <;> simp
theorem Dom.sum {f : ℕ → ℤ[X]} {B d : ℕ} (h : ∀ i, Dom (f i) B d) : ∀ r, Dom (∑ i ∈ range r, f i) (r * B) d
  | 0 => by simpa using Dom.zero.mono le_rfl (Nat.zero_le d)
  | r + 1 => by
    rw [sum_range_succ]
    exact ((Dom.sum h r).add (h r)).mono (by ring_nf; exact le_rfl) (by simp)

theorem cf_abs {w0 : ℕ} (hw : 1 ≤ w0) (c j : ℕ) : |cf w0 c j| ≤ 2 ^ (w0 - 1) := by
  have h : (c >>> (w0 * j) &&& mask w0) < 2 ^ w0 := by
    have h1 : (c >>> (w0 * j) &&& mask w0) ≤ mask w0 := Nat.and_le_right
    have h2 : mask w0 = 2 ^ w0 - 1 := mask_eq w0
    have := Nat.two_pow_pos w0
    omega
  have h3 : 2 ^ w0 = 2 ^ (w0 - 1) + 2 ^ (w0 - 1) := by rw [← two_mul, ← pow_succ']; congr 1; omega
  have h4 : ((c >>> (w0 * j) &&& mask w0 : ℕ) : ℤ) < 2 ^ (w0 - 1) + 2 ^ (w0 - 1) := by
    rw [h3] at h; exact_mod_cast h
  unfold cf
  rw [abs_le]
  constructor
  · linarith [Int.natCast_nonneg (c >>> (w0 * j) &&& mask w0)]
  · linarith [show (0 : ℤ) ≤ 2 ^ (w0 - 1) by positivity]

theorem dom {w0 : ℕ} (hw : 1 ≤ w0) : ∀ e : Ex, Dom (poly1 w0 e) (bd1 w0 e).1 (bd1 w0 e).2
  | n c => Dom.nat c
  | x => Dom.X
  | y => Dom.zero
  | z => Dom.zero
  | add a b => (dom hw a).add (dom hw b)
  | sub a b => by rw [poly1, sub_eq_add_neg]; exact (dom hw a).add (dom hw b).neg
  | mul a b => (dom hw a).mul (dom hw b)
  | sq d r col => by
    have h : ∀ i, Dom (∑ j ∈ range (d + 1), C (cf w0 (col i) j) * X ^ j) ((d + 1) * 2 ^ (w0 - 1)) d := by
      intro i
      refine ⟨∑ j ∈ range (d + 1), C (2 ^ (w0 - 1)) * X ^ j, fun k => ?_, ?_, ?_⟩
      · rw [finsetSum_coeff, finsetSum_coeff]
        simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
        rw [sum_ite_eq (range (d + 1)) k, sum_ite_eq (range (d + 1)) k]
        split_ifs
        · exact_mod_cast cf_abs hw (col i) k
        · simp
      · rw [eval_finsetSum]; simp
      · refine natDegree_sum_le_of_forall_le _ _ fun j hj => (natDegree_C_mul_X_pow_le _ _).trans ?_
        have := mem_range.mp hj; omega
    have h2 := Dom.sum (fun i => (h i).mul (h i)) r
    simp only [← pow_two] at h2
    refine h2.mono (le_of_eq ?_) (by show d + d ≤ d * 2; omega)
    rfl

/-- the congruence of the evaluation -/
def Cong (W M N : ℕ) (f : ℤ[X]) : Prop := (N : ℤ) ≡ f.eval (2 ^ W) [ZMOD 2 ^ M]

theorem land_cong (N M : ℕ) : ((Nat.land N (Nat.sub (Nat.shiftLeft 1 M) 1) : ℕ) : ℤ) ≡ N [ZMOD 2 ^ M] := by
  have e : Nat.land N (Nat.sub (Nat.shiftLeft 1 M) 1) = N % 2 ^ M := by
    show N &&& (1 <<< M - 1) = _
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  rw [e]
  have := Int.mod_modEq (N : ℤ) ((2 : ℤ) ^ M)
  exact_mod_cast this

theorem cnum_eq (W w0 c : ℕ) : ∀ j, ((cnum W w0 c j : ℕ) : ℤ) =
    ∑ i ∈ range (j + 1), ((c >>> (w0 * i) &&& mask w0 : ℕ) : ℤ) * (2 ^ W) ^ i
  | 0 => by simp [cnum]
  | j + 1 => by
    rw [sum_range_succ, ← cnum_eq W w0 c j]
    show ((cnum W w0 c j + (c >>> (w0 * (j + 1)) &&& mask w0) <<< (W * (j + 1)) : ℕ) : ℤ) = _
    rw [Nat.shiftLeft_eq, pow_mul]; push_cast; rfl
theorem ones_eq (W : ℕ) : ∀ j, ((ones W j : ℕ) : ℤ) = ∑ i ∈ range (j + 1), (2 ^ W) ^ i
  | 0 => by simp [ones]
  | j + 1 => by
    rw [sum_range_succ, ← ones_eq W j]
    show ((ones W j + 1 <<< (W * (j + 1)) : ℕ) : ℤ) = _
    rw [Nat.one_shiftLeft, pow_mul]; push_cast; rfl
theorem dsq_eq (a b : ℕ) : ((dsq a b : ℕ) : ℤ) = ((a : ℤ) - b) ^ 2 := by
  show (((a - b + (b - a)) * (a - b + (b - a)) : ℕ) : ℤ) = _
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add]; push_cast [Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero]; push_cast [Nat.cast_sub h]; ring
theorem sqs_eq (W w0 d : ℕ) (col : ℕ → ℕ) : ∀ r, ((sqs W w0 d col r : ℕ) : ℤ) =
    (∑ i ∈ range r, (∑ j ∈ range (d + 1), C (cf w0 (col i) j) * X ^ j) ^ 2 : ℤ[X]).eval (2 ^ W)
  | 0 => by simp [sqs]
  | r + 1 => by
    rw [sum_range_succ, eval_add, ← sqs_eq W w0 d col r]
    show ((sqs W w0 d col r + dsq (cnum W w0 (col r) d) (2 ^ (w0 - 1) * ones W d) : ℕ) : ℤ) = _
    rw [Nat.cast_add, dsq_eq, cnum_eq, Nat.cast_mul, ones_eq, eval_pow, eval_finsetSum, mul_sum, ← sum_sub_distrib]
    congr 2
    refine sum_congr rfl fun j _ => ?_
    rw [eval_mul, eval_C, eval_pow, eval_X, cf]; push_cast; ring

theorem num1_cong (L : Lay1) (M : ℕ) : ∀ e : Ex,
    Cong L.W M (num1 L (Nat.shiftLeft 1 M) (Nat.sub (Nat.shiftLeft 1 M) 1) e) (poly1 L.w0 e)
  | n c => by simp [Cong, num1, poly1]
  | x => by
    show ((1 <<< L.W : ℕ) : ℤ) ≡ _ [ZMOD _]
    rw [Nat.one_shiftLeft, poly1, eval_X]; push_cast; rfl
  | y => by simp [Cong, num1, poly1]
  | z => by simp [Cong, num1, poly1]
  | add a b => by
    have := (num1_cong L M a).add (num1_cong L M b)
    unfold Cong
    rw [poly1, eval_add]
    exact_mod_cast this
  | sub a b => by
    have h1 := num1_cong L M a
    have h2 := (land_cong (num1 L (Nat.shiftLeft 1 M) (Nat.sub (Nat.shiftLeft 1 M) 1) b) M).trans (num1_cong L M b)
    unfold Cong at h1 ⊢
    rw [poly1, eval_sub]
    refine (land_cong _ M).trans ?_
    generalize num1 L (Nat.shiftLeft 1 M) (Nat.sub (Nat.shiftLeft 1 M) 1) a = A at *
    have hle : Nat.land (num1 L (Nat.shiftLeft 1 M) (Nat.sub (Nat.shiftLeft 1 M) 1) b) (Nat.sub (Nat.shiftLeft 1 M) 1) ≤ 2 ^ M := by
      refine Nat.and_le_right.trans ?_
      show 1 <<< M - 1 ≤ _
      rw [Nat.one_shiftLeft]; exact Nat.sub_le _ _
    unfold subM
    generalize Nat.land (num1 L (Nat.shiftLeft 1 M) (Nat.sub (Nat.shiftLeft 1 M) 1) b) (Nat.sub (Nat.shiftLeft 1 M) 1) = B at *
    have e : ((Nat.sub (Nat.add A (Nat.shiftLeft 1 M)) B : ℕ) : ℤ) = A - B + 2 ^ M := by
      show ((A + 1 <<< M - B : ℕ) : ℤ) = _
      rw [Nat.one_shiftLeft, Nat.cast_sub (by omega)]; push_cast; ring
    rw [e]
    have h3 := (h1.sub h2).add (show ((2 : ℤ) ^ M) ≡ 0 [ZMOD 2 ^ M] from by simp [Int.ModEq])
    simpa using h3
  | mul a b => by
    have := (num1_cong L M a).mul (num1_cong L M b)
    unfold Cong
    rw [poly1, eval_mul]
    refine (land_cong _ M).trans ?_
    exact_mod_cast this
  | sq d r col => by
    unfold Cong
    rw [poly1, ← sqs_eq]; rfl

/-- small digits are determined by the value -/
theorem kron1 {X : ℤ} (hX : 0 < X) : ∀ (k : ℕ) (d : ℕ → ℤ), (∀ i, |d i| < X) → X ^ k ∣ ∑ i ∈ range k, d i * X ^ i →
    ∀ i < k, d i = 0
  | 0, _, _, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, d, hd, h => by
    rw [sum_range_succ'] at h
    have e : ∑ i ∈ range k, d (i + 1) * X ^ (i + 1) = X * ∑ i ∈ range k, d (i + 1) * X ^ i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [e, pow_zero, mul_one] at h
    have h0 : d 0 = 0 := by
      have h1 : X ∣ X * ∑ i ∈ range k, d (i + 1) * X ^ i + d 0 := (dvd_pow_self X (Nat.succ_ne_zero k)).trans h
      have h2 : X ∣ d 0 := (dvd_add_right (dvd_mul_right X _)).mp h1
      exact Int.eq_zero_of_abs_lt_dvd h2 (hd 0)
    rw [h0, add_zero, pow_succ'] at h
    have h3 := kron1 hX k (fun i => d (i + 1)) (fun i => hd _) ((mul_dvd_mul_iff_left hX.ne').mp h)
    intro i hi
    cases i with
    | zero => exact h0
    | succ i => exact h3 i (by omega)

theorem dig1_spec {W w : ℕ} : ∀ (k N : ℕ), dig1 W w k N = true →
    ∃ r : ℕ → ℕ, (∀ i, r i < 2 ^ w) ∧ (N : ℤ) ≡ ∑ i ∈ range k, (r i : ℤ) * (2 ^ W) ^ i [ZMOD (2 ^ W) ^ k]
  | 0, N, _ => ⟨fun _ => 0, fun _ => Nat.two_pow_pos w, by simp [Int.modEq_one]⟩
  | k + 1, N, h => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨r, hr, hs⟩ := dig1_spec k _ h2
    have e1 : Nat.land N (mask W) = N % 2 ^ W := by rw [mask_eq]; exact Nat.and_two_pow_sub_one_eq_mod N W
    have h3 : N % 2 ^ W < 2 ^ w := by
      have := Nat.le_of_ble_eq_true h1
      rw [e1] at this
      have h4 : mask w = 2 ^ w - 1 := mask_eq w
      have := Nat.two_pow_pos w
      omega
    refine ⟨fun i => Nat.casesOn i (N % 2 ^ W) r, fun i => by cases i with | zero => exact h3 | succ i => exact hr i, ?_⟩
    rw [sum_range_succ']
    have e2 : (N : ℤ) = 2 ^ W * ((Nat.shiftRight N W : ℕ) : ℤ) + ((N % 2 ^ W : ℕ) : ℤ) := by
      have : Nat.shiftRight N W = N / 2 ^ W := Nat.shiftRight_eq_div_pow N W
      rw [this]
      exact_mod_cast (Nat.div_add_mod N (2 ^ W)).symm
    have e3 : ∑ i ∈ range k, (r i : ℤ) * (2 ^ W) ^ (i + 1) = 2 ^ W * ∑ i ∈ range k, (r i : ℤ) * (2 ^ W) ^ i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    show (N : ℤ) ≡ ∑ i ∈ range k, (r i : ℤ) * (2 ^ W) ^ (i + 1) + ((N % 2 ^ W : ℕ) : ℤ) * (2 ^ W) ^ 0 [ZMOD _]
    rw [e3, pow_zero, mul_one]
    conv_lhs => rw [e2]
    refine Int.ModEq.add_right _ ?_
    rw [pow_succ']
    exact Int.ModEq.mul_left' hs

/-- **Soundness** in one variable. -/
theorem check1_sound {L : Lay1} {w : ℕ} {e : Ex} (h : check1 L w e = true) {t : ℝ} (ht : |t| ≤ 1) :
    |val1 L.w0 t e| ≤ ((L.D : ℝ) + 1) * 2 ^ (w - 1) := by
  obtain ⟨h0, h6⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h0, h5⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨h0, h4⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨h0, h3⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h0
  replace h1 := Nat.le_of_ble_eq_true h1
  replace h2 := Nat.le_of_ble_eq_true h2
  replace h4 := Nat.le_of_ble_eq_true h4
  replace h5 : (bd1 L.w0 e).1 + 2 ^ w < 2 ^ L.W := Nat.blt_eq.mp h5
  obtain ⟨G, g1, g2, g3⟩ := dom h1 e
  have hG : ∀ i, G.coeff i ≤ (bd1 L.w0 e).1 := by
    intro i
    refine le_trans ?_ g2
    rw [eval_eq_sum_range]
    by_cases hi : i ≤ G.natDegree
    · simpa using single_le_sum (f := fun i => G.coeff i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hi))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hi)]; exact Nat.zero_le _
  have hz : ∀ i, L.D < i → (poly1 L.w0 e).coeff i = 0 := by
    intro i hi
    have h7 := g1 i
    replace h4 : (bd1 L.w0 e).2 ≤ L.D := h4
    rw [coeff_eq_zero_of_natDegree_lt (show G.natDegree < i by omega)] at h7
    exact abs_nonpos_iff.mp (by simpa using h7)
  obtain ⟨r, r1, r2⟩ := dig1_spec _ _ h6
  have hc := num1_cong L (L.W * (L.D + 1)) e
  have hev : (poly1 L.w0 e).eval (2 ^ L.W) = ∑ i ∈ range (L.D + 1), (poly1 L.w0 e).coeff i * (2 ^ L.W) ^ i := by
    refine eval_eq_sum_range' ?_ _
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => hz i hi)
  have key : (2 ^ L.W : ℤ) ^ (L.D + 1) ∣ ∑ i ∈ range (L.D + 1),
      ((poly1 L.w0 e).coeff i + 2 ^ (w - 1) - r i) * (2 ^ L.W) ^ i := by
    have a0 := land_cong (Nat.add (num1 L (Nat.shiftLeft 1 (Nat.mul L.W (Nat.succ L.D)))
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul L.W (Nat.succ L.D))) 1) e) (Nat.mul (Nat.pow 2 (Nat.sub w 1)) (ones L.W L.D))) (L.W * (L.D + 1))
    rw [pow_mul] at a0
    have a1 := r2.symm.trans a0
    unfold Cong at hc
    rw [pow_mul] at hc
    have a2 : (((Nat.add (num1 L (Nat.shiftLeft 1 (Nat.mul L.W (Nat.succ L.D)))
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul L.W (Nat.succ L.D))) 1) e) (Nat.mul (Nat.pow 2 (Nat.sub w 1)) (ones L.W L.D)) : ℕ)) : ℤ) ≡
        (poly1 L.w0 e).eval (2 ^ L.W) + 2 ^ (w - 1) * ∑ i ∈ range (L.D + 1), (2 ^ L.W) ^ i [ZMOD (2 ^ L.W) ^ (L.D + 1)] := by
      have e1 : ((Nat.mul (Nat.pow 2 (Nat.sub w 1)) (ones L.W L.D) : ℕ) : ℤ) = 2 ^ (w - 1) * ∑ i ∈ range (L.D + 1), (2 ^ L.W) ^ i := by
        rw [← ones_eq]
        show ((2 ^ (w - 1) * ones L.W L.D : ℕ) : ℤ) = _
        push_cast; rfl
      refine (Eq.trans (Int.natCast_add _ _) (congrArg _ e1)) ▸ hc.add_right _
    have a3 := (a1.trans a2).dvd
    rw [hev, mul_sum, ← sum_add_distrib, ← sum_sub_distrib] at a3
    refine a3.trans (dvd_of_eq (sum_congr rfl fun i _ => by ring))
  have hw : (2 : ℤ) ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by rw [← two_mul, ← pow_succ']; congr 1; omega
  have hdig : ∀ i < L.D + 1, |(poly1 L.w0 e).coeff i| ≤ 2 ^ (w - 1) := by
    have hbd : ∀ i, |(poly1 L.w0 e).coeff i + 2 ^ (w - 1) - r i| < 2 ^ L.W := by
      intro i
      have b1 := abs_le.mp ((g1 i).trans (by exact_mod_cast hG i : (G.coeff i : ℤ) ≤ (bd1 L.w0 e).1))
      have b2 : ((r i : ℕ) : ℤ) < 2 ^ w := by exact_mod_cast r1 i
      have b3 : (((bd1 L.w0 e).1 : ℕ) : ℤ) + 2 ^ w < 2 ^ L.W := by exact_mod_cast h5
      have b4 : (0 : ℤ) ≤ r i := Int.natCast_nonneg _
      have b5 : (0 : ℤ) < 2 ^ (w - 1) := by positivity
      rw [abs_lt]; constructor <;> linarith [b1.1, b1.2]
    have := kron1 (by positivity : (0 : ℤ) < 2 ^ L.W) _ _ hbd key
    intro i hi
    have h7 := this i hi
    have b2 : ((r i : ℕ) : ℤ) < 2 ^ w := by exact_mod_cast r1 i
    have b4 : (0 : ℤ) ≤ r i := Int.natCast_nonneg _
    rw [abs_le]; constructor <;> linarith
  have hv : val1 L.w0 t e = ∑ i ∈ range (L.D + 1), ((poly1 L.w0 e).coeff i : ℝ) * t ^ i := by
    unfold val1 ev1
    rw [coe_eval₂RingHom, eval₂_eq_sum_range' _ (n := L.D + 1)]
    · rfl
    · exact Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => hz i hi)
  rw [hv]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (2 : ℝ) ^ (w - 1)) fun i hi => ?_).trans ?_)
  · rw [abs_mul, abs_pow]
    have h7 : |((poly1 L.w0 e).coeff i : ℝ)| ≤ 2 ^ (w - 1) := by exact_mod_cast hdig i (mem_range.mp hi)
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ht)).trans h7
  · rw [sum_const, card_range, nsmul_eq_mul]; push_cast; exact le_rfl

end Ex
end P24.Term
