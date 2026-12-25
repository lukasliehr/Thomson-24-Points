import P24.RefStarSum
import P24.RefGram
import Mathlib.Algebra.Order.Chebyshev

/-! The sum of the star polynomials over the 24 points, as sums over monomials that are invariant under the rotations, and
the sum of squares given by the Gram matrix. -/

namespace P24.Ref
open Finset
noncomputable section

abbrev I := Fin 24 × Fin 3

section
variable (c : Fin 24 → Fin 3 → ℝ)
/-- The coordinates seen from the point `σ`. -/
def tr (σ : Fin 24) (v : I) : ℝ := c (mul σ v.1) v.2
def N2 (k : Fin 24) (a d : Fin 3) : ℝ := ∑ σ, c σ a * c (mul σ k) d
def M3 (x : Fin 3 × I × I) : ℝ := ∑ σ, c σ x.1 * (tr c σ x.2.1 * tr c σ x.2.2)
def M4 (x : (Fin 3 × Fin 3) × I × I) : ℝ := ∑ σ, c σ x.1.1 * c σ x.1.2 * (tr c σ x.2.1 * tr c σ x.2.2)
def ms : ℝ := ∑ σ, dot (c σ) (c σ)

/-! ## Invariance -/

theorem sum_right (h : Fin 24) (f : Fin 24 → ℝ) : ∑ σ, f (mul σ h) = ∑ σ, f σ := Equiv.sum_comp (rperm h) f
theorem sum_left (g : Fin 24) (f : Fin 24 → ℝ) : ∑ k, f (mul g k) = ∑ k, f k := Equiv.sum_comp (lperm g) f

theorem cancel_right (σ g : Fin 24) : mul (mul σ (inv g)) g = σ := by rw [mul_assoc', inv_mul', mul_one']

/-- `f (σ g⁻¹)` summed over `σ` with `τ = σ g⁻¹`. -/
theorem N2_inv (k : Fin 24) (a d : Fin 3) : N2 c (inv k) d a = N2 c k a d := by
  rw [N2, ← sum_right k]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_assoc', mul_inv', mul_one', mul_comm]

def s3 : Equiv.Perm (Fin 3 × I × I) :=
  ⟨fun x => (x.1, x.2.2, x.2.1), fun x => (x.1, x.2.2, x.2.1), fun _ => rfl, fun _ => rfl⟩
/-- `(a; (g, b), (h, c)) ↦ (b; (g⁻¹ h, c), (g⁻¹, a))`. -/
def r3 : Equiv.Perm (Fin 3 × I × I) :=
  ⟨fun x => (x.2.1.2, (mul (inv x.2.1.1) x.2.2.1, x.2.2.2), (inv x.2.1.1, x.1)),
   fun x => (x.2.2.2, (inv x.2.2.1, x.1), (mul (inv x.2.2.1) x.2.1.1, x.2.1.2)),
   fun x => by
    obtain ⟨a, ⟨g, b⟩, h, c⟩ := x
    simp only [inv_inv', ← mul_assoc', mul_inv', one_mul'],
   fun x => by
    obtain ⟨a, ⟨g, b⟩, h, c⟩ := x
    simp only [inv_inv', ← mul_assoc', mul_inv', one_mul']⟩

theorem M3_s (x : Fin 3 × I × I) : M3 c (s3 x) = M3 c x :=
  sum_congr rfl fun σ _ => by simp only [s3, Equiv.coe_fn_mk]; ring

theorem M3_r (x : Fin 3 × I × I) : M3 c (r3 x) = M3 c x := by
  obtain ⟨a, ⟨g, b⟩, h, d⟩ := x
  rw [M3, ← sum_right g]
  refine sum_congr rfl fun σ _ => ?_
  simp only [r3, Equiv.coe_fn_mk, tr]
  rw [← mul_assoc', mul_assoc' σ g (inv g), mul_inv', mul_one']
  ring

def sA : Equiv.Perm ((Fin 3 × Fin 3) × I × I) :=
  ⟨fun x => ((x.1.2, x.1.1), x.2), fun x => ((x.1.2, x.1.1), x.2), fun _ => rfl, fun _ => rfl⟩
def sV : Equiv.Perm ((Fin 3 × Fin 3) × I × I) :=
  ⟨fun x => (x.1, x.2.2, x.2.1), fun x => (x.1, x.2.2, x.2.1), fun _ => rfl, fun _ => rfl⟩
/-- `(a, p; (h, b), (h, c)) ↦ (b, c; (h⁻¹, a), (h⁻¹, p))`, and the identity if the two sites are different. -/
def rotF (x : (Fin 3 × Fin 3) × I × I) : (Fin 3 × Fin 3) × I × I :=
  if x.2.1.1 = x.2.2.1 then ((x.2.1.2, x.2.2.2), (inv x.2.1.1, x.1.1), (inv x.2.1.1, x.1.2)) else x
theorem rotF_inv : Function.Involutive rotF := by
  rintro ⟨⟨a, p⟩, ⟨g, b⟩, h, c⟩
  by_cases e : g = h
  · subst e; simp [rotF, inv_inv']
  · simp [rotF, e]
def sR4 : Equiv.Perm ((Fin 3 × Fin 3) × I × I) := rotF_inv.toPerm

theorem M4_A (x : (Fin 3 × Fin 3) × I × I) : M4 c (sA x) = M4 c x :=
  sum_congr rfl fun σ _ => by simp only [sA, Equiv.coe_fn_mk]; ring
theorem M4_V (x : (Fin 3 × Fin 3) × I × I) : M4 c (sV x) = M4 c x :=
  sum_congr rfl fun σ _ => by simp only [sV, Equiv.coe_fn_mk]; ring
theorem M4_R (x : (Fin 3 × Fin 3) × I × I) : M4 c (sR4 x) = M4 c x := by
  obtain ⟨⟨a, p⟩, ⟨g, b⟩, h, d⟩ := x
  show M4 c (rotF ((a, p), (g, b), h, d)) = _
  by_cases e : g = h
  · subst e
    rw [M4, ← sum_right g]
    refine sum_congr rfl fun σ _ => ?_
    simp only [rotF, if_true, tr]
    rw [mul_assoc' σ g (inv g), mul_inv', mul_one']
    ring
  · simp only [rotF, e, if_false]

theorem avg {ι : Type} [Fintype ι] (π : Equiv.Perm ι) (E M : ι → ℝ) (h : ∀ x, M (π x) = M x) :
    ∑ x, E (π x) * M x = ∑ x, E x * M x := by
  rw [← Equiv.sum_comp π fun x => E x * M x]
  exact sum_congr rfl fun x _ => by rw [h]

theorem resid {ι : Type} [Fintype ι] (E M : ι → ℝ) (δ : ℝ) (h : ∀ x, |E x| ≤ δ) :
    |∑ x, E x * M x| ≤ δ * ∑ x, |M x| := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)

/-! ## Sizes of the monomials -/

def L1 : ℝ := ∑ σ, ∑ a, |c σ a|

theorem tr_abs (σ : Fin 24) : ∑ v : I, |tr c σ v| = L1 c := by
  rw [Fintype.sum_prod_type]
  exact sum_left σ fun g => ∑ a, |c g a|

theorem N2_abs : ∑ x : Fin 24 × Fin 3 × Fin 3, |N2 c x.1 x.2.1 x.2.2| ≤ L1 c ^ 2 := by
  have h (x : Fin 24 × Fin 3 × Fin 3) : |N2 c x.1 x.2.1 x.2.2| ≤ ∑ σ, |c σ x.2.1| * |tr c σ (x.1, x.2.2)| := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
    rw [abs_mul]; rfl
  refine (sum_le_sum fun x _ => h x).trans (le_of_eq ?_)
  rw [sum_comm, sq]
  nth_rewrite 1 [L1]
  rw [sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [← tr_abs c σ, sum_mul_sum]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]

theorem M3_abs : ∑ x, |M3 c x| ≤ L1 c * L1 c ^ 2 := by
  have h (x : Fin 3 × I × I) : |M3 c x| ≤ ∑ σ, |c σ x.1| * (|tr c σ x.2.1| * |tr c σ x.2.2|) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
    rw [abs_mul, abs_mul]
  refine (sum_le_sum fun x _ => h x).trans (le_of_eq ?_)
  rw [sum_comm]
  nth_rewrite 1 [L1]
  rw [sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [sq, ← tr_abs c σ, sum_mul_sum, Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun v _ => by rw [mul_sum]

theorem row_sq (σ : Fin 24) : (∑ a, |c σ a|) ^ 2 ≤ 3 * dot (c σ) (c σ) := by
  simp only [Fin.sum_univ_three, dot]
  have h0 := sq_abs (c σ 0); have h1 := sq_abs (c σ 1); have h2 := sq_abs (c σ 2)
  nlinarith [sq_nonneg (|c σ 0| - |c σ 1|), sq_nonneg (|c σ 0| - |c σ 2|), sq_nonneg (|c σ 1| - |c σ 2|)]

theorem M4_abs : ∑ x, |M4 c x| ≤ 3 * ms c * L1 c ^ 2 := by
  have h (x : (Fin 3 × Fin 3) × I × I) : |M4 c x| ≤ ∑ σ, |c σ x.1.1| * |c σ x.1.2| * (|tr c σ x.2.1| * |tr c σ x.2.2|) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
    rw [abs_mul, abs_mul, abs_mul]
  refine (sum_le_sum fun x _ => h x).trans ?_
  rw [sum_comm, ms, mul_sum, sum_mul]
  refine sum_le_sum fun σ _ => ?_
  have e : ∑ x : (Fin 3 × Fin 3) × I × I, |c σ x.1.1| * |c σ x.1.2| * (|tr c σ x.2.1| * |tr c σ x.2.2|) =
      (∑ a, |c σ a|) ^ 2 * L1 c ^ 2 := by
    rw [sq (∑ a, |c σ a|), sq (L1 c), ← tr_abs c σ, sum_mul_sum, sum_mul_sum, ← Fintype.sum_prod_type',
      ← Fintype.sum_prod_type', Fintype.sum_prod_type, sum_mul_sum]
  rw [e]
  exact mul_le_mul_of_nonneg_right (row_sq c σ) (sq_nonneg _)

theorem L1_sq : L1 c ^ 2 ≤ 72 * ms c := by
  have h : L1 c ^ 2 ≤ 24 * ∑ σ, (∑ a, |c σ a|) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 24))) (f := fun σ => ∑ a, |c σ a|)
    simpa [L1] using this
  have k : ∑ σ, (∑ a, |c σ a|) ^ 2 ≤ 3 * ms c := by
    rw [ms, mul_sum]; exact sum_le_sum fun σ _ => row_sq c σ
  linarith

theorem L1_nonneg : 0 ≤ L1 c := sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-! ## The quadratic form of a kernel that depends on `g⁻¹ h` -/

theorem quad_inv (T : Fin 24 → Fin 3 → Fin 3 → ℝ) (σ : Fin 24) :
    ∑ v : I, ∑ w : I, T (mul (inv v.1) w.1) v.2 w.2 * (tr c σ v * tr c σ w) = ∑ k, ∑ a, ∑ d, T k a d * N2 c k a d := by
  have r (g : Fin 24) (a : Fin 3) : ∑ w : I, T (mul (inv g) w.1) a w.2 * (tr c σ (g, a) * tr c σ w) =
      ∑ k, ∑ d, T k a d * (c (mul σ g) a * c (mul (mul σ g) k) d) := by
    rw [Fintype.sum_prod_type, ← sum_left g]
    refine sum_congr rfl fun k _ => sum_congr rfl fun d _ => ?_
    simp only [tr]
    rw [← mul_assoc', inv_mul', one_mul', ← mul_assoc']
  rw [Fintype.sum_prod_type]
  simp only [r]
  rw [sum_left σ fun g => ∑ a, ∑ k, ∑ d, T k a d * (c g a * c (mul g k) d)]
  simp only [N2, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]

theorem quad_gram (G : I → I → ℝ) : ∑ v : I, ∑ w : I, G v w * ∑ σ, tr c σ v * tr c σ w =
    ∑ k, ∑ a, ∑ d, (∑ g, G (g, a) (mul g k, d)) * N2 c k a d := by
  have r (g : Fin 24) (a : Fin 3) : ∑ w : I, G (g, a) w * ∑ σ, tr c σ (g, a) * tr c σ w =
      ∑ k, ∑ d, G (g, a) (mul g k, d) * N2 c k a d := by
    rw [Fintype.sum_prod_type, ← sum_left g]
    refine sum_congr rfl fun k _ => sum_congr rfl fun d _ => ?_
    congr 1
    rw [N2, ← sum_right g fun σ => c σ a * c (mul σ k) d]
    exact sum_congr rfl fun σ _ => by simp only [tr]; rw [mul_assoc']
  rw [Fintype.sum_prod_type]
  simp only [r, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]

/-! ## The sum of squares -/

def LLs : ℝ := ∑ k, ∑ a, ∑ d, (∑ g, Gz (iv g a) (iv (mul g k) d)) * N2 c k a d
def CUs : ℝ := ∑ x : Fin 3 × I × I, Gz (iv x.2.1.1 x.2.1.2) (iq x.1 x.2.2.1 x.2.2.2) * M3 c x
def QQs : ℝ := ∑ x : (Fin 3 × Fin 3) × I × I, Gz (iq x.1.1 x.2.1.1 x.2.1.2) (iq x.1.2 x.2.2.1 x.2.2.2) * M4 c x

theorem LLs_eq : LLs c = ∑ σ, ∑ v : I, ∑ w : I, Gz (iv v.1 v.2) (iv w.1 w.2) * (tr c σ v * tr c σ w) := by
  have q := quad_gram c fun v w => Gz (iv v.1 v.2) (iv w.1 w.2)
  rw [LLs, ← q, sum_comm (s := (univ : Finset (Fin 24)))]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun w _ => mul_sum _ _ _

theorem LLs_nonneg : 0 ≤ LLs c := by
  rw [LLs_eq]
  exact sum_nonneg fun σ _ => Gz_form (fun v : I => iv v.1 v.2) (tr c σ)

theorem sos : 0 ≤ LLs c / 16 + CUs c + 4 * QQs c := by
  let e : I ⊕ (Fin 3 × I) → Fin 288 := Sum.elim (fun v => iv v.1 v.2) fun q => iq q.1 q.2.1 q.2.2
  let y (σ : Fin 24) : I ⊕ (Fin 3 × I) → ℝ := Sum.elim (fun v => tr c σ v / 4) fun q => 2 * (c σ q.1 * tr c σ q.2)
  have h : 0 ≤ ∑ σ, ∑ p, ∑ q, Gz (e p) (e q) * (y σ p * y σ q) := sum_nonneg fun σ _ => Gz_form e (y σ)
  have l : ∑ σ, ∑ v : I, ∑ w : I, Gz (iv v.1 v.2) (iv w.1 w.2) * (tr c σ v / 4 * (tr c σ w / 4)) = LLs c / 16 := by
    rw [LLs_eq, sum_div]
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun w _ => by ring
  have u : ∑ σ, ∑ v : I, ∑ q : Fin 3 × I, Gz (iv v.1 v.2) (iq q.1 q.2.1 q.2.2) * (tr c σ v / 4 * (2 * (c σ q.1 * tr c σ q.2))) =
      CUs c / 2 := by
    rw [CUs, sum_div, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type (α₁ := I) (α₂ := I), Fintype.sum_prod_type (α₁ := Fin 3) (α₂ := I)]
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin 3)))]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [M3, mul_sum, sum_div]
    exact sum_congr rfl fun σ _ => by ring
  have w : ∑ σ, ∑ q : Fin 3 × I, ∑ v : I, Gz (iq q.1 q.2.1 q.2.2) (iv v.1 v.2) * (2 * (c σ q.1 * tr c σ q.2) * (tr c σ v / 4)) =
      CUs c / 2 := by
    rw [← u]
    refine sum_congr rfl fun σ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun q _ => by rw [Gz_symm]; ring
  have t : ∑ σ, ∑ p : Fin 3 × I, ∑ q : Fin 3 × I, Gz (iq p.1 p.2.1 p.2.2) (iq q.1 q.2.1 q.2.2) *
      (2 * (c σ p.1 * tr c σ p.2) * (2 * (c σ q.1 * tr c σ q.2))) = 4 * QQs c := by
    rw [QQs, mul_sum]
    simp only [Fintype.sum_prod_type (α₁ := Fin 3 × Fin 3), Fintype.sum_prod_type (α₁ := I) (α₂ := I),
      Fintype.sum_prod_type (α₁ := Fin 3)]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin 3)))]
    refine sum_congr rfl fun v _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [M4, mul_sum, mul_sum]
    exact sum_congr rfl fun σ _ => by ring
  have s : ∑ σ, ∑ p, ∑ q, Gz (e p) (e q) * (y σ p * y σ q) = LLs c / 16 + CUs c + 4 * QQs c := by
    simp only [Fintype.sum_sum_type, e, y, Sum.elim_inl, Sum.elim_inr, sum_add_distrib]
    rw [l, u, w, t]; ring
  rwa [s] at h
end

/-! ## The sum of the stars -/

section
variable (b0 c0 : ℝ) (c : Fin 24 → Fin 3 → ℝ)

def t3f (x : Fin 3 × I × I) : ℝ := if x.2.1.1 = 0 then T3r b0 c0 x.2.2.1 x.1 x.2.1.2 x.2.2.2 else 0
def t4f (x : (Fin 3 × Fin 3) × I × I) : ℝ :=
  if x.2.1.1 = 0 then T4r b0 c0 x.2.2.1 x.1.1 x.1.2 x.2.1.2 x.2.2.2
  else if x.2.1.1 = x.2.2.1 then T5r b0 c0 x.2.2.1 x.1.1 x.1.2 x.2.1.2 x.2.2.2 else 0
def B2 : ℝ := ∑ k, ∑ a, ∑ d, T2r b0 c0 k a d * N2 c k a d

theorem t4f_eq (x : (Fin 3 × Fin 3) × I × I) : t4f b0 c0 x =
    (if x.2.1.1 = 0 then T4r b0 c0 x.2.2.1 x.1.1 x.1.2 x.2.1.2 x.2.2.2 else 0) +
      (if x.2.1.1 = x.2.2.1 then T5r b0 c0 x.2.2.1 x.1.1 x.1.2 x.2.1.2 x.2.2.2 else 0) := by
  unfold t4f
  by_cases h : x.2.1.1 = 0
  · by_cases k : x.2.1.1 = x.2.2.1
    · have z : T5r b0 c0 0 = fun _ _ _ _ => 0 := rfl
      rw [if_pos h, if_pos h, if_pos k, ← k, h, z, add_zero]
    · rw [if_pos h, if_pos h, if_neg k, add_zero]
  · rw [if_neg h, if_neg h, zero_add]

theorem star_sum : ∑ σ, star b0 c0 (fun k => c (mul σ k)) =
    B2 b0 c0 c + ∑ x, t3f b0 c0 x * M3 c x + ∑ x, t4f b0 c0 x * M4 c x := by
  have h2 : ∑ σ, ∑ k, con2 (T2r b0 c0 k) (c σ) (c (mul σ k)) = B2 b0 c0 c := by
    simp only [con2, B2, N2, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
  have h3 : ∑ σ, ∑ k, con3 (T3r b0 c0 k) (c σ) (c (mul σ k)) = ∑ x, t3f b0 c0 x * M3 c x := by
    simp only [M3, mul_sum]
    rw [sum_comm (s := (univ : Finset (Fin 3 × I × I)))]
    refine sum_congr rfl fun σ _ => ?_
    simp only [Fintype.sum_prod_type, t3f, ite_mul, zero_mul]
    have z (a : Fin 3) : ∑ g : Fin 24, ∑ d : Fin 3, ∑ k : Fin 24, ∑ e : Fin 3,
        (if g = 0 then T3r b0 c0 k a d e * (c σ a * (tr c σ (g, d) * tr c σ (k, e))) else 0) =
        ∑ d : Fin 3, ∑ k : Fin 24, ∑ e : Fin 3, T3r b0 c0 k a d e * (c σ a * (c σ d * c (mul σ k) e)) := by
      rw [sum_eq_single 0]
      · simp only [if_true, tr, mul_one']
      · intro g _ hg; simp [hg]
      · intro n; exact absurd (mem_univ _) n
    simp only [z, con3]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun d _ => sum_congr rfl fun k _ => sum_congr rfl fun e _ => by ring
  have h4 : ∑ σ, ∑ k, con4 (T4r b0 c0 k) (c σ) (c σ) (c (mul σ k)) + ∑ σ, ∑ k, con4 (T5r b0 c0 k) (c σ) (c (mul σ k)) (c (mul σ k)) =
      ∑ x, t4f b0 c0 x * M4 c x := by
    simp only [t4f_eq, add_mul, sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ ?_
    · simp only [M4, mul_sum]
      rw [sum_comm (s := (univ : Finset ((Fin 3 × Fin 3) × I × I)))]
      refine sum_congr rfl fun σ _ => ?_
      simp only [Fintype.sum_prod_type, ite_mul, zero_mul]
      have z (a f : Fin 3) : ∑ g : Fin 24, ∑ d : Fin 3, ∑ k : Fin 24, ∑ e : Fin 3,
          (if g = 0 then T4r b0 c0 k a f d e * (c σ a * c σ f * (tr c σ (g, d) * tr c σ (k, e))) else 0) =
          ∑ d : Fin 3, ∑ k : Fin 24, ∑ e : Fin 3, T4r b0 c0 k a f d e * (c σ a * c σ f * (c σ d * c (mul σ k) e)) := by
        rw [sum_eq_single 0]
        · simp only [if_true, tr, mul_one']
        · intro g _ hg; simp [hg]
        · intro n; exact absurd (mem_univ _) n
      simp only [z, con4]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun f _ => ?_
      rw [sum_comm]
    · simp only [M4, mul_sum]
      rw [sum_comm (s := (univ : Finset ((Fin 3 × Fin 3) × I × I)))]
      refine sum_congr rfl fun σ _ => ?_
      simp only [Fintype.sum_prod_type, ite_mul, zero_mul]
      have z (a f : Fin 3) (g : Fin 24) (d : Fin 3) : ∑ k : Fin 24, ∑ e : Fin 3,
          (if g = k then T5r b0 c0 k a f d e * (c σ a * c σ f * (tr c σ (g, d) * tr c σ (k, e))) else 0) =
          ∑ e : Fin 3, T5r b0 c0 g a f d e * (c σ a * c σ f * (c (mul σ g) d * c (mul σ g) e)) := by
        rw [sum_eq_single g]
        · simp only [if_true, tr]
        · intro k _ hk; simp [hk.symm]
        · intro n; exact absurd (mem_univ _) n
      simp only [z, con4]
      rw [sum_comm]
      refine sum_congr rfl fun a _ => ?_
      rw [sum_comm]
  rw [← h2, ← h3, ← h4]
  simp only [star, mul_one', sum_add_distrib]
  ring
end

end
end P24.Ref
