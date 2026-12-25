import CAP.Wsos.Weights
import CAP.Wsos.Layout

/-! # Polynomial expressions with sums of squares

An expression in at most three variables is evaluated at one point of the form `(2 ^ W, 2 ^ (W k1), 2 ^ (W k2))`
modulo `2 ^ M` (`CAP.Wsos.Rep`).  The node `sq d r col` is the sum of the squares of `r` integer polynomials of degree at
most `d`; the polynomials are the masked numbers `col i`.  `Ex.check` tests that all coefficients of an expression are
smaller than `2 ^ (w - 1)`; hence the value on the cube is bounded (`Ex.check_sound`). -/

namespace P24.Term
open CAP CAP.Wsos MvPolynomial Finset

inductive Ex where
  | n (c : ℕ)
  | x | y | z
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | sq (d r : ℕ) (col : ℕ → ℕ)

/-- the layout: width of a slot, strides, number of slots, degree, width of an entry of a column -/
structure Lay where
  W : ℕ
  k1 : ℕ
  k2 : ℕ
  slots : ℕ
  D : ℕ
  w0 : ℕ

def Lay.P (L : Lay) (w : ℕ) : Params := ⟨L.W, L.k1, L.k2, L.slots, L.D, 0, 0, 0, 0, 0, 0, w, 0, 0, 0⟩

namespace Ex

/-- the number of `∑ a + b + c ≤ d, x ^ a y ^ b z ^ c` -/
def mono (L : Lay) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1, 1, 1)
  | d + 1 => match mono L d with
    | (m1, m2, m3) =>
      let a := Nat.succ (Nat.shiftLeft m1 L.W)
      let b := Nat.add a (Nat.shiftLeft m2 (Nat.mul L.W L.k1))
      (a, b, Nat.add b (Nat.shiftLeft m3 (Nat.mul L.W L.k2)))

noncomputable def num (L : Lay) (pM mM : ℕ) (ms : ℕ → ℕ) : Ex → ℕ
  | n c => c
  | x => Nat.shiftLeft 1 L.W
  | y => Nat.shiftLeft 1 (Nat.mul L.W L.k1)
  | z => Nat.shiftLeft 1 (Nat.mul L.W L.k2)
  | add a b => Nat.add (num L pM mM ms a) (num L pM mM ms b)
  | sub a b => Nat.land (subM pM mM (num L pM mM ms a) (num L pM mM ms b)) mM
  | mul a b => mulM mM (num L pM mM ms a) (num L pM mM ms b)
  | sq d r col => sqSum (Nat.mul (mask L.w0) (ms d)) (Nat.mul (Nat.pow 2 (Nat.sub L.w0 1)) (ms d)) col r

/-- bound for the sum of the absolute values of the coefficients, and for the degree -/
def bd (L : Lay) : Ex → ℕ × ℕ
  | n c => (c, 0)
  | x => (1, 1)
  | y => (1, 1)
  | z => (1, 1)
  | add a b => (Nat.add (bd L a).1 (bd L b).1, max (bd L a).2 (bd L b).2)
  | sub a b => (Nat.add (bd L a).1 (bd L b).1, max (bd L a).2 (bd L b).2)
  | mul a b => (Nat.mul (bd L a).1 (bd L b).1, Nat.add (bd L a).2 (bd L b).2)
  | sq d r _ => (Nat.mul r (Nat.pow (Nat.mul (nmon d) (Nat.pow 2 (Nat.sub L.w0 1))) 2), Nat.add d d)

/-- every node of squares has an allowed degree -/
def ok (L : Lay) : Ex → Bool
  | add a b => ok L a && ok L b
  | sub a b => ok L a && ok L b
  | mul a b => ok L a && ok L b
  | sq d _ _ => Nat.ble d L.D
  | _ => true

end Ex

def Lay.ok (L : Lay) (w : ℕ) : Bool :=
  Nat.ble 1 L.k1 && Nat.ble L.k1 L.k2 && Nat.blt (L.k2 * L.D) L.slots && Nat.ble 1 L.w0 && Nat.ble L.w0 L.W &&
    Nat.ble 1 w && Nat.ble w L.W

/-! ## Meaning -/

structure Lay.Good (L : Lay) (w : ℕ) : Prop where
  inj : LayoutInj L.D L.k1 L.k2
  k1 : 1 ≤ L.k1
  k2 : L.k1 ≤ L.k2
  slots : L.k2 * L.D < L.slots
  w0 : 1 ≤ L.w0
  w0W : L.w0 ≤ L.W
  hw : 1 ≤ w
  hwW : w ≤ L.W

theorem Lay.good {L : Lay} {w : ℕ} (hi : LayoutInj L.D L.k1 L.k2) (h : L.ok w = true) : L.Good w := by
  simp only [Lay.ok, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨hi, h1, h2, h3, h4, h5, h6, h7⟩

/-- the polynomial of a sum of squares; it exists by `sqSum_exists` -/
def IsSq (L : Lay) (d r : ℕ) (col : ℕ → ℕ) (F : Poly) : Prop :=
  Bd F (r * ((nmon d * 2 ^ (L.w0 - 1)) * (nmon d * 2 ^ (L.w0 - 1)))) (d + d) ∧
    ((sqSum (mask L.w0 * monoN (L.P L.w0) d) (2 ^ (L.w0 - 1) * monoN (L.P L.w0) d) col r : ℕ) : ℤ) = ev (L.P L.w0) F ∧
    ∀ ρ : Poly →+* ℝ, 0 ≤ ρ F

open Classical in
noncomputable def sqPoly (L : Lay) (d r : ℕ) (col : ℕ → ℕ) : Poly :=
  if h : ∃ F, IsSq L d r col F then h.choose else 0

theorem sqPoly_spec {L : Lay} {w : ℕ} (hL : L.Good w) {d r : ℕ} (hd : d ≤ L.D) (col : ℕ → ℕ) :
    IsSq L d r col (sqPoly L d r col) := by
  have h : ∃ F, IsSq L d r col F :=
    sqSum_exists (L.P L.w0) hL.inj hL.k1 hL.k2 hL.slots hL.w0 hL.w0W hd col r
  unfold sqPoly
  rw [dif_pos h]
  exact h.choose_spec

theorem sqPoly_nonneg {L : Lay} (d r : ℕ) (col : ℕ → ℕ) (ρ : Poly →+* ℝ) : 0 ≤ ρ (sqPoly L d r col) := by
  unfold sqPoly
  split_ifs with h
  · exact h.choose_spec.2.2 ρ
  · simp

namespace Ex

noncomputable def poly (L : Lay) : Ex → Poly
  | n c => C (c : ℤ)
  | x => X 0
  | y => X 1
  | z => X 2
  | add a b => poly L a + poly L b
  | sub a b => poly L a - poly L b
  | mul a b => poly L a * poly L b
  | sq d r col => sqPoly L d r col

/-- the point `(a, b, c)` -/
noncomputable def pt (a b c : ℝ) : Poly →+* ℝ := eval₂Hom (Int.castRingHom ℝ) ![a, b, c]

/-- the value of an expression at a real point -/
noncomputable def val (L : Lay) (e : Ex) (a b c : ℝ) : ℝ := pt a b c (e.poly L)

section value
variable (L : Lay) (a b c : ℝ)
@[simp] theorem val_n (k : ℕ) : val L (n k) a b c = k := by simp [val, poly, pt]
@[simp] theorem val_x : val L x a b c = a := by simp [val, poly, pt]
@[simp] theorem val_y : val L y a b c = b := by simp [val, poly, pt]
@[simp] theorem val_z : val L z a b c = c := by simp [val, poly, pt]
@[simp] theorem val_add (e f : Ex) : val L (add e f) a b c = val L e a b c + val L f a b c := by simp [val, poly]
@[simp] theorem val_sub (e f : Ex) : val L (sub e f) a b c = val L e a b c - val L f a b c := by simp [val, poly]
@[simp] theorem val_mul (e f : Ex) : val L (mul e f) a b c = val L e a b c * val L f a b c := by simp [val, poly]
theorem val_sq (d r : ℕ) (col : ℕ → ℕ) : 0 ≤ val L (sq d r col) a b c := sqPoly_nonneg d r col _
end value

/-- An evaluation of the expressions: a homomorphism for which sums of squares are nonnegative. -/
structure IsVal (φ : Ex → ℝ) : Prop where
  n : ∀ k : ℕ, φ (n k) = k
  add : ∀ a b, φ (add a b) = φ a + φ b
  sub : ∀ a b, φ (sub a b) = φ a - φ b
  mul : ∀ a b, φ (mul a b) = φ a * φ b
  sq : ∀ d r c, 0 ≤ φ (sq d r c)

theorem isVal (L : Lay) (a b c : ℝ) : IsVal (fun e => val L e a b c) :=
  ⟨val_n L a b c, val_add L a b c, val_sub L a b c, val_mul L a b c, val_sq L a b c⟩

theorem mono_spec (L : Lay) : ∀ d, mono L d = (h1 (2 ^ L.W) d, h2 (2 ^ L.W) (2 ^ (L.W * L.k1)) d,
    h3 (2 ^ L.W) (2 ^ (L.W * L.k1)) (2 ^ (L.W * L.k2)) d)
  | 0 => by rw [h1_zero, h2_zero, h3_zero]; rfl
  | d + 1 => by
    have ih := mono_spec L d
    have e1 : Nat.succ (Nat.shiftLeft (h1 (2 ^ L.W) d) L.W) = h1 (2 ^ L.W) (d + 1) := by
      show (h1 (2 ^ L.W) d) <<< L.W + 1 = _
      rw [Nat.shiftLeft_eq, h1_succ]; ring
    have e2 : Nat.add (h1 (2 ^ L.W) (d + 1)) (Nat.shiftLeft (h2 (2 ^ L.W) (2 ^ (L.W * L.k1)) d) (L.W * L.k1))
        = h2 (2 ^ L.W) (2 ^ (L.W * L.k1)) (d + 1) := by
      show _ + (h2 (2 ^ L.W) (2 ^ (L.W * L.k1)) d) <<< (L.W * L.k1) = _
      rw [Nat.shiftLeft_eq, h2_succ]; ring
    have e3 : Nat.add (h2 (2 ^ L.W) (2 ^ (L.W * L.k1)) (d + 1))
        (Nat.shiftLeft (h3 (2 ^ L.W) (2 ^ (L.W * L.k1)) (2 ^ (L.W * L.k2)) d) (L.W * L.k2))
        = h3 (2 ^ L.W) (2 ^ (L.W * L.k1)) (2 ^ (L.W * L.k2)) (d + 1) := by
      show _ + (h3 (2 ^ L.W) (2 ^ (L.W * L.k1)) (2 ^ (L.W * L.k2)) d) <<< (L.W * L.k2) = _
      rw [Nat.shiftLeft_eq, h3_succ]; ring
    unfold mono
    rw [ih]
    change (Nat.succ (Nat.shiftLeft (h1 (2 ^ L.W) d) L.W), Nat.add (Nat.succ (Nat.shiftLeft (h1 (2 ^ L.W) d) L.W))
      (Nat.shiftLeft (h2 (2 ^ L.W) (2 ^ (L.W * L.k1)) d) (L.W * L.k1)), Nat.add (Nat.add (Nat.succ (Nat.shiftLeft (h1 (2 ^ L.W) d) L.W))
      (Nat.shiftLeft (h2 (2 ^ L.W) (2 ^ (L.W * L.k1)) d) (L.W * L.k1)))
        (Nat.shiftLeft (h3 (2 ^ L.W) (2 ^ (L.W * L.k1)) (2 ^ (L.W * L.k2)) d) (L.W * L.k2))) = _
    rw [e1, e2, e3]

theorem mono_eq (L : Lay) (w d : ℕ) : (mono L d).2.2 = monoN (L.P w) d := by rw [mono_spec]; rfl

theorem spec {L : Lay} {w pM mM : ℕ} (hL : L.Good w) (hM : Mod (L.P w) pM mM) {ms : ℕ → ℕ}
    (hms : ∀ d, d ≤ L.D → ms d = monoN (L.P w) d) :
    ∀ e : Ex, ok L e = true → Sem (L.P w) (num L pM mM ms e) (poly L e) (bd L e).1 (bd L e).2
  | n c, _ => ⟨Rep.natCast c, Bd.natCast c⟩
  | x, _ => ⟨rep_X0 (L.P w), Bd.X 0⟩
  | y, _ => ⟨rep_X1 (L.P w), Bd.X 1⟩
  | z, _ => ⟨rep_X2 (L.P w), Bd.X 2⟩
  | add a b, h => by
    have h' := Bool.and_eq_true_iff.mp h
    obtain ⟨r1, b1⟩ := spec hL hM hms a h'.1
    obtain ⟨r2, b2⟩ := spec hL hM hms b h'.2
    exact ⟨r1.add r2, (b1.mono le_rfl (le_max_left _ _)).add (b2.mono le_rfl (le_max_right _ _))⟩
  | sub a b, h => by
    have h' := Bool.and_eq_true_iff.mp h
    obtain ⟨r1, b1⟩ := spec hL hM hms a h'.1
    obtain ⟨r2, b2⟩ := spec hL hM hms b h'.2
    exact ⟨(r1.subM hM r2).land hM, (b1.mono le_rfl (le_max_left _ _)).sub (b2.mono le_rfl (le_max_right _ _))⟩
  | mul a b, h => by
    have h' := Bool.and_eq_true_iff.mp h
    obtain ⟨r1, b1⟩ := spec hL hM hms a h'.1
    obtain ⟨r2, b2⟩ := spec hL hM hms b h'.2
    exact ⟨r1.mulM hM r2, b1.mul b2⟩
  | sq d r col, h => by
    have hd : d ≤ L.D := Nat.le_of_ble_eq_true h
    obtain ⟨hb, he, -⟩ := sqPoly_spec hL hd (r := r) col
    refine ⟨?_, ?_⟩
    · have : num L pM mM ms (sq d r col) =
          sqSum (mask L.w0 * monoN (L.P L.w0) d) (2 ^ (L.w0 - 1) * monoN (L.P L.w0) d) col r := by
        show sqSum (mask L.w0 * ms d) (2 ^ (L.w0 - 1) * ms d) col r = _
        rw [hms d hd]; rfl
      rw [this]
      exact Rep.of_eq (P := L.P w) he
    · refine hb.mono (le_of_eq ?_) le_rfl
      show _ = r * (nmon d * 2 ^ (L.w0 - 1)) ^ 2
      ring

/-- All coefficients of `e` are at most `2 ^ (w - 1)` in absolute value. -/
noncomputable def checkM (L : Lay) (w : ℕ) (e : Ex) (pM mM : ℕ) (ms : ℕ → ℕ) : Bool :=
  (fun m => (fun N => Nat.beq N (Nat.land N (Nat.mul (mask w) m)))
      (Nat.land (Nat.add (num L pM mM ms e) (Nat.mul (Nat.pow 2 (Nat.sub w 1)) m)) mM)) (ms L.D)

noncomputable def check (L : Lay) (w : ℕ) (e : Ex) : Bool :=
  L.ok w && ok L e && Nat.ble (bd L e).2 L.D &&
    Nat.blt (Nat.add (bd L e).1 (Nat.mul (nmon L.D) (Nat.pow 2 (Nat.sub w 1)))) (Nat.pow 2 (Nat.sub L.W 1)) &&
    checkM L w e (Nat.shiftLeft 1 (Nat.mul L.W L.slots)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul L.W L.slots)) 1)
      (fun d => (mono L d).2.2)

theorem Bd_abs {F : Poly} {B d : ℕ} (h : Bd F B d) {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |pt a b c F| ≤ B := by
  obtain ⟨G, h1, h2, -⟩ := h
  have hG : ((csum G : ℕ) : ℝ) = ∑ m ∈ G.support, ((coeff m G : ℕ) : ℝ) := by
    unfold csum
    rw [eval_eq']
    push_cast
    exact sum_congr rfl fun m _ => by simp
  have hF : pt a b c F = ∑ m ∈ G.support, ((coeff m F : ℤ) : ℝ) * ∏ i, (![a, b, c] i) ^ m i := by
    unfold pt
    rw [coe_eval₂Hom, eval₂_eq']
    refine sum_subset (fun m hm => h1.support_subset m hm) fun m _ hm => ?_
    simp [notMem_support_iff.mp hm]
  have hp : ∀ m : Fin 3 →₀ ℕ, |∏ i, (![a, b, c] i) ^ m i| ≤ 1 := fun m => by
    rw [abs_prod]
    refine prod_le_one (fun i _ => abs_nonneg _) fun i _ => ?_
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (by fin_cases i <;> assumption)
  calc |pt a b c F| ≤ ∑ m ∈ G.support, |((coeff m F : ℤ) : ℝ) * ∏ i, (![a, b, c] i) ^ m i| := by
        rw [hF]; exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ G.support, ((coeff m G : ℕ) : ℝ) := sum_le_sum fun m _ => by
        rw [abs_mul]
        have h3 : |((coeff m F : ℤ) : ℝ)| ≤ ((coeff m G : ℕ) : ℝ) := by exact_mod_cast h1 m
        exact (mul_le_of_le_one_right (abs_nonneg _) (hp m)).trans h3
    _ ≤ B := by rw [← hG]; exact_mod_cast h2

/-- **Soundness**: on the cube the value of the expression is at least `- nmon D * 2 ^ (w - 1)`. -/
theorem check_sound {L : Lay} {w : ℕ} {e : Ex} (hi : LayoutInj L.D L.k1 L.k2) (h : check L w e = true)
    {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |val L e a b c| ≤ (nmon L.D : ℝ) * 2 ^ (w - 1) := by
  obtain ⟨h0, h5⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h0, h4⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨h0, h3⟩ := Bool.and_eq_true_iff.mp h0
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h0
  have hL := Lay.good hi h1
  have hM : Mod (L.P w) _ _ := mod_of (L.P w)
  have hms : ∀ d, d ≤ L.D → (fun d => (mono L d).2.2) d = monoN (L.P w) d := fun d _ => mono_eq L w d
  obtain ⟨hr, hbd⟩ := spec hL hM hms e h2
  have hbd' := hbd.mono le_rfl (Nat.le_of_ble_eq_true h3)
  unfold checkM at h5
  have h6 := Nat.eq_of_beq_eq_true h5
  obtain ⟨ξ, hξ, hev⟩ := masked_exists (L.P w) hL.inj hL.k1 hL.k2 hL.slots hL.hw hL.hwW (le_refl L.D)
    (Nat.land (Nat.add (num L (Nat.shiftLeft 1 (Nat.mul L.W L.slots)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul L.W L.slots)) 1)
      (fun d => (mono L d).2.2) e) (Nat.mul (Nat.pow 2 (Nat.sub w 1)) ((mono L L.D).2.2)))
        (Nat.sub (Nat.shiftLeft 1 (Nat.mul L.W L.slots)) 1))
  have hb0 : Rep (L.P w) (Nat.mul (Nat.pow 2 (Nat.sub w 1)) ((mono L L.D).2.2)) (C (((2 ^ (w - 1) : ℕ) : ℤ)) * HP L.D) := by
    rw [mono_eq L w]
    refine Rep.smul (2 ^ (w - 1)) (Rep.of_eq (P := L.P w) (ev_HP (L.P w) L.D).symm)
  have hs := (hr.add hb0).land hM
  have key : ev (L.P w) (poly L e - ξ) ≡ 0 [ZMOD (2 : ℤ) ^ Mb (L.P w)] := by
    have e1 : ((2 ^ (w - 1) * monoN (L.P w) L.D : ℕ) : ℤ) = ev (L.P w) (C (((2 ^ (w - 1) : ℕ) : ℤ)) * HP L.D) := by
      rw [map_mul, ev_HP, Nat.cast_mul]
      congr 1
      exact (eval_C _).symm
    have e2 := hev
    rw [show (L.P w).w0 = w from rfl, e1] at e2
    have e3 : ((Nat.land (Nat.add (num L (Nat.shiftLeft 1 (Nat.mul L.W L.slots)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul L.W L.slots)) 1)
      (fun d => (mono L d).2.2) e) (Nat.mul (Nat.pow 2 (Nat.sub w 1)) ((mono L L.D).2.2)))
        (Nat.sub (Nat.shiftLeft 1 (Nat.mul L.W L.slots)) 1) : ℕ) : ℤ) = ev (L.P w) (ξ + C (((2 ^ (w - 1) : ℕ) : ℤ)) * HP L.D) := by
      rw [map_add, ← e2, sub_add_cancel]
      have h7 := h6
      rw [show (fun d => (mono L d).2.2) L.D = (mono L L.D).2.2 from rfl] at h7
      rw [← mono_eq L w]
      exact_mod_cast h7
    have e4 : ev (L.P w) (ξ + C (((2 ^ (w - 1) : ℕ) : ℤ)) * HP L.D) ≡
        ev (L.P w) (poly L e + C (((2 ^ (w - 1) : ℕ) : ℤ)) * HP L.D) [ZMOD (2 : ℤ) ^ Mb (L.P w)] := by
      have := hs
      unfold Rep at this
      rw [← e3]
      exact this
    rw [map_add, map_add] at e4
    have e5 := Int.ModEq.add_right_cancel' _ e4
    rw [map_sub]
    exact Int.modEq_iff_dvd.mpr (by simpa using (Int.modEq_iff_dvd.mp e5.symm))
  have hz : poly L e - ξ = 0 := by
    refine kron_zero (L.P w) hL.inj hL.k1 hL.k2 hL.slots (hL.hw.trans hL.hwW) (hbd'.sub hξ) ?_ key
    exact Nat.blt_eq.mp h4
  have hval : val L e a b c = pt a b c ξ := by
    unfold val
    rw [sub_eq_zero.mp hz]
  rw [hval]
  have := Bd_abs hξ ha hb hc
  refine this.trans (le_of_eq ?_)
  show ((nmon L.D * 2 ^ (w - 1) : ℕ) : ℝ) = _
  push_cast
  ring

end Ex
end P24.Term
