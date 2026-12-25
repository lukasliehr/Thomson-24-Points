import P24.TermUni
import P24.TermKer
import P24.TermGood
import P24.TermEnvDat

/-! # The approximations of the force

`env_ok`: on the interval of the product `t = 1 - s ^ 2 / 2` belonging to the label `a`, the polynomial `p` differs from `2 ^ 36 s⁻³` by at most `q`.
With `S = 2 ^ ms s = r x + c`, `|x| ≤ 1`, the numbers `s ^ 3 (q ∓ p) ± 2 ^ 36` are sums of squares with the weights `1 + x`, `1 - x`, up to an error
which is smaller than the constant `24 * 2 ^ (w - 1)`.  All numbers are in `TermEnvDat`. -/

noncomputable section
namespace P24.Term
open CAP CAP.Wsos Finset Ex

/-! ## The check for one label and one sign -/
namespace EnvC
/-- `m = 12`: products; `M`: `2 ^ M t` -/
structure In where
  /-- grid of the distance, width of the coefficients, coefficients, feature, box -/
  ms : ℕ
  wE : ℕ
  p : ℕ
  q : ℕ
  cp : ℕ
  cn : ℕ
  sh : ℕ
  r : ℕ
  c : ℕ
variable (I : In)
def M : ℕ := Nat.succ (Nat.mul 2 I.ms)
def S : Ex := add (mul (n I.r) x) (n I.c)
def T : Ex := sub (n (Nat.pow 2 (M I))) (mul (S I) (S I))
def F : Ex := mul (n (Nat.pow 2 (Nat.sub 12 I.sh))) (sub (add (T I) (n (Nat.mul I.cn (Nat.pow 2 (Nat.sub (M I) 12))))) (n (Nat.mul I.cp (Nat.pow 2 (Nat.sub (M I) 12)))))
def Qx : Ex := hor (fun i => dig I.wE I.q i) (M I) (F I) 10 10
def Px : Ex := mul (n (Nat.pow 2 (Nat.mul 2 (M I)))) (hor (fun i => dig I.wE I.p i) (M I) (F I) 8 8)
def om : ℕ := Nat.add (Nat.mul 3 I.ms) (Nat.mul 10 (M I))
def cst : Ex := n (Nat.pow 2 (Nat.add 36 (om I)))
def S3 : Ex := mul (S I) (mul (S I) (S I))
/-- `2 ^ om (s ^ 3 (q ∓ p) ± 2 ^ 36)` -/
def lhs : Bool → Ex
  | true => add (mul (S3 I) (sub (Qx I) (Px I))) (cst I)
  | false => sub (mul (S3 I) (add (Qx I) (Px I))) (cst I)
def sqs (f0 : ℕ) (c0 : ℕ → ℕ) (f1 : ℕ) (c1 : ℕ → ℕ) : Ex :=
  add (mul (add (n 1) x) (mul (n (Nat.pow 2 f0)) (sq 11 12 c0))) (mul (sub (n 1) x) (mul (n (Nat.pow 2 f1)) (sq 11 12 c1)))
def ex (w : ℕ) (b : Bool) (f0 : ℕ) (c0 : ℕ → ℕ) (f1 : ℕ) (c1 : ℕ → ℕ) : Ex :=
  sub (sub (lhs I b) (n (Nat.mul 24 (Nat.pow 2 (Nat.sub w 1))))) (sqs f0 c0 f1 c1)
/-- the box of the distance contains all distances with a product between `lo / 10000` and `hi / 10000` -/
def box (lo hi : ℤ) : Bool :=
  Nat.blt 0 I.r && Nat.ble I.r I.c && Nat.ble I.sh 12 && Nat.ble 12 (M I) &&
    decide (10000 * ((I.c - I.r : ℕ) : ℤ) ^ 2 ≤ 2 ^ M I * (10000 - hi) ∧ 2 ^ M I * (10000 - lo) ≤ 10000 * ((I.c + I.r : ℕ) : ℤ) ^ 2)

def pv (f : ℝ) : ℝ := ∑ i ∈ range 9, digR I.wE I.p i * f ^ i
def qv (f : ℝ) : ℝ := ∑ i ∈ range 11, digR I.wE I.q i * f ^ i
def ph (u : ℝ) : ℝ := (2 ^ 12 * u + I.cn - I.cp) / 2 ^ I.sh

variable {I}
theorem val_dig {φ : Ex → ℝ} (hv : IsVal φ) (w N i : ℕ) : φ (dig w N i) = digR w N i := by
  unfold dig digR
  rw [hv.sub, hv.n, hv.n]
  show (((N >>> (w * i)) &&& mask w : ℕ) : ℝ) - ((2 ^ (w - 1) : ℕ) : ℝ) = _
  push_cast; rfl
theorem val_lhs {φ : Ex → ℝ} (hv : IsVal φ) (h12 : I.sh ≤ 12) (hM : 12 ≤ M I) {s : ℝ} (hS : φ (S I) = 2 ^ I.ms * s) :
    φ (lhs I true) = 2 ^ om I * (s ^ 3 * (qv I (ph I (1 - s ^ 2 / 2)) - pv I (ph I (1 - s ^ 2 / 2))) + 2 ^ 36) ∧
    φ (lhs I false) = 2 ^ om I * (s ^ 3 * (qv I (ph I (1 - s ^ 2 / 2)) + pv I (ph I (1 - s ^ 2 / 2))) - 2 ^ 36) := by
  have eM : (2 : ℝ) ^ M I = 2 * (2 ^ I.ms) ^ 2 := by rw [show M I = 2 * I.ms + 1 from rfl, pow_succ, mul_comm 2 I.ms, pow_mul]; ring
  have hT : φ (T I) = 2 ^ M I * (1 - s ^ 2 / 2) := by
    rw [T, hv.sub, hv.mul, hS, hv.n, show (Nat.pow 2 (M I) : ℕ) = 2 ^ M I from rfl]
    push_cast; rw [eM]; ring
  have hF : φ (F I) = 2 ^ M I * ph I (1 - s ^ 2 / 2) := by
    rw [F, hv.mul, hv.sub, hv.add, hT, hv.n, hv.n, hv.n, show (Nat.pow 2 (Nat.sub 12 I.sh) : ℕ) = 2 ^ (12 - I.sh) from rfl,
      show (Nat.mul I.cn (Nat.pow 2 (Nat.sub (M I) 12)) : ℕ) = I.cn * 2 ^ (M I - 12) from rfl,
      show (Nat.mul I.cp (Nat.pow 2 (Nat.sub (M I) 12)) : ℕ) = I.cp * 2 ^ (M I - 12) from rfl]
    push_cast
    have e1 : (2 : ℝ) ^ 12 = 2 ^ (12 - I.sh) * 2 ^ I.sh := by rw [← pow_add]; congr 1; omega
    have e2 : (2 : ℝ) ^ M I = 2 ^ (M I - 12) * 2 ^ 12 := by rw [← pow_add]; congr 1; omega
    rw [ph, mul_div_assoc', eq_div_iff (by positivity)]
    calc _ = (2 ^ (12 - I.sh) * 2 ^ I.sh) * (2 ^ M I * (1 - s ^ 2 / 2) + I.cn * 2 ^ (M I - 12) - I.cp * 2 ^ (M I - 12)) := by ring
      _ = _ := by rw [← e1, e2]; ring
  have hQ : φ (Qx I) = (2 ^ M I) ^ 10 * qv I (ph I (1 - s ^ 2 / 2)) := by
    rw [Qx, val_hor_full hv _ _ _ _ hF, qv]; simp only [val_dig hv]
  have hP : φ (Px I) = (2 ^ M I) ^ 10 * pv I (ph I (1 - s ^ 2 / 2)) := by
    rw [Px, hv.mul, hv.n, val_hor_full hv _ _ _ _ hF, pv, show (Nat.pow 2 (Nat.mul 2 (M I)) : ℕ) = 2 ^ (2 * M I) from rfl]
    simp only [val_dig hv]
    push_cast; rw [mul_comm 2 (M I), pow_mul]; ring
  have h3 : φ (S3 I) = (2 ^ I.ms) ^ 3 * s ^ 3 := by rw [S3, hv.mul, hv.mul, hS]; ring
  have ho : (2 : ℝ) ^ om I = (2 ^ I.ms) ^ 3 * (2 ^ M I) ^ 10 := by
    rw [show om I = I.ms * 3 + M I * 10 from by show 3 * I.ms + 10 * M I = _; ring, pow_add, pow_mul, pow_mul]
  have hc : φ (cst I) = 2 ^ om I * 2 ^ 36 := by
    rw [cst, hv.n, show (Nat.pow 2 (Nat.add 36 (om I)) : ℕ) = 2 ^ (36 + om I) from rfl]
    push_cast; rw [pow_add]; ring
  constructor
  · rw [lhs, hv.add, hv.mul, hv.sub, hQ, hP, h3, hc, ho]; ring
  · rw [lhs, hv.sub, hv.mul, hv.add, hQ, hP, h3, hc, ho]; ring
theorem lhs_nonneg {W w : ℕ} {b : Bool} {f0 f1 : ℕ} {c0 c1 : ℕ → ℕ} (h : check1 ⟨W, 23, 64⟩ w (ex I w b f0 c0 f1 c1) = true) {t : ℝ} (ht : |t| ≤ 1) :
    0 ≤ val1 64 t (lhs I b) := by
  have hv := isVal1 64 t
  have k := (abs_le.mp (check1_sound h ht)).1
  unfold ex sqs at k
  simp only [hv.sub, hv.add, hv.mul, hv.n, val1_x] at k
  rw [show (Nat.mul 24 (Nat.pow 2 (Nat.sub w 1)) : ℕ) = 24 * 2 ^ (w - 1) from rfl] at k
  have e0 := hv.sq 11 12 c0
  have e1 := hv.sq 11 12 c1
  have g1 : 0 ≤ 1 + t := by linarith [(abs_le.mp ht).1]
  have g2 : 0 ≤ 1 - t := by linarith [(abs_le.mp ht).2]
  have s0 := mul_nonneg g1 (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.pow 2 f0)) e0)
  have s1 := mul_nonneg g2 (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.pow 2 f1)) e1)
  push_cast at k s0 s1 ⊢
  linarith

/-- the statement for one label -/
theorem sound {lo hi : ℤ} (hb : box I lo hi = true) {W w : ℕ} {f f' : ℕ → ℕ} {c c' : ℕ → ℕ → ℕ}
    (h1 : check1 ⟨W, 23, 64⟩ w (ex I w true (f 0) (c 0) (f 1) (c 1)) = true)
    (h2 : check1 ⟨W, 23, 64⟩ w (ex I w false (f' 0) (c' 0) (f' 1) (c' 1)) = true)
    {s : ℝ} (hs : 0 < s) (l1 : (lo : ℝ) / 10000 ≤ 1 - s ^ 2 / 2) (l2 : 1 - s ^ 2 / 2 ≤ (hi : ℝ) / 10000) :
    |pv I (ph I (1 - s ^ 2 / 2)) - 2 ^ 36 * s⁻¹ ^ 3| ≤ qv I (ph I (1 - s ^ 2 / 2)) := by
  unfold box at hb
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq] at hb
  obtain ⟨⟨⟨⟨r0, rc⟩, h12⟩, hM⟩, b1, b2⟩ := hb
  have r0' : (0 : ℝ) < I.r := by exact_mod_cast r0
  have eM : (2 : ℝ) ^ M I = 2 * (2 ^ I.ms) ^ 2 := by rw [show M I = 2 * I.ms + 1 from rfl, pow_succ, mul_comm 2 I.ms, pow_mul]; ring
  have b1' : 10000 * ((I.c : ℝ) - I.r) ^ 2 ≤ 2 ^ M I * (10000 - hi) := by rw [← Nat.cast_sub rc]; exact_mod_cast b1
  have b2' : 2 ^ M I * (10000 - (lo : ℝ)) ≤ 10000 * ((I.c : ℝ) + I.r) ^ 2 := by rw [← Nat.cast_add]; exact_mod_cast b2
  have pm : (0 : ℝ) < 2 ^ I.ms := by positivity
  have rc' : (I.r : ℝ) ≤ I.c := by exact_mod_cast rc
  have q : (0 : ℝ) < 2 ^ I.ms * s := mul_pos pm hs
  rw [eM] at b1' b2'
  have pm2 : (0 : ℝ) < (2 ^ I.ms) ^ 2 := by positivity
  have x1 : (I.c : ℝ) - I.r ≤ 2 ^ I.ms * s := by
    refine (abs_le_of_sq_le_sq' ?_ q.le).2
    have : 10000 * s ^ 2 ≥ 2 * (10000 - (hi : ℝ)) := by linarith
    have := mul_le_mul_of_nonneg_left this pm2.le
    rw [mul_pow]; linarith
  have x2 : 2 ^ I.ms * s ≤ (I.c : ℝ) + I.r := by
    refine (abs_le_of_sq_le_sq' ?_ (by linarith)).2
    have : 10000 * s ^ 2 ≤ 2 * (10000 - (lo : ℝ)) := by linarith
    have := mul_le_mul_of_nonneg_left this pm2.le
    rw [mul_pow]; linarith
  have ht : |(2 ^ I.ms * s - I.c) / I.r| ≤ 1 := by
    rw [abs_le, le_div_iff₀ r0', div_le_iff₀ r0']; constructor <;> linarith
  have hv := isVal1 64 ((2 ^ I.ms * s - I.c) / I.r)
  have hS : val1 64 ((2 ^ I.ms * s - I.c) / I.r) (S I) = 2 ^ I.ms * s := by
    rw [S, hv.add, hv.mul, hv.n, hv.n, val1_x]; field_simp; ring
  obtain ⟨v1, v2⟩ := val_lhs hv h12 hM hS
  have k1 := lhs_nonneg h1 ht
  have k2 := lhs_nonneg h2 ht
  rw [v1] at k1
  rw [v2] at k2
  have po : (0 : ℝ) < 2 ^ om I := by positivity
  have k1 := nonneg_of_mul_nonneg_right k1 po
  have k2 := nonneg_of_mul_nonneg_right k2 po
  generalize pv I (ph I (1 - s ^ 2 / 2)) = P at *
  generalize qv I (ph I (1 - s ^ 2 / 2)) = Q at *
  have s3 : 0 < s ^ 3 := by positivity
  have e : (2 : ℝ) ^ 36 * s⁻¹ ^ 3 = 2 ^ 36 / s ^ 3 := by rw [inv_pow, div_eq_mul_inv]
  rw [e, abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ s3]; linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ s3]; linarith
end EnvC

/-! ## The numbers -/
section
open EnvDat
/-- slot `i` of width `w` -/
def eslot (w N i : ℕ) : ℕ := Nat.land (Nat.shiftRight N (Nat.mul w i)) (mask w)
/-- width of a coefficient of the approximations -/
def wE : ℕ := EnvDat.wE
/-- the packed coefficients of the label `a`: 9 and 11 slots with the offset `2 ^ (wE - 1)` -/
def pT (a : ℕ) : ℕ := eslot (Nat.mul 9 wE) pTab a
def qT (a : ℕ) : ℕ := eslot (Nat.mul 11 wE) qTab a
def eCp (a : ℕ) : ℕ := eslot 14 cpT a
def eCn (a : ℕ) : ℕ := eslot 14 cnT a
def eSh (a : ℕ) : ℕ := eslot 4 shT a
def pE (a : Label) (i : ℕ) : ℤ := ((pT a >>> (wE * i) &&& mask wE : ℕ) : ℤ) - 2 ^ (wE - 1)
def qE (a : Label) (i : ℕ) : ℤ := ((qT a >>> (wE * i) &&& mask wE : ℕ) : ℤ) - 2 ^ (wE - 1)
/-- the feature coordinate -/
def phi (a : Label) (u : ℝ) : ℝ := (2 ^ 12 * u + eCn a - eCp a) / 2 ^ eSh a
theorem pE_digR (a : Label) (i : ℕ) : (pE a i : ℝ) = digR wE (pT a) i := by unfold pE digR; push_cast; rfl
theorem qE_digR (a : Label) (i : ℕ) : (qE a i : ℝ) = digR wE (qT a) i := by unfold qE digR; push_cast; rfl

/-- the numbers of the label `a` -/
def eIn (a : ℕ) : EnvC.In where
  ms := EnvDat.ms
  wE := wE
  p := pT a
  q := qT a
  cp := eCp a
  cn := eCn a
  sh := eSh a
  r := eslot 32 rrT (eslot 4 ixT a)
  c := eslot 32 ccT (eslot 4 ixT a)
/-- factor and columns of the squares for the label `a`; `j = 0, 1`: first sign, `j = 2, 3`: second sign -/
def eNo (a j : ℕ) : ℕ := Nat.add (Nat.mul 4 (eslot 4 ixT a)) j
def eFac (a j : ℕ) : ℕ := eslot wf fT (eNo a j)
def eCol (a j i : ℕ) : ℕ :=
  Nat.add (Nat.land (Nat.shiftRight colT (Nat.mul 64 (Nat.add (Nat.mul 78 (eNo a j)) (Nat.shiftRight (Nat.mul i (Nat.succ i)) 1)))) (mask (Nat.mul 64 (Nat.succ i))))
    (Nat.shiftLeft (Nat.shiftRight off (Nat.mul 64 (Nat.succ i))) (Nat.mul 64 (Nat.succ i)))
def eOk (a : ℕ) (lo hi : ℤ) : Bool :=
  EnvC.box (eIn a) lo hi && (check1 ⟨W, 23, 64⟩ w (EnvC.ex (eIn a) w true (eFac a 0) (eCol a 0) (eFac a 1) (eCol a 1)) &&
    check1 ⟨W, 23, 64⟩ w (EnvC.ex (eIn a) w false (eFac a 2) (eCol a 2) (eFac a 3) (eCol a 3)))
/-- labels that are inverse to each other have the same numbers -/
def eSame (a : Label) : Bool :=
  Nat.beq (pT (iv a)) (pT a) && (Nat.beq (qT (iv a)) (qT a) && (Nat.beq (eCp (iv a)) (eCp a) && (Nat.beq (eCn (iv a)) (eCn a) && (Nat.beq (eSh (iv a)) (eSh a) &&
    decide (loT (iv a) = loT a ∧ hiT (iv a) = hiT a)))))

set_option Elab.async false
set_option maxRecDepth 100000
theorem eSame_all : ∀ a : Label, eSame a = true := by decide +kernel
/-- representatives of the pairs `a`, `iv a` -/
def eRep (a : Label) : Bool := Nat.ble a (iv a)
theorem eRep_or : ∀ a : Label, (eRep a = true) ∨ (eRep (iv a) = true ∧ iv (iv a) = a) := by decide +kernel
theorem eOk_all : ∀ a : Label, a ≠ 0 → eRep a = true → eOk a (loT a) (hiT a) = true := by decide +kernel
end

theorem pT_iv (a : Label) : pT (iv a) = pT a := by
  have := eSame_all a; unfold eSame at this; simp only [Bool.and_eq_true, Nat.beq_eq] at this; exact this.1
theorem qT_iv (a : Label) : qT (iv a) = qT a := by
  have := eSame_all a; unfold eSame at this; simp only [Bool.and_eq_true, Nat.beq_eq] at this; exact this.2.1
theorem pE_iv (a : Label) (i : ℕ) : pE (iv a) i = pE a i := by unfold pE; rw [pT_iv]
theorem qE_iv (a : Label) (i : ℕ) : qE (iv a) i = qE a i := by unfold qE; rw [qT_iv]
theorem phi_iv (a : Label) (u : ℝ) : phi (iv a) u = phi a u := by
  have := eSame_all a; unfold eSame at this; simp only [Bool.and_eq_true, Nat.beq_eq] at this
  unfold phi; rw [this.2.2.1, this.2.2.2.1, this.2.2.2.2.1]
theorem box_iv (a : Label) : loT (iv a) = loT a ∧ hiT (iv a) = hiT a := by
  have := eSame_all a; unfold eSame at this; simp only [Bool.and_eq_true, decide_eq_true_eq] at this; exact this.2.2.2.2.2

theorem env_rep (a : Label) (ha : a ≠ 0) (hr : eRep a = true) (s : ℝ) (hs : 0 < s) (h1 : (loT a : ℝ) / 10000 ≤ 1 - s ^ 2 / 2)
    (h2 : 1 - s ^ 2 / 2 ≤ (hiT a : ℝ) / 10000) :
    |∑ i ∈ range 9, (pE a i : ℝ) * phi a (1 - s ^ 2 / 2) ^ i - 2 ^ 36 * s⁻¹ ^ 3| ≤ ∑ i ∈ range 11, (qE a i : ℝ) * phi a (1 - s ^ 2 / 2) ^ i := by
  have k := eOk_all a ha hr
  unfold eOk at k
  rw [Bool.and_eq_true, Bool.and_eq_true] at k
  have := EnvC.sound (f := eFac a) (f' := fun j => eFac a (j + 2)) (c := eCol a) (c' := fun j => eCol a (j + 2)) k.1 k.2.1 k.2.2 hs h1 h2
  simp only [pE_digR, qE_digR]
  exact this
/-- **The approximations of the force.** -/
theorem env_ok (a : Label) (ha : a ≠ 0) (s : ℝ) (hs : 0 < s) (h1 : (loT a : ℝ) / 10000 ≤ 1 - s ^ 2 / 2) (h2 : 1 - s ^ 2 / 2 ≤ (hiT a : ℝ) / 10000) :
    |∑ i ∈ range 9, (pE a i : ℝ) * phi a (1 - s ^ 2 / 2) ^ i - 2 ^ 36 * s⁻¹ ^ 3| ≤ ∑ i ∈ range 11, (qE a i : ℝ) * phi a (1 - s ^ 2 / 2) ^ i := by
  rcases eRep_or a with hr | ⟨hr, e⟩
  · exact env_rep a ha hr s hs h1 h2
  · have ha' : iv a ≠ 0 := fun h => ha (by rw [← e, h]; rfl)
    have b := box_iv a
    have := env_rep (iv a) ha' hr s hs (by rw [b.1]; exact h1) (by rw [b.2]; exact h2)
    simpa only [pE_iv, qE_iv, phi_iv] using this

end P24.Term
end
