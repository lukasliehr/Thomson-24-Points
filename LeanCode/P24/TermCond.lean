import P24.TermEnv
import P24.TermCondDat

/-! # The conditional force inequalities

Stationarity at a point, projected on the neighbour with the label 1, with a weight `H_m`, `m = 0, 1, 2`, which depends on the product with this
neighbour.  `cond_env`: the approximations of the force at the other labels; `cond_end`: the bound of the term of the label 1 itself;
`cond_abs`: the weights are at most 1.  The checks are those of `TermEnv`; the numbers are in `TermCondDat`. -/

noncomputable section
namespace P24.Term
open CAP CAP.Wsos Finset Ex

namespace EnvC
variable (I : In)
/-- `2 ^ (ms + 10 M) (s y - (1 + t) h / 2)`; the coefficients of `h` and `y` are the numbers `p` and `q` of `I` -/
def lhsE : Ex :=
  sub (mul (S I) (Qx I)) (mul (n (Nat.pow 2 (Nat.sub (Nat.add I.ms (Nat.mul 7 (M I))) 1))) (mul (add (n (Nat.pow 2 (M I))) (T I))
    (hor (fun i => dig I.wE I.p i) (M I) (F I) 2 2)))
def exE (w : ℕ) (f0 : ℕ) (c0 : ℕ → ℕ) (f1 : ℕ) (c1 : ℕ → ℕ) : Ex :=
  sub (sub (lhsE I) (n (Nat.mul 24 (Nat.pow 2 (Nat.sub w 1))))) (sqs f0 c0 f1 c1)
def hw (f : ℝ) : ℝ := ∑ i ∈ range 3, digR I.wE I.p i * f ^ i
variable {I}

theorem val_T {φ : Ex → ℝ} (hv : IsVal φ) {s : ℝ} (hS : φ (S I) = 2 ^ I.ms * s) : φ (T I) = 2 ^ M I * (1 - s ^ 2 / 2) := by
  have eM : (2 : ℝ) ^ M I = 2 * (2 ^ I.ms) ^ 2 := by rw [show M I = 2 * I.ms + 1 from rfl, pow_succ, mul_comm 2 I.ms, pow_mul]; ring
  rw [T, hv.sub, hv.mul, hS, hv.n, show (Nat.pow 2 (M I) : ℕ) = 2 ^ M I from rfl]
  push_cast; rw [eM]; ring
theorem val_F {φ : Ex → ℝ} (hv : IsVal φ) (h12 : I.sh ≤ 12) (hM : 12 ≤ M I) {s : ℝ} (hS : φ (S I) = 2 ^ I.ms * s) :
    φ (F I) = 2 ^ M I * ph I (1 - s ^ 2 / 2) := by
  rw [F, hv.mul, hv.sub, hv.add, val_T hv hS, hv.n, hv.n, hv.n, show (Nat.pow 2 (Nat.sub 12 I.sh) : ℕ) = 2 ^ (12 - I.sh) from rfl,
    show (Nat.mul I.cn (Nat.pow 2 (Nat.sub (M I) 12)) : ℕ) = I.cn * 2 ^ (M I - 12) from rfl,
    show (Nat.mul I.cp (Nat.pow 2 (Nat.sub (M I) 12)) : ℕ) = I.cp * 2 ^ (M I - 12) from rfl]
  push_cast
  have e1 : (2 : ℝ) ^ 12 = 2 ^ (12 - I.sh) * 2 ^ I.sh := by rw [← pow_add]; congr 1; omega
  have e2 : (2 : ℝ) ^ M I = 2 ^ (M I - 12) * 2 ^ 12 := by rw [← pow_add]; congr 1; omega
  rw [ph, mul_div_assoc', eq_div_iff (by positivity)]
  calc _ = (2 ^ (12 - I.sh) * 2 ^ I.sh) * (2 ^ M I * (1 - s ^ 2 / 2) + I.cn * 2 ^ (M I - 12) - I.cp * 2 ^ (M I - 12)) := by ring
    _ = _ := by rw [← e1, e2]; ring
theorem val_lhsE {φ : Ex → ℝ} (hv : IsVal φ) (h12 : I.sh ≤ 12) (hM : 12 ≤ M I) {s : ℝ} (hS : φ (S I) = 2 ^ I.ms * s) :
    φ (lhsE I) = 2 ^ (I.ms + 10 * M I) * (s * qv I (ph I (1 - s ^ 2 / 2)) - (1 + (1 - s ^ 2 / 2)) / 2 * hw I (ph I (1 - s ^ 2 / 2))) := by
  have hF := val_F hv h12 hM hS
  have hQ : φ (Qx I) = (2 ^ M I) ^ 10 * qv I (ph I (1 - s ^ 2 / 2)) := by
    rw [Qx, val_hor_full hv _ _ _ _ hF, qv]; simp only [val_dig hv]
  have hH : φ (hor (fun i => dig I.wE I.p i) (M I) (F I) 2 2) = (2 ^ M I) ^ 2 * hw I (ph I (1 - s ^ 2 / 2)) := by
    rw [val_hor_full hv _ _ _ _ hF, hw]; simp only [val_dig hv]
  have e : (2 : ℝ) ^ (I.ms + 7 * M I - 1) * 2 = 2 ^ I.ms * (2 ^ M I) ^ 7 := by
    rw [← pow_succ, ← pow_mul, ← pow_add]; congr 1; omega
  have e' : (2 : ℝ) ^ (I.ms + 10 * M I) = 2 ^ I.ms * (2 ^ M I) ^ 10 := by rw [← pow_mul, ← pow_add]; congr 1; ring
  rw [lhsE, hv.sub, hv.mul, hv.mul, hv.mul, hv.add, hQ, hH, val_T hv hS, hS, hv.n, hv.n, e',
    show (Nat.pow 2 (Nat.sub (Nat.add I.ms (Nat.mul 7 (M I))) 1) : ℕ) = 2 ^ (I.ms + 7 * M I - 1) from rfl, show (Nat.pow 2 (M I) : ℕ) = 2 ^ M I from rfl]
  push_cast
  generalize hw I _ = H
  generalize qv I _ = Q
  linear_combination -(1 + (1 - s ^ 2 / 2)) / 2 * (2 ^ M I) ^ 3 * H * e
theorem nonneg_of {W w : ℕ} {L : Ex} {f0 f1 : ℕ} {c0 c1 : ℕ → ℕ} (h : check1 ⟨W, 23, 64⟩ w (sub (sub L (n (Nat.mul 24 (Nat.pow 2 (Nat.sub w 1))))) (sqs f0 c0 f1 c1)) = true)
    {t : ℝ} (ht : |t| ≤ 1) : 0 ≤ val1 64 t L := by
  have hv := isVal1 64 t
  have k := (abs_le.mp (check1_sound h ht)).1
  unfold sqs at k
  simp only [hv.sub, hv.add, hv.mul, hv.n, val1_x] at k
  rw [show (Nat.mul 24 (Nat.pow 2 (Nat.sub w 1)) : ℕ) = 24 * 2 ^ (w - 1) from rfl] at k
  have g1 : 0 ≤ 1 + t := by linarith [(abs_le.mp ht).1]
  have g2 : 0 ≤ 1 - t := by linarith [(abs_le.mp ht).2]
  have s0 := mul_nonneg g1 (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.pow 2 f0)) (hv.sq 11 12 c0))
  have s1 := mul_nonneg g2 (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.pow 2 f1)) (hv.sq 11 12 c1))
  push_cast at k s0 s1 ⊢
  linarith
/-- the coordinate of the box -/
theorem coord {lo hi : ℤ} (hb : box I lo hi = true) {s : ℝ} (hs : 0 < s) (l1 : (lo : ℝ) / 10000 ≤ 1 - s ^ 2 / 2) (l2 : 1 - s ^ 2 / 2 ≤ (hi : ℝ) / 10000) :
    (I.sh ≤ 12 ∧ 12 ≤ M I) ∧ ∃ t : ℝ, |t| ≤ 1 ∧ val1 64 t (S I) = 2 ^ I.ms * s := by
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
  refine ⟨⟨h12, hM⟩, (2 ^ I.ms * s - I.c) / I.r, ?_, ?_⟩
  · rw [abs_le, le_div_iff₀ r0', div_le_iff₀ r0']; constructor <;> linarith
  · have hv := isVal1 64 ((2 ^ I.ms * s - I.c) / I.r)
    rw [S, hv.add, hv.mul, hv.n, hv.n, val1_x]; field_simp; ring
theorem soundE {lo hi : ℤ} (hb : box I lo hi = true) {W w : ℕ} {f0 f1 : ℕ} {c0 c1 : ℕ → ℕ} (h : check1 ⟨W, 23, 64⟩ w (exE I w f0 c0 f1 c1) = true)
    {s : ℝ} (hs : 0 < s) (l1 : (lo : ℝ) / 10000 ≤ 1 - s ^ 2 / 2) (l2 : 1 - s ^ 2 / 2 ≤ (hi : ℝ) / 10000) :
    hw I (ph I (1 - s ^ 2 / 2)) * (1 + (1 - s ^ 2 / 2)) / (2 * s) ≤ qv I (ph I (1 - s ^ 2 / 2)) := by
  obtain ⟨⟨h12, hM⟩, t, ht, hS⟩ := coord hb hs l1 l2
  have k := nonneg_of h ht
  rw [val_lhsE (isVal1 64 t) h12 hM hS] at k
  have k := nonneg_of_mul_nonneg_right k (by positivity)
  rw [div_le_iff₀ (by positivity)]; linarith
end EnvC

/-- a polynomial of degree 2 with a nonnegative leading coefficient on an interval -/
theorem quad_abs {A B C N e0 e1 f : ℝ} (hC : 0 ≤ C) (h0 : |A + B * e0 + C * e0 ^ 2| ≤ N) (h1 : |A + B * e1 + C * e1 ^ 2| ≤ N)
    (h : C = 0 ∨ (0 < C ∧ B ^ 2 ≤ 4 * C * (N + A))) (l : e0 < e1) (g0 : e0 ≤ f) (g1 : f ≤ e1) : |A + B * f + C * f ^ 2| ≤ N := by
  rw [abs_le] at *
  have p : 0 < e1 - e0 := by linarith
  have a0 : 0 ≤ f - e0 := by linarith
  have a1 : 0 ≤ e1 - f := by linarith
  have id : (e1 - e0) * (A + B * f + C * f ^ 2) = (e1 - f) * (A + B * e0 + C * e0 ^ 2) + (f - e0) * (A + B * e1 + C * e1 ^ 2) - C * ((f - e0) * (e1 - f) * (e1 - e0)) := by ring
  constructor
  · rcases h with rfl | ⟨c, h⟩
    · refine le_of_mul_le_mul_left ?_ p
      rw [id]; nlinarith [mul_le_mul_of_nonneg_left h0.1 a1, mul_le_mul_of_nonneg_left h1.1 a0]
    · have : 0 ≤ 4 * C * (A + B * f + C * f ^ 2 + N) := by nlinarith [sq_nonneg (2 * C * f + B)]
      have := nonneg_of_mul_nonneg_right this (by linarith)
      linarith
  · refine le_of_mul_le_mul_left ?_ p
    rw [id]
    have := mul_nonneg hC (mul_nonneg (mul_nonneg a0 a1) p.le)
    nlinarith [mul_le_mul_of_nonneg_left h0.2 a1, mul_le_mul_of_nonneg_left h1.2 a0]

/-! ## The numbers -/
section
open CondDat
def wC : ℕ := CondDat.wE
/-- packed coefficients, 9 and 11 slots; at the label 1 the weights (3 slots) and the bounds (11 slots) -/
def pcT (m a : ℕ) : ℕ := eslot (Nat.mul 9 wC) pTab (Nat.add (Nat.mul 24 m) a)
def qcT (m a : ℕ) : ℕ := eslot (Nat.mul 11 wC) qTab (Nat.add (Nat.mul 24 m) a)
def hcT (m : ℕ) : ℕ := eslot (Nat.mul 3 wC) hTab m
def ycT (m : ℕ) : ℕ := eslot (Nat.mul 11 wC) yTab m
def pC (m : Fin 3) (a : Label) (i : ℕ) : ℤ := ((pcT m a >>> (wC * i) &&& mask wC : ℕ) : ℤ) - 2 ^ (wC - 1)
def qC (m : Fin 3) (a : Label) (i : ℕ) : ℤ := ((qcT m a >>> (wC * i) &&& mask wC : ℕ) : ℤ) - 2 ^ (wC - 1)
def hC (m : Fin 3) (i : ℕ) : ℤ := ((hcT m >>> (wC * i) &&& mask wC : ℕ) : ℤ) - 2 ^ (wC - 1)
def yC (m : Fin 3) (i : ℕ) : ℤ := ((ycT m >>> (wC * i) &&& mask wC : ℕ) : ℤ) - 2 ^ (wC - 1)
/-- the weight, a polynomial of degree `m` in the feature coordinate of the label 1 -/
def Hc (m : Fin 3) (f : ℝ) : ℝ := (∑ i ∈ range 3, (hC m i : ℝ) * f ^ i) / 2 ^ 36
theorem pC_digR (m : Fin 3) (a : Label) (i : ℕ) : (pC m a i : ℝ) = digR wC (pcT m a) i := by unfold pC digR; push_cast; rfl
theorem qC_digR (m : Fin 3) (a : Label) (i : ℕ) : (qC m a i : ℝ) = digR wC (qcT m a) i := by unfold qC digR; push_cast; rfl
theorem hC_digR (m : Fin 3) (i : ℕ) : (hC m i : ℝ) = digR wC (hcT m) i := by unfold hC digR; push_cast; rfl
theorem yC_digR (m : Fin 3) (i : ℕ) : (yC m i : ℝ) = digR wC (ycT m) i := by unfold yC digR; push_cast; rfl

def cIn (m a : ℕ) : EnvC.In where
  ms := CondDat.ms
  wE := wC
  p := pcT m a
  q := qcT m a
  cp := eCp a
  cn := eCn a
  sh := eSh a
  r := eslot 32 rrT (eslot 4 ixT a)
  c := eslot 32 ccT (eslot 4 ixT a)
def yIn (m : ℕ) : EnvC.In where
  ms := CondDat.ms
  wE := wC
  p := hcT m
  q := ycT m
  cp := eCp (1 : Label)
  cn := eCn (1 : Label)
  sh := eSh (1 : Label)
  r := rr1
  c := cc1
def cTab (m : ℕ) : ℕ := Nat.rec col0 (fun k _ => Nat.rec col1 (fun _ _ => col2) k) m
def cNo (a j : ℕ) : ℕ := Nat.add (Nat.mul 4 (eslot 4 ixT a)) j
def cFac (m a j : ℕ) : ℕ := eslot wf fT (Nat.add (Nat.mul 60 m) (cNo a j))
/-- column `i` of the list number `k` of the table `N` -/
def cCol (N k i : ℕ) : ℕ :=
  Nat.add (Nat.land (Nat.shiftRight N (Nat.mul 64 (Nat.add (Nat.mul 78 k) (Nat.shiftRight (Nat.mul i (Nat.succ i)) 1)))) (mask (Nat.mul 64 (Nat.succ i))))
    (Nat.shiftLeft (Nat.shiftRight EnvDat.off (Nat.mul 64 (Nat.succ i))) (Nat.mul 64 (Nat.succ i)))
def cBox (m : ℕ) (a : Label) : Bool := EnvC.box (cIn m a) (loT a) (hiT a)
def cOk (m : ℕ) (b : Bool) (a j : ℕ) : Bool :=
  check1 ⟨W, 23, 64⟩ w (EnvC.ex (cIn m a) w b (cFac m a j) (cCol (cTab m) (cNo a j)) (cFac m a (Nat.succ j)) (cCol (cTab m) (cNo a (Nat.succ j))))
def yOk (m : ℕ) : Bool :=
  EnvC.box (yIn m) (loT 1) (hiT 1) && check1 ⟨We, 23, 64⟩ we (EnvC.exE (yIn m) we (eslot wf fE (Nat.mul 2 m)) (cCol colE (Nat.mul 2 m)) (eslot wf fE (Nat.succ (Nat.mul 2 m)))
    (cCol colE (Nat.succ (Nat.mul 2 m))))
def cSame (m : ℕ) (a : Label) : Bool := Nat.beq (pcT m (iv a)) (pcT m a) && Nat.beq (qcT m (iv a)) (qcT m a)
/-- the weight at the ends of the box, and its minimum -/
def hOk (m : Fin 3) : Prop :=
  let K : ℤ := 10000 * 2 ^ eSh 1
  let e0 : ℤ := 4096 * loT 1 + 10000 * (eCn 1 - eCp 1)
  let e1 : ℤ := 4096 * hiT 1 + 10000 * (eCn 1 - eCp 1)
  0 ≤ hC m 2 ∧ |hC m 0 * K ^ 2 + hC m 1 * e0 * K + hC m 2 * e0 ^ 2| ≤ 2 ^ 36 * K ^ 2 ∧ |hC m 0 * K ^ 2 + hC m 1 * e1 * K + hC m 2 * e1 ^ 2| ≤ 2 ^ 36 * K ^ 2 ∧
    (hC m 2 = 0 ∨ (0 < hC m 2 ∧ hC m 1 ^ 2 ≤ 4 * hC m 2 * (2 ^ 36 + hC m 0))) ∧ e0 < e1
instance (m : Fin 3) : Decidable (hOk m) := by unfold hOk; infer_instance

set_option Elab.async false
set_option maxRecDepth 100000
theorem cSame_all : ∀ (m : Fin 3) (a : Label), a ≠ 0 → cSame m a = true := by decide +kernel
theorem cBox_all : ∀ (m : Fin 3) (a : Label), a ≠ 0 → a ≠ 1 → cBox m a = true := by decide +kernel
theorem cOk0 : ∀ a : Label, a ≠ 0 → a ≠ 1 → eRep a = true → cOk 0 true a 0 = true ∧ cOk 0 false a 2 = true := by decide +kernel
theorem cOk1 : ∀ a : Label, a ≠ 0 → a ≠ 1 → eRep a = true → cOk 1 true a 0 = true ∧ cOk 1 false a 2 = true := by decide +kernel
theorem cOk2 : ∀ a : Label, a ≠ 0 → a ≠ 1 → eRep a = true → cOk 2 true a 0 = true ∧ cOk 2 false a 2 = true := by decide +kernel
theorem yOk_all : ∀ m : Fin 3, yOk m = true := by decide +kernel
theorem hOk_all : ∀ m : Fin 3, hOk m := by decide +kernel
/-- the approximations have the degree `8 - m`, the weights the degree `m` -/
theorem pC_zero : ∀ (m : Fin 3) (a : Label), a ≠ 0 → ∀ i : Fin 9, 8 < i.val + m.val → pC m a i = 0 := by decide +kernel
theorem hC_zero : ∀ (m i : Fin 3), m < i → hC m i = 0 := by decide +kernel
end
theorem cOk_all (m : Fin 3) (a : Label) (h0 : a ≠ 0) (h1 : a ≠ 1) (hr : eRep a = true) : cOk m true a 0 = true ∧ cOk m false a 2 = true := by
  fin_cases m
  · exact cOk0 a h0 h1 hr
  · exact cOk1 a h0 h1 hr
  · exact cOk2 a h0 h1 hr
theorem pcT_iv (m : Fin 3) (a : Label) (ha : a ≠ 0) : pcT m (iv a) = pcT m a ∧ qcT m (iv a) = qcT m a := by
  have := cSame_all m a ha; unfold cSame at this; simpa only [Bool.and_eq_true, Nat.beq_eq] using this
theorem pC_iv (m : Fin 3) (a : Label) (ha : a ≠ 0) (i : ℕ) : pC m (iv a) i = pC m a i := by unfold pC; rw [(pcT_iv m a ha).1]
theorem qC_iv (m : Fin 3) (a : Label) (ha : a ≠ 0) (i : ℕ) : qC m (iv a) i = qC m a i := by unfold qC; rw [(pcT_iv m a ha).2]

theorem cond_rep (m : Fin 3) (a : Label) (ha : a ≠ 0) (ha1 : a ≠ 1) (hr : eRep a = true) (s : ℝ) (hs : 0 < s) (h1 : (loT a : ℝ) / 10000 ≤ 1 - s ^ 2 / 2)
    (h2 : 1 - s ^ 2 / 2 ≤ (hiT a : ℝ) / 10000) :
    |∑ i ∈ range 9, (pC m a i : ℝ) * phi a (1 - s ^ 2 / 2) ^ i - 2 ^ 36 * s⁻¹ ^ 3| ≤ ∑ i ∈ range 11, (qC m a i : ℝ) * phi a (1 - s ^ 2 / 2) ^ i := by
  obtain ⟨k1, k2⟩ := cOk_all m a ha ha1 hr
  have := EnvC.sound (f := cFac m a) (f' := fun j => cFac m a (j + 2)) (c := fun j => cCol (cTab m) (cNo a j)) (c' := fun j => cCol (cTab m) (cNo a (j + 2)))
    (cBox_all m a ha ha1) k1 k2 hs h1 h2
  simp only [pC_digR, qC_digR]
  exact this
/-- **The approximations of the force at the labels different from 1.** -/
theorem cond_env (m : Fin 3) (a : Label) (ha : a ≠ 0) (ha1 : a ≠ 1) (s : ℝ) (hs : 0 < s) (h1 : (loT a : ℝ) / 10000 ≤ 1 - s ^ 2 / 2)
    (h2 : 1 - s ^ 2 / 2 ≤ (hiT a : ℝ) / 10000) :
    |∑ i ∈ range 9, (pC m a i : ℝ) * phi a (1 - s ^ 2 / 2) ^ i - 2 ^ 36 * s⁻¹ ^ 3| ≤ ∑ i ∈ range 11, (qC m a i : ℝ) * phi a (1 - s ^ 2 / 2) ^ i := by
  rcases eRep_or a with hr | ⟨hr, e⟩
  · exact cond_rep m a ha ha1 hr s hs h1 h2
  · have n0 : iv a ≠ 0 := fun h => ha (by rw [← e, h]; rfl)
    have n1 : iv a ≠ 1 := fun h => ha1 (by rw [← e, h]; rfl)
    have b := box_iv a
    have := cond_rep m (iv a) n0 n1 hr s hs (by rw [b.1]; exact h1) (by rw [b.2]; exact h2)
    simpa only [pC_iv m a ha, qC_iv m a ha, phi_iv] using this
/-- **The term of the label 1.** -/
theorem cond_end (m : Fin 3) (s : ℝ) (hs : 0 < s) (h1 : (loT 1 : ℝ) / 10000 ≤ 1 - s ^ 2 / 2) (h2 : 1 - s ^ 2 / 2 ≤ (hiT 1 : ℝ) / 10000) :
    2 ^ 36 * Hc m (phi 1 (1 - s ^ 2 / 2)) * (1 + (1 - s ^ 2 / 2)) / (2 * s) ≤ ∑ i ∈ range 11, (yC m i : ℝ) * phi 1 (1 - s ^ 2 / 2) ^ i := by
  have k := yOk_all m
  unfold yOk at k
  rw [Bool.and_eq_true] at k
  have := EnvC.soundE k.1 k.2 hs h1 h2
  rw [Hc, mul_div_cancel₀ _ (by positivity)]
  simp only [hC_digR, yC_digR]
  have eh : ∀ f : ℝ, EnvC.hw (yIn m) f = ∑ i ∈ range 3, digR wC (hcT m) i * f ^ i := fun f => rfl
  have eq : ∀ f : ℝ, EnvC.qv (yIn m) f = ∑ i ∈ range 11, digR wC (ycT m) i * f ^ i := fun f => rfl
  have ep : ∀ t : ℝ, EnvC.ph (yIn m) t = phi 1 t := fun t => by simp only [EnvC.ph, phi, yIn]
  rw [eh, eq, ep] at this
  exact this
/-- the weights are at most 1 on the box -/
theorem cond_abs (m : Fin 3) (t : ℝ) (h1 : (loT 1 : ℝ) / 10000 ≤ t) (h2 : t ≤ (hiT 1 : ℝ) / 10000) : |Hc m (phi 1 t)| ≤ 1 := by
  obtain ⟨c, k0, k1, k2, l⟩ := hOk_all m
  have pK : (0 : ℝ) < 10000 * 2 ^ eSh 1 := by positivity
  have e : ∑ i ∈ range 3, (hC m i : ℝ) * phi 1 t ^ i = (hC m 0 : ℝ) + hC m 1 * phi 1 t + hC m 2 * phi 1 t ^ 2 := by
    rw [sum_range_succ, sum_range_succ, sum_range_one, pow_zero, pow_one, mul_one]
  have E : ∀ x : ℤ, |hC m 0 * (10000 * 2 ^ eSh 1) ^ 2 + hC m 1 * x * (10000 * 2 ^ eSh 1) + hC m 2 * x ^ 2| ≤ 2 ^ 36 * (10000 * 2 ^ eSh 1) ^ 2 →
      |(hC m 0 : ℝ) + hC m 1 * ((x : ℝ) / (10000 * 2 ^ eSh 1)) + hC m 2 * ((x : ℝ) / (10000 * 2 ^ eSh 1)) ^ 2| ≤ 2 ^ 36 := by
    intro x hx
    have hx' : |(hC m 0 : ℝ) * (10000 * 2 ^ eSh 1) ^ 2 + hC m 1 * x * (10000 * 2 ^ eSh 1) + hC m 2 * (x : ℝ) ^ 2| ≤ 2 ^ 36 * (10000 * 2 ^ eSh 1) ^ 2 := by exact_mod_cast hx
    have r : (hC m 0 : ℝ) + hC m 1 * ((x : ℝ) / (10000 * 2 ^ eSh 1)) + hC m 2 * ((x : ℝ) / (10000 * 2 ^ eSh 1)) ^ 2 =
        ((hC m 0 : ℝ) * (10000 * 2 ^ eSh 1) ^ 2 + hC m 1 * x * (10000 * 2 ^ eSh 1) + hC m 2 * (x : ℝ) ^ 2) / (10000 * 2 ^ eSh 1) ^ 2 := by field_simp
    rw [r, abs_div, abs_of_pos (pow_pos pK 2), div_le_iff₀ (pow_pos pK 2)]; exact hx'
  have ph : phi 1 t = (4096 * (10000 * t) + 10000 * ((eCn 1 : ℝ) - eCp 1)) / (10000 * 2 ^ eSh 1) := by
    have : phi 1 t = (2 ^ 12 * t + eCn 1 - eCp 1) / 2 ^ eSh 1 := rfl
    rw [this, div_eq_div_iff (by positivity) pK.ne']; ring
  have a1 : (loT 1 : ℝ) ≤ 10000 * t := by linarith
  have a2 : 10000 * t ≤ (hiT 1 : ℝ) := by linarith
  have main := quad_abs (A := hC m 0) (B := hC m 1) (C := hC m 2) (N := 2 ^ 36) (f := phi 1 t) (by exact_mod_cast c) (E _ k0) (E _ k1)
    (by rcases k2 with h | ⟨h, h'⟩
        · left; exact_mod_cast h
        · right; exact ⟨by exact_mod_cast h, by exact_mod_cast h'⟩)
    (by rw [div_lt_div_iff_of_pos_right pK]; exact_mod_cast l)
    (by rw [ph, div_le_div_iff_of_pos_right pK]; push_cast; linarith)
    (by rw [ph, div_le_div_iff_of_pos_right pK]; push_cast; linarith)
  rw [Hc, e, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 36 by positivity), div_le_one (by positivity)]
  exact main

end P24.Term
end
