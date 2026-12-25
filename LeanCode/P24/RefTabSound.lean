import P24.RefTabCheck
import P24.RefRoot

/-! Soundness of the ball evaluation of the star tensors: the integer tables approximate the real coefficients. -/

namespace P24.Ref
open Finset CAP CAP.Interval
noncomputable section

variable {p B : ℕ} {u v : Ball} {r s : ℝ}

theorem o_nat (n : ℕ) : FEnc p B ((ballO p B).nat n) (realO.nat n) := fenc_nat n
theorem o_add (h : FEnc p B u r) (k : FEnc p B v s) : FEnc p B ((ballO p B).add u v) (realO.add r s) := fadd_sound h k
theorem o_sub (h : FEnc p B u r) (k : FEnc p B v s) : FEnc p B ((ballO p B).sub u v) (realO.sub r s) := fsub_sound h k
theorem o_mul (h : FEnc p B u r) (k : FEnc p B v s) : FEnc p B ((ballO p B).mul u v) (realO.mul r s) := fmul_sound h k
theorem o_inv (h : FEnc p B u r) : FEnc p B ((ballO p B).inv u) (realO.inv r) := finv_sound h
theorem o_sqrt (h : FEnc p B u r) : FEnc p B ((ballO p B).sqrt u) (realO.sqrt r) := fsqrt_sound h
theorem o_cond (q : Bool) (h : FEnc p B u r) (k : FEnc p B v s) : FEnc p B (cond q u v) (cond q r s) := by
  cases q <;> assumption
theorem o_sel {w : Ball} {t : ℝ} (h : FEnc p B u r) (k : FEnc p B v s) (l : FEnc p B w t) (n : ℕ) :
    FEnc p B (sel u v w n) (sel r s t n) := o_cond _ h (o_cond _ k l)

/-- Enclosure of a term from the enclosures of its parts. -/
macro "fe" : tactic => `(tactic| repeat' first
  | exact o_nat _ | assumption | apply o_add | apply o_sub | apply o_mul | apply o_inv | apply o_sqrt)

theorem o_quo (n d : ℕ) : FEnc p B (quo (ballO p B) n d) (quo realO n d) := by unfold quo; fe
theorem o_sg (q : Bool) (h : FEnc p B u r) : FEnc p B (sg (ballO p B) q u) (sg realO q r) := o_cond q (by fe) h

structure CstRel (p B : ℕ) (C : Cst Ball) (K : Cst ℝ) : Prop where
  th : FEnc p B C.th K.th
  hf : FEnc p B C.hf K.hf
  c3 : FEnc p B C.c3 K.c3
  c5 : FEnc p B C.c5 K.c5
  gh : FEnc p B C.gh K.gh
  k1 : FEnc p B C.k1 K.k1
  k2 : FEnc p B C.k2 K.k2
  k3 : FEnc p B C.k3 K.k3
  t3 : FEnc p B C.t3 K.t3
  t6 : FEnc p B C.t6 K.t6
  qt : FEnc p B C.qt K.qt

theorem cst_rel : CstRel p B (cst (ballO p B)) (cst realO) := by
  constructor <;> exact o_quo _ _

structure PDRel (p B : ℕ) (P : PD Ball) (Q : PD ℝ) : Prop where
  rho : FEnc p B P.rho Q.rho
  e : FEnc p B P.e Q.e
  om : FEnc p B P.om Q.om
  a0 : FEnc p B P.a0 Q.a0
  a1 : FEnc p B P.a1 Q.a1
  a2 : FEnc p B P.a2 Q.a2
  b0 : FEnc p B P.b0 Q.b0
  b1 : FEnc p B P.b1 Q.b1
  b2 : FEnc p B P.b2 Q.b2

def XRel (p B : ℕ) (x : ℕ → Ball) (y : ℕ → ℝ) : Prop := ∀ k, FEnc p B (x k) (y k)

theorem vec_rel {b c : ℝ} (h : FEnc p B u b) (k : FEnc p B v c) : XRel p B (vec (ballO p B) u v) (vec realO b c) := by
  have s : FEnc p B (scl (ballO p B) u v) (scl realO b c) := by unfold scl; fe
  intro n
  exact o_sel s (o_mul h s) (o_mul k s) n

section
variable {x : ℕ → Ball} {y : ℕ → ℝ} (hx : XRel p B x y)
include hx
theorem o_rw3 (h a : ℕ) : FEnc p B (rw3 (ballO p B) x h a) (rw3 realO y h a) := o_sg _ (hx _)
theorem o_spr (h : ℕ) : FEnc p B (spr (ballO p B) x h) (spr realO y h) := by
  have := hx 0; have := hx 1; have := hx 2
  have := o_rw3 hx h 0; have := o_rw3 hx h 1; have := o_rw3 hx h 2
  unfold spr; fe
theorem o_rho (h : ℕ) : FEnc p B (rhoO (ballO p B) x h) (rhoO realO y h) := by
  have := o_spr hx h
  unfold rhoO; fe
theorem pd_rel (h : ℕ) : PDRel p B (pdO (ballO p B) x h) (pdO realO y h) := by
  have hs := o_spr hx h
  have hr := o_rho hx h
  have al (a : ℕ) : FEnc p B (alO (ballO p B) x h a) (alO realO y h a) := by
    have := o_rw3 hx h a; have := hx a
    unfold alO; fe
  have be (a : ℕ) : FEnc p B (beO (ballO p B) x h a) (beO realO y h a) := by
    have := o_rw3 hx (invN h) a; have := hx a
    unfold beO; fe
  exact ⟨hr, by unfold pdO; fe, by unfold pdO; fe, al 0, al 1, al 2, be 0, be 1, be 2⟩
theorem o_cr (i b : ℕ) : FEnc p B (crO (ballO p B) x i b) (crO realO y i b) := by
  have := hx 0; have := hx 1; have := hx 2
  unfold crO
  exact o_sel (o_sel (by fe) (by fe) (by fe) _) (o_sel (by fe) (by fe) (by fe) _) (o_sel (by fe) (by fe) (by fe) _) _
theorem o_m2 (LT ET k a b : ℕ) : FEnc p B (m2 (ballO p B) LT ET x k a b) (m2 realO LT ET y k a b) := by
  have c (i : ℕ) : FEnc p B (sg (ballO p B) (neg k i) (crO (ballO p B) x (ix k i) b))
    (sg realO (neg k i) (crO realO y (ix k i) b)) := o_sg _ (o_cr hx _ _)
  have := c 0; have := c 1; have := c 2
  have := o_cr hx 0 a; have := o_cr hx 1 a; have := o_cr hx 2 a
  have := hx a; have := hx b
  unfold m2 gkO elO etO rd; fe
end

theorem o_dl (a b : ℕ) : FEnc p B (dl (ballO p B) a b) (dl realO a b) := o_cond _ (o_nat _) (o_nat _)
theorem o_et (T k : ℕ) : FEnc p B (etO (ballO p B) T k) (etO realO T k) := by unfold etO rd; fe
theorem o_m3 (LT k a b c : ℕ) : FEnc p B (m3 (ballO p B) LT k a b c) (m3 realO LT k a b c) := by
  have := o_dl (p := p) (B := B) a b
  unfold m3 elO rd; fe

section
variable {C : Cst Ball} {K : Cst ℝ} {P : PD Ball} {Q : PD ℝ} (hc : CstRel p B C K) (hp : PDRel p B P Q)
include hp
theorem o_al (a : ℕ) : FEnc p B (P.al a) (Q.al a) := o_sel hp.a0 hp.a1 hp.a2 a
theorem o_be (a : ℕ) : FEnc p B (P.be a) (Q.be a) := o_sel hp.b0 hp.b1 hp.b2 a
theorem o_mm (h a b : ℕ) : FEnc p B (mm (ballO p B) P h a b) (mm realO Q h a b) :=
  o_cond _ (o_sg _ hp.rho) (o_nat _)
include hc
theorem o_g3 : FEnc p B (g3 (ballO p B) C P) (g3 realO K Q) := by
  have := hc.gh; have := hc.c3; have := hp.e
  unfold g3; fe
theorem o_uu (h b c : ℕ) : FEnc p B (uu (ballO p B) C P h b c) (uu realO K Q h b c) := by
  have := hc.gh; have := hc.k1; have := hc.k2; have := hp.e; have := o_mm hp h b c; have := o_al hp b; have := o_be hp c
  unfold uu; fe
theorem o_ww (h b c : ℕ) : FEnc p B (ww (ballO p B) C P h b c) (ww realO K Q h b c) := by
  have := hc.k2; have := hc.k3; have := o_mm hp h b c; have := o_al hp b; have := o_be hp c
  unfold ww; fe
theorem o_t2h (h a b : ℕ) : FEnc p B (t2h (ballO p B) C P h a b) (t2h realO K Q h a b) := by
  have := hc.th; have := hc.hf; have := hp.om; have := o_mm hp h a b; have := o_al hp a; have := o_be hp b
  unfold t2h; fe
theorem o_t20 (a b : ℕ) : FEnc p B (t20 (ballO p B) C P a b) (t20 realO K Q a b) := by
  have := hc.th; have := hp.om; have := hp.e; have := o_al hp a; have := o_al hp b; have := o_dl (p := p) (B := B) a b
  unfold t20; fe
theorem o_t3h (h a b c : ℕ) : FEnc p B (t3h (ballO p B) C P h a b c) (t3h realO K Q h a b c) := by
  have := hc.c3; have := hc.c5; have := hp.om; have := o_g3 hc hp; have := o_mm hp h b c; have := o_al hp a
  have := o_al hp b; have := o_be hp c; have := o_dl (p := p) (B := B) a b
  unfold t3h; fe
theorem o_t30 (a b c : ℕ) : FEnc p B (t30 (ballO p B) C P a b c) (t30 realO K Q a b c) := by
  have := hc.c5; have := hp.om; have := o_g3 hc hp; have := o_al hp a
  have := o_al hp b; have := o_al hp c; have := o_dl (p := p) (B := B) a b
  unfold t30; fe
theorem o_t4h (h a q b c : ℕ) : FEnc p B (t4h (ballO p B) C P h a q b c) (t4h realO K Q h a q b c) := by
  have := hc.t3; have := hp.om; have := o_uu hc hp h b c; have := o_uu hc hp h q c; have := o_uu hc hp h a c
  have := o_ww hc hp h b c; have := o_ww hc hp h q c; have := o_ww hc hp h a c
  have := o_al hp a; have := o_al hp q; have := o_al hp b
  have := o_dl (p := p) (B := B) a q; have := o_dl (p := p) (B := B) a b; have := o_dl (p := p) (B := B) q b
  unfold t4h; fe
omit hp in
theorem o_dd (a q b c : ℕ) : FEnc p B (dd (ballO p B) C a q b c) (dd realO K a q b c) := by
  have := hc.t3
  have := o_dl (p := p) (B := B) a q; have := o_dl (p := p) (B := B) a b; have := o_dl (p := p) (B := B) q b
  have := o_dl (p := p) (B := B) b c; have := o_dl (p := p) (B := B) q c; have := o_dl (p := p) (B := B) a c
  unfold dd; fe
theorem o_aad (a q b c : ℕ) : FEnc p B (aad (ballO p B) C P a q b c) (aad realO K Q a q b c) := by
  have := hc.t6; have := o_al hp a; have := o_al hp q; have := o_al hp b; have := o_al hp c
  have := o_dl (p := p) (B := B) a q; have := o_dl (p := p) (B := B) a b; have := o_dl (p := p) (B := B) q b
  have := o_dl (p := p) (B := B) b c; have := o_dl (p := p) (B := B) q c; have := o_dl (p := p) (B := B) a c
  unfold aad; fe
theorem o_t40 (a q b c : ℕ) : FEnc p B (t40 (ballO p B) C P a q b c) (t40 realO K Q a q b c) := by
  have := hc.k1; have := hc.k2; have := hc.k3; have := hc.gh; have := hp.om; have := hp.e
  have := o_dd hc a q b c; have := o_aad hc hp a q b c
  have := o_al hp a; have := o_al hp q; have := o_al hp b; have := o_al hp c
  unfold t40; fe
theorem o_t4s (h a q b c : ℕ) : FEnc p B (t4s (ballO p B) C P h a q b c) (t4s realO K Q h a q b c) := by
  have := hc.k1; have := hc.k2; have := hc.k3; have := hc.gh; have := hc.hf; have := hp.om; have := hp.e
  have := o_mm hp h a b; have := o_mm hp h q c; have := o_al hp a; have := o_al hp q; have := o_be hp b; have := o_be hp c
  have := o_dl (p := p) (B := B) a q; have := o_dl (p := p) (B := B) b c
  unfold t4s; fe
end

/-! ## Tables -/

/-- The entry of a table. -/
def tb (T i : ℕ) : ℝ := ((sl56 T i : ℝ) - 2 ^ 55) / 2 ^ 40

theorem inT_sound {t T i : ℕ} (hp : 40 ≤ p) (ht : t = sl56 T i) (h : inT p B u t = true) (hu : FEnc p B u r) :
    |r - tb T i| ≤ 1 / 2 ^ 40 := by
  simp only [inT, Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨h0, h1, h2⟩ := h
  have e := hu h0
  unfold Enc at e
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 40 := ⟨p - 40, by omega⟩
  rw [show Nat.sub (q + 40) 40 = q by simp] at h1 h2
  have sh (a : ℕ) : Nat.shiftLeft a q = a * 2 ^ q := Nat.shiftLeft_eq a q
  simp only [sh, Nat.add_eq] at h1 h2
  have h1' : ((u.1 : ℝ) + u.2.1) + 36028797018963968 * 2 ^ q ≤ B + (t + 1) * 2 ^ q := by exact_mod_cast h1
  have h2' : ((B : ℝ) + t * 2 ^ q) + u.2.1 ≤ u.1 + 36028797018963969 * 2 ^ q := by exact_mod_cast h2
  obtain ⟨e1, e2⟩ := abs_le.mp e
  have q0 : (0 : ℝ) < 2 ^ q := by positivity
  rw [pow_add] at e1 e2
  have k1 : r * 2 ^ 40 * 2 ^ q ≤ (t - 36028797018963968 + 1) * 2 ^ q := by linarith
  have k2 : (t - 36028797018963968 - 1) * 2 ^ q ≤ r * 2 ^ 40 * 2 ^ q := by linarith
  have k3 := le_of_mul_le_mul_right k1 q0
  have k4 := le_of_mul_le_mul_right k2 q0
  rw [tb, ← ht, abs_le]
  constructor <;> norm_num at k3 k4 ⊢ <;> linarith

theorem forceP_eq {β : Type} (P : PD Ball) (F : PD Ball → β) : forceP P F = F P := by simp only [forceP, frcB_eq]
theorem forceC_eq {β : Type} (C : Cst Ball) (F : Cst Ball → β) : forceC C F = F C := by simp only [forceC, frcB_eq]
theorem forceX_eq {β : Type} (x : ℕ → Ball) (F : (ℕ → Ball) → β) :
    forceX x F = F (sel (x 0) (x 1) (x 2)) := by simp only [forceX, frcB_eq]

theorem sel_rel {x : ℕ → Ball} {b c : ℝ} (hx : XRel p B x (vec realO b c)) :
    XRel p B (sel (x 0) (x 1) (x 2)) (vec realO b c) := fun k => by
  have := o_sel (hx 0) (hx 1) (hx 2) k
  exact this

/-- The pairs `n, …, 1`. -/
def pl {α : Type} (O : Ops α) (x : ℕ → α) : ℕ → List (PD α)
  | 0 => []
  | n + 1 => pdO O x (n + 1) :: pl O x n

theorem withP_eq (x : ℕ → Ball) (n : ℕ) (F : List (PD Ball) → Bool) :
    withP (ballO p B) x n F = F (pl (ballO p B) x n) := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
    show (forceP (pdO (ballO p B) x (Nat.add n 1)) fun P => withP (ballO p B) x n fun l => F (P :: l)) = _
    rw [forceP_eq, ih]; rfl

theorem o_sumL {x : ℕ → Ball} {y : ℕ → ℝ} (hx : XRel p B x y) {f : PD Ball → Ball} {g : PD ℝ → ℝ}
    (h : ∀ P Q, PDRel p B P Q → FEnc p B (f P) (g Q)) (n : ℕ) :
    FEnc p B (sumL (ballO p B) f (pl (ballO p B) x n)) (∑ k ∈ range n, g (pdO realO y (k + 1))) := by
  induction n with
  | zero =>
    show FEnc p B ((ballO p B).nat 0) _
    simpa using fenc_nat (p := p) (B := B) 0
  | succ n ih =>
    have e : sumL (ballO p B) f (pl (ballO p B) x (n + 1)) =
        frcB (sumL (ballO p B) f (pl (ballO p B) x n)) fun s => (ballO p B).add s (f (pdO (ballO p B) x (n + 1))) := rfl
    rw [e, frcB_eq, sum_range_succ]
    exact o_add ih (h _ _ (pd_rel hx _))

theorem allB3 {f : ℕ → Bool} (h : allB 3 f = true) (a : Fin 3) : f a = true := allB_sound h a.isLt

/-- The real data. -/
def KR : Cst ℝ := cst realO
def XR (b c : ℝ) : ℕ → ℝ := vec realO b c
def PR (b c : ℝ) (h : ℕ) : PD ℝ := pdO realO (XR b c) h

/-- Error of a table entry. -/
def eps : ℝ := 1 / 2 ^ 40

variable {b c : ℝ}

theorem prod_bounds (h : Critical b c) {k : ℕ} (hk : k < 23) :
    spr realO (XR b c) (k + 1) < 7424 / 10000 ∧
      (spr realO (XR b c) (k + 1) < 2364 / 10000 ∨ 409 / 1000 < spr realO (XR b c) (k + 1)) := by
  have c0 := prod_ok
  rw [checkS, forceX_eq] at c0
  have hx := sel_rel (vec_rel (near_rel h).1 (near_rel h).2)
  have t := allB_sound c0 hk
  simp only [frcB_eq, Bool.and_eq_true, Bool.or_eq_true] at t
  have e := o_spr hx (k + 1)
  refine ⟨by exact_mod_cast ltQ_sound (by norm_num) t.1 e, ?_⟩
  rcases t.2 with t | t
  · exact Or.inl (by exact_mod_cast ltQ_sound (by norm_num) t e)
  · exact Or.inr (by exact_mod_cast gtQ_sound (by norm_num) t e)

theorem tab_zero (h : Critical b c) (a d e q : Fin 3) :
    |∑ k ∈ range 23, t20 realO KR (PR b c (k + 1)) a d + m2 realO tabs.l tabs.e (XR b c) 0 a d -
      tb tabs.t2 (3 * a + d)| ≤ eps ∧
    |∑ k ∈ range 23, t30 realO KR (PR b c (k + 1)) a d e - m3 realO tabs.l 0 a d e - tb tabs.t3 (9 * a + (3 * d + e))| ≤ eps ∧
    |∑ k ∈ range 23, t40 realO KR (PR b c (k + 1)) a q d e + KR.qt * etO realO tabs.e 0 * dd realO KR a q d e -
      tb tabs.t4 (27 * a + (9 * q + (3 * d + e)))| ≤ eps := by
  have c0 := tab0_ok
  rw [check0, forceC_eq, forceX_eq, withP_eq] at c0
  have hx := sel_rel (vec_rel (near_rel h).1 (near_rel h).2)
  have hc := cst_rel (p := pr) (B := bi)
  have t := allB3 (allB3 c0 a) d
  rw [Bool.and_eq_true] at t
  have t2 := allB3 t.2 e
  rw [Bool.and_eq_true] at t2
  have t3 := allB3 t2.2 q
  refine ⟨inT_sound (by norm_num [pr]) rfl t.1 ?_, inT_sound (by norm_num [pr]) rfl t2.1 ?_,
    inT_sound (by norm_num [pr]) rfl t3 ?_⟩
  · exact o_add (o_sumL hx (fun P Q hp => o_t20 hc hp _ _) 23) (o_m2 hx _ _ _ _ _)
  · exact o_sub (o_sumL hx (fun P Q hp => o_t30 hc hp _ _ _) 23) (o_m3 _ _ _ _ _)
  · exact o_add (o_sumL hx (fun P Q hp => o_t40 hc hp _ _ _ _) 23) (o_mul (o_mul hc.qt (o_et _ _)) (o_dd hc _ _ _ _))

theorem tab_site (h : Critical b c) {k : ℕ} (hk : k < 23) (a d e q : Fin 3) :
    |t2h realO KR (PR b c (k + 1)) (k + 1) a d + m2 realO tabs.l tabs.e (XR b c) (k + 1) a d -
      tb tabs.t2 (9 * (k + 1) + (3 * a + d))| ≤ eps ∧
    |t3h realO KR (PR b c (k + 1)) (k + 1) a d e - m3 realO tabs.l (k + 1) a d e -
      tb tabs.t3 (27 * (k + 1) + (9 * a + (3 * d + e)))| ≤ eps ∧
    |t4h realO KR (PR b c (k + 1)) (k + 1) a q d e - tb tabs.t4 (81 * (k + 1) + (27 * a + (9 * q + (3 * d + e))))| ≤ eps ∧
    |t4s realO KR (PR b c (k + 1)) (k + 1) a q d e + KR.qt * etO realO tabs.e (k + 1) * (dl realO a q * dl realO d e) -
      tb tabs.t5 (81 * (k + 1) + (27 * a + (9 * q + (3 * d + e))))| ≤ eps := by
  have hx := sel_rel (vec_rel (near_rel h).1 (near_rel h).2)
  have hc := cst_rel (p := pr) (B := bi)
  have c0 : tabsH (ballO pr bi) pr bi (cst (ballO pr bi)) tabs
      (sel (vec (ballO pr bi) nearB nearC 0) (vec (ballO pr bi) nearB nearC 1) (vec (ballO pr bi) nearB nearC 2)) (k + 1)
      (pdO (ballO pr bi) (sel (vec (ballO pr bi) nearB nearC 0) (vec (ballO pr bi) nearB nearC 1)
        (vec (ballO pr bi) nearB nearC 2)) (k + 1)) = true := by
    have go {lo n : ℕ} (w : checkH pr bi tabs nearB nearC lo n = true) (l1 : lo ≤ k) (l2 : k < lo + n) := by
      rw [checkH, forceC_eq, forceX_eq] at w
      have t := allB_sound w (k := k - lo) (by omega)
      rw [frcN_eq, forceP_eq, show Nat.add (Nat.add lo (k - lo)) 1 = k + 1 by simp; omega] at t
      exact t
    rcases lt_or_ge k 8 with g | g
    · exact go tabA_ok (by omega) (by omega)
    rcases lt_or_ge k 16 with g' | g'
    · exact go tabB_ok (by omega) (by omega)
    · exact go tabC_ok (by omega) (by omega)
  have hp := pd_rel hx (k + 1)
  have t := allB3 (allB3 c0 a) d
  rw [Bool.and_eq_true] at t
  have t2 := allB3 t.2 e
  rw [Bool.and_eq_true] at t2
  have t3 := allB3 t2.2 q
  rw [Bool.and_eq_true] at t3
  refine ⟨inT_sound (by norm_num [pr]) rfl t.1 ?_, inT_sound (by norm_num [pr]) rfl t2.1 ?_,
    inT_sound (by norm_num [pr]) rfl t3.1 ?_, inT_sound (by norm_num [pr]) rfl t3.2 ?_⟩
  · exact o_add (o_t2h hc hp _ _ _) (o_m2 hx _ _ _ _ _)
  · exact o_sub (o_t3h hc hp _ _ _ _) (o_m3 _ _ _ _ _)
  · exact o_t4h hc hp _ _ _ _ _
  · exact o_add (o_t4s hc hp _ _ _ _ _) (o_mul (o_mul hc.qt (o_et _ _)) (o_mul (o_dl _ _) (o_dl _ _)))

end
end P24.Ref
