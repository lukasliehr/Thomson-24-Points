import P24.RefKernel
import CAP.Interval.Ball
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The jets of `P24/RefKernel.lean` over the real numbers: they contain the derivatives, and the balls contain them. -/

namespace P24.Ref
open CAP CAP.Interval
noncomputable section

def realO : Ops ℝ := ⟨fun n => (n : ℝ), (· + ·), (· - ·), (· * ·), (·⁻¹), Real.sqrt⟩

/-- The jet contains the derivatives of its components of order at most one, along every curve. -/
def Smooth (f : ℝ → ℝ → J ℝ) (a b : ℝ) : Prop :=
  ∀ (α β : ℝ → ℝ) (d e s : ℝ), α s = a → β s = b → HasDerivAt α d s → HasDerivAt β e s →
    HasDerivAt (fun t => (f (α t) (β t)).v) ((f a b).x * d + (f a b).y * e) s ∧
    HasDerivAt (fun t => (f (α t) (β t)).x) ((f a b).xx * d + (f a b).xy * e) s ∧
    HasDerivAt (fun t => (f (α t) (β t)).y) ((f a b).xy * d + (f a b).yy * e) s

variable {f g : ℝ → ℝ → J ℝ} {a b : ℝ}

theorem smooth_cst (c : ℝ) : Smooth (fun _ _ => jcst realO c) a b := by
  intro α β d e s _ _ _ _
  refine ⟨?_, ?_, ?_⟩ <;>
    exact (hasDerivAt_const s _).congr_deriv (by simp [jcst, realO])

theorem smooth_varA : Smooth (fun a _ => jvarA realO a) a b := by
  intro α β d e s _ _ h _
  refine ⟨h.congr_deriv (by simp [jvarA, realO]), ?_, ?_⟩ <;>
    exact (hasDerivAt_const s _).congr_deriv (by simp [jvarA, realO])

theorem smooth_varB : Smooth (fun _ b => jvarB realO b) a b := by
  intro α β d e s _ _ _ h
  refine ⟨h.congr_deriv (by simp [jvarB, realO]), ?_, ?_⟩ <;>
    exact (hasDerivAt_const s _).congr_deriv (by simp [jvarB, realO])

theorem Smooth.add (hf : Smooth f a b) (hg : Smooth g a b) :
    Smooth (fun a b => jadd realO (f a b) (g a b)) a b := by
  intro α β d e s ha hb h k
  obtain ⟨f1, f2, f3⟩ := hf α β d e s ha hb h k
  obtain ⟨g1, g2, g3⟩ := hg α β d e s ha hb h k
  exact ⟨(f1.fun_add g1).congr_deriv (by simp only [jadd, realO]; ring),
    (f2.fun_add g2).congr_deriv (by simp only [jadd, realO]; ring),
    (f3.fun_add g3).congr_deriv (by simp only [jadd, realO]; ring)⟩

theorem Smooth.sub (hf : Smooth f a b) (hg : Smooth g a b) :
    Smooth (fun a b => jsub realO (f a b) (g a b)) a b := by
  intro α β d e s ha hb h k
  obtain ⟨f1, f2, f3⟩ := hf α β d e s ha hb h k
  obtain ⟨g1, g2, g3⟩ := hg α β d e s ha hb h k
  exact ⟨(f1.fun_sub g1).congr_deriv (by simp only [jsub, realO]; ring),
    (f2.fun_sub g2).congr_deriv (by simp only [jsub, realO]; ring),
    (f3.fun_sub g3).congr_deriv (by simp only [jsub, realO]; ring)⟩

theorem Smooth.mul (hf : Smooth f a b) (hg : Smooth g a b) :
    Smooth (fun a b => jmul realO (f a b) (g a b)) a b := by
  intro α β d e s ha hb h k
  obtain ⟨f1, f2, f3⟩ := hf α β d e s ha hb h k
  obtain ⟨g1, g2, g3⟩ := hg α β d e s ha hb h k
  refine ⟨(f1.fun_mul g1).congr_deriv ?_, ((f2.fun_mul g1).fun_add (f1.fun_mul g2)).congr_deriv ?_,
    ((f3.fun_mul g1).fun_add (f1.fun_mul g3)).congr_deriv ?_⟩ <;>
  · simp only [ha, hb, jmul, realO, Nat.cast_ofNat]
    ring

theorem Smooth.inv (hf : Smooth f a b) (h0 : (f a b).v ≠ 0) :
    Smooth (fun a b => jinv realO (f a b)) a b := by
  intro α β d e s ha hb h k
  obtain ⟨f1, f2, f3⟩ := hf α β d e s ha hb h k
  have h0' : (f (α s) (β s)).v ≠ 0 := by rw [ha, hb]; exact h0
  have i1 := f1.fun_inv h0'
  have z (t : ℝ → ℝ) (t' : ℝ) (ht : HasDerivAt t t' s) :=
    (hasDerivAt_const s ((0 : ℕ) : ℝ)).fun_sub (ht.fun_mul (i1.fun_mul i1))
  refine ⟨i1.congr_deriv ?_, (z _ _ f2).congr_deriv ?_, (z _ _ f3).congr_deriv ?_⟩ <;>
  · simp only [ha, hb, jinv, jinvAux, realO, Nat.cast_ofNat, Nat.cast_zero]
    field_simp
    ring

theorem Smooth.sqrt (hf : Smooth f a b) (h0 : 0 < (f a b).v) :
    Smooth (fun a b => jsqrt realO (f a b)) a b := by
  intro α β d e s ha hb h k
  obtain ⟨f1, f2, f3⟩ := hf α β d e s ha hb h k
  have h0' : (f (α s) (β s)).v ≠ 0 := by rw [ha, hb]; exact h0.ne'
  have r0 : Real.sqrt (f a b).v ≠ 0 := (Real.sqrt_pos.mpr h0).ne'
  have i1 := f1.sqrt h0'
  have i2 := (i1.const_mul ((2 : ℕ) : ℝ)).fun_inv (by rw [ha, hb]; simpa using r0)
  refine ⟨i1.congr_deriv ?_, (f2.fun_mul i2).congr_deriv ?_, (f3.fun_mul i2).congr_deriv ?_⟩ <;>
  · simp only [ha, hb, jsqrt, jsqrtAux, realO, Nat.cast_ofNat]
    field_simp
    try ring

/-! ## Balls -/

theorem frcB_eq {β : Type} (x : Ball) (F : Ball → β) : frcB x F = F x := by
  obtain ⟨b, r, f⟩ := x
  cases f <;> rfl

theorem jforce_eq (u : J Ball) : jforce u = u := by simp only [jforce, frcB_eq]

variable {p B : ℕ}

theorem fenc_nat (n : ℕ) : FEnc p B ((ballO p B).nat n) (n : ℝ) := by
  intro _
  have h := nat_sound p B n
  rw [← Nat.shiftLeft_eq] at h
  exact h

/-- The balls contain the jet. -/
structure JRel (p B : ℕ) (u : J Ball) (w : J ℝ) : Prop where
  v : FEnc p B u.v w.v
  x : FEnc p B u.x w.x
  y : FEnc p B u.y w.y
  xx : FEnc p B u.xx w.xx
  xy : FEnc p B u.xy w.xy
  yy : FEnc p B u.yy w.yy

/-- The balls contain the jet, and an accepted value implies that the jet contains the derivatives. -/
structure Has (p B : ℕ) (u : J Ball) (f : ℝ → ℝ → J ℝ) (a b : ℝ) : Prop where
  rel : JRel p B u (f a b)
  smooth : u.v.2.2 = true → Smooth f a b

variable {u w : J Ball}

theorem has_cst {c : Ball} {r : ℝ} (h : FEnc p B c r) :
    Has p B (jcst (ballO p B) c) (fun _ _ => jcst realO r) a b :=
  ⟨⟨h, fenc_nat 0, fenc_nat 0, fenc_nat 0, fenc_nat 0, fenc_nat 0⟩, fun _ => smooth_cst r⟩

theorem has_nat (n : ℕ) : Has p B (jnat (ballO p B) n) (fun _ _ => jnat realO n) a b := has_cst (fenc_nat n)

theorem has_varA {c : Ball} (h : FEnc p B c a) : Has p B (jvarA (ballO p B) c) (fun a _ => jvarA realO a) a b :=
  ⟨⟨h, fenc_nat 1, fenc_nat 0, fenc_nat 0, fenc_nat 0, fenc_nat 0⟩, fun _ => smooth_varA⟩

theorem has_varB {c : Ball} (h : FEnc p B c b) : Has p B (jvarB (ballO p B) c) (fun _ b => jvarB realO b) a b :=
  ⟨⟨h, fenc_nat 0, fenc_nat 1, fenc_nat 0, fenc_nat 0, fenc_nat 0⟩, fun _ => smooth_varB⟩

theorem Has.add (h : Has p B u f a b) (k : Has p B w g a b) :
    Has p B (jadd (ballO p B) u w) (fun a b => jadd realO (f a b) (g a b)) a b :=
  ⟨⟨fadd_sound h.rel.v k.rel.v, fadd_sound h.rel.x k.rel.x, fadd_sound h.rel.y k.rel.y,
    fadd_sound h.rel.xx k.rel.xx, fadd_sound h.rel.xy k.rel.xy, fadd_sound h.rel.yy k.rel.yy⟩,
   fun t => (h.smooth (fadd_flag t).1).add (k.smooth (fadd_flag t).2)⟩

theorem Has.sub (h : Has p B u f a b) (k : Has p B w g a b) :
    Has p B (jsub (ballO p B) u w) (fun a b => jsub realO (f a b) (g a b)) a b :=
  ⟨⟨fsub_sound h.rel.v k.rel.v, fsub_sound h.rel.x k.rel.x, fsub_sound h.rel.y k.rel.y,
    fsub_sound h.rel.xx k.rel.xx, fsub_sound h.rel.xy k.rel.xy, fsub_sound h.rel.yy k.rel.yy⟩,
   fun t => (h.smooth (fsub_flag t).1).sub (k.smooth (fsub_flag t).2)⟩

theorem Has.mul (h : Has p B u f a b) (k : Has p B w g a b) :
    Has p B (jmul (ballO p B) u w) (fun a b => jmul realO (f a b) (g a b)) a b :=
  let two := fenc_nat (p := p) (B := B) 2
  ⟨⟨fmul_sound h.rel.v k.rel.v,
    fadd_sound (fmul_sound h.rel.x k.rel.v) (fmul_sound h.rel.v k.rel.x),
    fadd_sound (fmul_sound h.rel.y k.rel.v) (fmul_sound h.rel.v k.rel.y),
    fadd_sound (fadd_sound (fmul_sound h.rel.xx k.rel.v) (fmul_sound two (fmul_sound h.rel.x k.rel.x)))
      (fmul_sound h.rel.v k.rel.xx),
    fadd_sound (fadd_sound (fmul_sound h.rel.xy k.rel.v) (fadd_sound (fmul_sound h.rel.x k.rel.y)
      (fmul_sound h.rel.y k.rel.x))) (fmul_sound h.rel.v k.rel.xy),
    fadd_sound (fadd_sound (fmul_sound h.rel.yy k.rel.v) (fmul_sound two (fmul_sound h.rel.y k.rel.y)))
      (fmul_sound h.rel.v k.rel.yy)⟩,
   fun t => (h.smooth (fmul_flag t).1).mul (k.smooth (fmul_flag t).2)⟩

theorem Has.inv (h : Has p B u f a b) :
    Has p B (jinv (ballO p B) u) (fun a b => jinv realO (f a b)) a b :=
  let two := fenc_nat (p := p) (B := B) 2
  let zero := fenc_nat (p := p) (B := B) 0
  let w := finv_sound h.rel.v
  let s := fmul_sound w w
  let r := fmul_sound s w
  ⟨⟨w, fsub_sound zero (fmul_sound h.rel.x s), fsub_sound zero (fmul_sound h.rel.y s),
    fsub_sound (fmul_sound two (fmul_sound (fmul_sound h.rel.x h.rel.x) r)) (fmul_sound h.rel.xx s),
    fsub_sound (fmul_sound two (fmul_sound (fmul_sound h.rel.x h.rel.y) r)) (fmul_sound h.rel.xy s),
    fsub_sound (fmul_sound two (fmul_sound (fmul_sound h.rel.y h.rel.y) r)) (fmul_sound h.rel.yy s)⟩,
   fun t => (h.smooth (withFlag_ok t).2).inv (finv_ne_zero h.rel.v t)⟩

theorem Has.sqrt (h : Has p B u f a b) :
    Has p B (jsqrt (ballO p B) u) (fun a b => jsqrt realO (f a b)) a b :=
  let two := fenc_nat (p := p) (B := B) 2
  let s : FEnc p B ((ballO p B).sqrt u.v) (Real.sqrt (f a b).v) := fsqrt_sound h.rel.v
  let w := finv_sound (fmul_sound two s)
  let z := fmul_sound two (fmul_sound w w)
  ⟨⟨s, fmul_sound h.rel.x w, fmul_sound h.rel.y w,
    fsub_sound (fmul_sound h.rel.xx w) (fmul_sound z (fmul_sound h.rel.x (fmul_sound h.rel.x w))),
    fsub_sound (fmul_sound h.rel.xy w) (fmul_sound z (fmul_sound h.rel.x (fmul_sound h.rel.y w))),
    fsub_sound (fmul_sound h.rel.yy w) (fmul_sound z (fmul_sound h.rel.y (fmul_sound h.rel.y w)))⟩,
   fun t => (h.smooth (withFlag_ok t).2).sqrt (fsqrt_pos h.rel.v t)⟩

theorem Has.force (h : Has p B u f a b) : Has p B (jforce u) f a b := (jforce_eq u).symm ▸ h

theorem has_cond (q : Bool) (h : Has p B u f a b) (k : Has p B w g a b) :
    Has p B (cond q u w) (fun a b => cond q (f a b) (g a b)) a b := by cases q <;> assumption

/-! ## The energy -/

section
variable {x y : Ball}

theorem has_x (hx : FEnc p B x a) (hy : FEnc p B y b) (k : ℕ) :
    Has p B (jx (ballO p B) x y k) (fun a b => jx realO a b k) a b :=
  has_cond _ (has_nat 1) <| has_cond _ (has_varA (b := b) hx) (has_varB (a := a) hy)

theorem has_norm (hx : FEnc p B x a) (hy : FEnc p B y b) :
    Has p B (jnorm (ballO p B) x y) (fun a b => jnorm realO a b) a b :=
  have va := has_varA (b := b) hx
  have vb := has_varB (a := a) hy
  (has_nat 1).add ((va.mul va).add (vb.mul vb))

theorem Has.sgn (h : Has p B u f a b) (s : Bool) :
    Has p B (jsgn (ballO p B) s u) (fun a b => jsgn realO s (f a b)) a b := has_cond s ((has_nat 0).sub h) h

theorem has_quad (hx : FEnc p B x a) (hy : FEnc p B y b) (h : ℕ) :
    Has p B (bquad (ballO p B) x y h) (fun a b => jquad realO a b h) a b :=
  have t (i : ℕ) := (((has_x hx hy i).mul (has_x hx hy (ix h i))).sgn (neg h i)).force
  ((t 0).add ((t 1).add (t 2)).force).force

theorem has_term (hx : FEnc p B x a) (hy : FEnc p B y b) (h : ℕ) :
    Has p B (bterm (ballO p B) x y (binv (ballO p B) x y) h) (fun a b => jterm realO a b h) a b :=
  ((has_nat 2).sub ((has_nat 2).mul ((has_quad hx hy h).mul (has_norm hx hy).force.inv.force).force).force).force.sqrt.force.inv.force

theorem has_sum {t : ℕ → J Ball} {s : ℝ → ℝ → ℕ → J ℝ} (h : ∀ k, Has p B (t k) (fun a b => s a b k) a b) (n : ℕ) :
    Has p B (bsum (ballO p B) t n) (fun a b => jsum realO (s a b) n) a b := by
  induction n with
  | zero => exact has_nat 0
  | succ n ih => exact (ih.add (h n)).force

theorem frcN_eq {α : Type} (v : ℕ) (F : ℕ → α) : frcN v F = F v := by
  cases v <;> exact Eq.trans rfl rfl

theorem has_energy (hx : FEnc p B x a) (hy : FEnc p B y b) :
    Has p B (benergy (ballO p B) x y) (fun a b => jenergy realO a b) a b :=
  ((has_nat 12).mul (has_sum (s := fun a b k => jterm realO a b (Nat.add k 1)) (fun k => has_term hx hy (Nat.add k 1)) 23)).force
end

/-! ## Tests -/

theorem ltQ_sound {x : Ball} {r : ℝ} {n d : ℕ} (hd : 0 < d) (h : ltQ p B x n d = true) (hx : FEnc p B x r) :
    r < n / d := by
  rw [ltQ, Bool.and_eq_true] at h
  have hx := hx h.1
  have h2 : d * (x.1 + x.2.1) < d * B + n * 2 ^ p := by
    have := h.2; rw [Nat.blt_eq] at this; rw [← Nat.shiftLeft_eq]; exact this
  have h3 : (d : ℝ) * (x.1 + x.2.1) < d * B + n * 2 ^ p := by exact_mod_cast h2
  unfold Enc at hx
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  have := mul_le_mul_of_nonneg_left (abs_le.mp hx).2 hd'.le
  rw [lt_div_iff₀ hd']
  refine lt_of_mul_lt_mul_right ?_ hp.le
  linarith only [this, h3]

theorem gtQ_sound {x : Ball} {r : ℝ} {n d : ℕ} (hd : 0 < d) (h : gtQ p B x n d = true) (hx : FEnc p B x r) :
    (n : ℝ) / d < r := by
  rw [gtQ, Bool.and_eq_true] at h
  have hx := hx h.1
  have h2 : d * B + n * 2 ^ p + d * x.2.1 < d * x.1 := by
    have := h.2; rw [Nat.blt_eq] at this; rw [← Nat.shiftLeft_eq]; exact this
  have h3 : (d : ℝ) * B + n * 2 ^ p + d * x.2.1 < d * x.1 := by exact_mod_cast h2
  unfold Enc at hx
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  have := mul_le_mul_of_nonneg_left (abs_le.mp hx).1 hd'.le
  rw [div_lt_iff₀ hd']
  refine lt_of_mul_lt_mul_right ?_ hp.le
  linarith only [this, h3]

theorem absQ_sound {x : Ball} {r : ℝ} {n d : ℕ} (hd : 0 < d) (h : absQ p B x n d = true) (hx : FEnc p B x r) :
    |r| < n / d := by
  rw [absQ, Bool.and_eq_true] at h
  have z : FEnc p B (Nat.add B 0, 0, true) (0 : ℝ) := by
    have h := fenc_nat (p := p) (B := B) 0
    rw [Nat.cast_zero] at h
    have e : (ballO p B).nat 0 = (Nat.add B 0, 0, true) :=
      congrArg (fun k => ((Nat.add B k, 0, true) : Ball)) (Nat.zero_shiftLeft p)
    exact e ▸ h
  have h1 := ltQ_sound hd h.1 hx
  have h2 := ltQ_sound hd h.2 (fsub_sound z hx)
  exact abs_lt.mpr ⟨by linarith only [h2], h1⟩

theorem allB_sound {n : ℕ} {f : ℕ → Bool} (h : allB n f = true) {k : ℕ} (hk : k < n) : f k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : (allB n f && f n) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact ih h'.1 hk
    · exact h'.2

end
end P24.Ref
