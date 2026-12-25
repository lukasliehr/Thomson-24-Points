import P24.TermPair
import P24.TermSum
import P24.TermLeg

/-! # From the finite certificate to the energy bound

`Cert` is the shape of the certificate, `Cert.Valid` the list of the finite checks.  `Cert.bound` is the resulting
inequality for all configurations with `Good`. -/

noncomputable section
namespace P24.Term
open Finset
open scoped RealInnerProductSpace

/-! ## Scenarios -/
abbrev Role := Fin 6
/-- the role of the other diagonal of a quadrilateral -/
def flp (q : Role) : Role := ![1, 0, 3, 2, 5, 4] q
/-- the role of the diagonal at a point, and the choices of the three orbits with quotas -/
abbrev St := Role × Bool × Bool × Bool

def jlo (q : Role) : ℤ := ![-2049, 5400, -2049, 5400, -2049, 4112] q
def jhi (q : Role) : ℤ := ![5090, 8110, 5160, 5420, 5210, 5400] q
/-- bounds of the products in the triples -/
def lo1 (q : Role) (a : Label) : ℤ := if a = 1 then jlo q else loT a
def hi1 (q : Role) (a : Label) : ℤ := if a = 1 then jhi q else hiT a
/-- bounds of the products in the pairs -/
def lo2 (σ : St) (a : Label) : ℤ := if a = 1 then jlo σ.1 else if a = 13 ∧ σ.2.1 = false then -5460 else loT a
def hi2 (σ : St) (a : Label) : ℤ :=
  if a = 1 then jhi σ.1 else if a = 13 ∧ σ.2.1 = true then 2510 else if a = 9 ∧ σ.2.2.1 = true then 4860 else
    if a = 14 ∧ σ.2.2.2 = true then 4860 else hiT a

/-- representative of the quadrilateral of a point; `true` for the ends of the other diagonal -/
def qrep (g : Label) : Label := ![0, 0, 2, 2, 0, 0, 2, 2, 8, 8, 10, 10, 12, 12, 14, 14, 8, 8, 10, 10, 12, 12, 14, 14] g
def qty (g : Label) : Bool := decide (qrep g ≠ g ∧ mu (qrep g) 1 ≠ g)

theorem q_one : ∀ g, qrep (mu g 1) = qrep g ∧ qty (mu g 1) = qty g := by decide +kernel
theorem q_four : ∀ g, qrep (mu g 4) = qrep g ∧ qty (mu g 4) = !qty g := by decide +kernel
theorem q_five : ∀ g, qrep (mu g 5) = qrep g ∧ qty (mu g 5) = !qty g := by decide +kernel
theorem q_false : ∀ g, qty g = false → g = qrep g ∨ g = mu (qrep g) 1 := by decide +kernel
theorem q_true : ∀ g, qty g = true → g = mu (qrep g) 4 ∨ g = mu (qrep g) 5 := by decide +kernel
theorem mu_11 : ∀ g, mu (mu g 1) 1 = g := by decide +kernel
theorem mu_41 : ∀ g, mu (mu g 4) 1 = mu g 5 := by decide +kernel
theorem mu_51 : ∀ g, mu (mu g 5) 1 = mu g 4 := by decide +kernel
theorem flp_flp : ∀ q, flp (flp q) = q := by decide +kernel

theorem lows {Z : Config} (h : Good Z) (g a : Label) (ha : a ≠ 0) (c : ℤ) (hc : loT a = c) :
    (c : ℝ) / 10000 ≤ ⟪Z g, Z (mu g a)⟫ := hc ▸ h.low g a ha
theorem highs {Z : Config} (h : Good Z) (g a : Label) (ha : a ≠ 0) (c : ℤ) (hc : hiT a = c) :
    ⟪Z g, Z (mu g a)⟫ ≤ (c : ℝ) / 10000 := hc ▸ h.high g a ha

/-- the state of every point -/
theorem states {Z : Config} (h : Good Z) : ∃ st : Label → St,
    (∀ g, (jlo (st g).1 : ℝ) / 10000 ≤ ⟪Z g, Z (mu g 1)⟫ ∧ ⟪Z g, Z (mu g 1)⟫ ≤ (jhi (st g).1 : ℝ) / 10000) ∧
    (∀ g a, a ≠ 0 → (lo2 (st g) a : ℝ) / 10000 ≤ ⟪Z g, Z (mu g a)⟫ ∧ ⟪Z g, Z (mu g a)⟫ ≤ (hi2 (st g) a : ℝ) / 10000) ∧
    (∀ g, (st (mu g 1)).1 = (st g).1) ∧ (∀ g, (st (mu g 4)).1 = flp (st g).1) ∧ (∀ g, (st (mu g 5)).1 = flp (st g).1) ∧
    (∀ d : ℝ, ∑ g, (if (st g).2.1 = true then d else -d) = 0) ∧ (∀ d : ℝ, ∑ g, (if (st g).2.2.1 = true then d else -d) = 0) ∧
    ∀ d : ℝ, ∑ g, (if (st g).2.2.2 = true then d else -d) = 0 := by
  let In (q : Role) (g : Label) : Prop :=
    (jlo q : ℝ) / 10000 ≤ ⟪Z g, Z (mu g 1)⟫ ∧ ⟪Z g, Z (mu g 1)⟫ ≤ (jhi q : ℝ) / 10000
  have role : ∀ g, ∃ q, In q g ∧ In (flp q) (mu g 4) := by
    intro g
    have l1 := lows h g 1 (by decide) (-2049) rfl
    have h1 := highs h g 1 (by decide) 8110 rfl
    have l2 := lows h (mu g 4) 1 (by decide) (-2049) rfl
    have h2 := highs h (mu g 4) 1 (by decide) 8110 rfl
    have hd := h.diag g
    have e : ⟪Z (mu g 4), Z (mu g 5)⟫ = ⟪Z (mu g 4), Z (mu (mu g 4) 1)⟫ := by rw [mu_41]
    rw [e] at hd
    have mk : ∀ (q : Role) (g : Label) (l h : ℤ), jlo q = l → jhi q = h → (l : ℝ) / 10000 ≤ ⟪Z g, Z (mu g 1)⟫ →
        ⟪Z g, Z (mu g 1)⟫ ≤ (h : ℝ) / 10000 → In q g := by
      rintro q g l h rfl rfl h1 h2; exact ⟨h1, h2⟩
    push_cast at l1 h1 l2 h2
    rcases hd with (hd | hd | hd) | (hd | hd | hd)
    · exact ⟨0, mk _ _ (-2049) 5090 rfl rfl (by push_cast; linarith) (by push_cast; linarith [hd.1]),
        mk _ _ 5400 8110 rfl rfl (by push_cast; linarith [hd.2]) (by push_cast; linarith)⟩
    · exact ⟨2, mk _ _ (-2049) 5160 rfl rfl (by push_cast; linarith) (by push_cast; linarith [hd.1]),
        mk _ _ 5400 5420 rfl rfl (by push_cast; linarith [hd.2.1]) (by push_cast; linarith [hd.2.2])⟩
    · exact ⟨4, mk _ _ (-2049) 5210 rfl rfl (by push_cast; linarith) (by push_cast; linarith [hd.1]),
        mk _ _ 4112 5400 rfl rfl (by push_cast; linarith [hd.2.1]) (by push_cast; linarith [hd.2.2])⟩
    · exact ⟨1, mk _ _ 5400 8110 rfl rfl (by push_cast; linarith [hd.2]) (by push_cast; linarith),
        mk _ _ (-2049) 5090 rfl rfl (by push_cast; linarith) (by push_cast; linarith [hd.1])⟩
    · exact ⟨3, mk _ _ 5400 5420 rfl rfl (by push_cast; linarith [hd.2.1]) (by push_cast; linarith [hd.2.2]),
        mk _ _ (-2049) 5160 rfl rfl (by push_cast; linarith) (by push_cast; linarith [hd.1])⟩
    · exact ⟨5, mk _ _ 4112 5400 rfl rfl (by push_cast; linarith [hd.2.1]) (by push_cast; linarith [hd.2.2]),
        mk _ _ (-2049) 5210 rfl rfl (by push_cast; linarith) (by push_cast; linarith [hd.1])⟩
  choose q hq using role
  have In1 : ∀ r g, In r g → In r (mu g 1) := by
    intro r g hr
    simp only [In] at hr ⊢
    rwa [mu_11, real_inner_comm]
  obtain ⟨s1, c1, i1, o1⟩ := h.far
  obtain ⟨s2, c2, i2⟩ := h.mid9
  obtain ⟨s3, c3, i3⟩ := h.mid14
  have quota : ∀ (s : Finset Label), s.card = 12 → ∀ d : ℝ, ∑ g, (if decide (g ∈ s) = true then d else -d) = 0 := by
    intro s hs d
    simp only [decide_eq_true_eq]
    rw [sum_ite, sum_const, sum_const, filter_mem_eq_inter, univ_inter, filter_not, filter_mem_eq_inter, univ_inter,
      card_sdiff_of_subset (subset_univ s), hs, show (univ : Finset Label).card = 24 from rfl]
    simp
  let st : Label → St := fun g =>
    (if qty g = true then flp (q (qrep g)) else q (qrep g), decide (g ∈ s1), decide (g ∈ s2), decide (g ∈ s3))
  have hr : ∀ g, In (st g).1 g := by
    intro g
    simp only [st]
    obtain ⟨k1, k2⟩ := hq (qrep g)
    cases hg : qty g with
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rcases q_false g hg with e | e
      · rw [← e] at k1 ⊢; exact k1
      · have := In1 _ _ k1
        rwa [← e] at this
    | true =>
      simp only [if_true]
      rcases q_true g hg with e | e
      · rwa [← e] at k2
      · have := In1 _ _ k2
        rwa [mu_41, ← e] at this
  refine ⟨st, hr, ?_, ?_, ?_, ?_, quota s1 c1, quota s2 c2, quota s3 c3⟩
  · intro g a ha
    unfold lo2 hi2
    by_cases a1 : a = 1
    · subst a1; exact hr g
    rw [if_neg a1, if_neg a1]
    constructor
    · split_ifs with c
      · obtain ⟨rfl, hg⟩ := c
        have := o1 g (by simpa [st] using hg)
        push_cast; linarith
      · exact h.low g a ha
    · split_ifs with c c c
      · obtain ⟨rfl, hg⟩ := c
        have := i1 g (by simpa [st] using hg)
        push_cast; linarith
      · obtain ⟨rfl, hg⟩ := c
        have := i2 g (by simpa [st] using hg)
        push_cast; linarith
      · obtain ⟨rfl, hg⟩ := c
        have := i3 g (by simpa [st] using hg)
        push_cast; linarith
      · exact h.high g a ha
  · intro g; simp only [st]; rw [(q_one g).1, (q_one g).2]
  · intro g; simp only [st]; rw [(q_four g).1, (q_four g).2]; cases qty g <;> simp [flp_flp]
  · intro g; simp only [st]; rw [(q_five g).1, (q_five g).2]; cases qty g <;> simp [flp_flp]

/-! ## Boxes -/
/-- the box of a product contains the interval `[lo, hi] / 10000` -/
def Bx.Cov (b : Bx) (m : ℕ) (lo hi : ℤ) : Prop :=
  ((b.cp : ℤ) - b.cn - b.r) * 10000 ≤ 2 ^ m * lo ∧ 2 ^ m * hi ≤ ((b.cp : ℤ) - b.cn + b.r) * 10000
/-- the box of a distance contains the distances for products in `[lo, hi] / 10000` -/
def Bx.CovS (b : Bx) (m : ℕ) (lo hi : ℤ) : Prop :=
  0 ≤ (b.cp : ℤ) - b.cn + b.r ∧ (2 ^ m) ^ 2 * (20000 - 2 * lo) ≤ ((b.cp : ℤ) - b.cn + b.r) ^ 2 * 10000 ∧
    ((b.cp : ℤ) - b.cn - b.r) ^ 2 * 10000 ≤ (2 ^ m) ^ 2 * (20000 - 2 * hi)
instance (b : Bx) (m : ℕ) (lo hi : ℤ) : Decidable (b.Cov m lo hi) := by unfold Bx.Cov; infer_instance
instance (b : Bx) (m : ℕ) (lo hi : ℤ) : Decidable (b.CovS m lo hi) := by unfold Bx.CovS; infer_instance

theorem Bx.Cov.mem {b : Bx} {m : ℕ} {lo hi : ℤ} (h : b.Cov m lo hi) {u : ℝ} (h1 : (lo : ℝ) / 10000 ≤ u)
    (h2 : u ≤ (hi : ℝ) / 10000) : b.mem m u := by
  obtain ⟨a1, a2⟩ := h
  have b1 : (((b.cp : ℤ) - b.cn - b.r) * 10000 : ℝ) ≤ 2 ^ m * lo := by exact_mod_cast a1
  have b2 : (2 ^ m * hi : ℝ) ≤ ((b.cp : ℤ) - b.cn + b.r) * 10000 := by exact_mod_cast a2
  have p : (0 : ℝ) < 2 ^ m := by positivity
  have c1 := mul_le_mul_of_nonneg_left h1 p.le
  have c2 := mul_le_mul_of_nonneg_left h2 p.le
  push_cast at b1 b2
  constructor <;> linarith

theorem Bx.CovS.mem {b : Bx} {m : ℕ} {lo hi : ℤ} (h : b.CovS m lo hi) {t s : ℝ} (hs : 0 < s) (ht : s ^ 2 = 2 - 2 * t)
    (h1 : (lo : ℝ) / 10000 ≤ t) (h2 : t ≤ (hi : ℝ) / 10000) : b.mem m s := by
  obtain ⟨a0, a1, a2⟩ := h
  have b0 : (0 : ℝ) ≤ (b.cp : ℝ) - b.cn + b.r := by exact_mod_cast a0
  have b1 : ((2 ^ m) ^ 2 * (20000 - 2 * lo) : ℝ) ≤ ((b.cp : ℝ) - b.cn + b.r) ^ 2 * 10000 := by exact_mod_cast a1
  have b2 : (((b.cp : ℝ) - b.cn - b.r) ^ 2 * 10000 : ℝ) ≤ (2 ^ m) ^ 2 * (20000 - 2 * hi) := by exact_mod_cast a2
  have p : (0 : ℝ) < (2 ^ m) ^ 2 := by positivity
  have c1 := mul_le_mul_of_nonneg_left h1 p.le
  have c2 := mul_le_mul_of_nonneg_left h2 p.le
  have e : (2 ^ m * s) ^ 2 = (2 ^ m) ^ 2 * (2 - 2 * t) := by rw [mul_pow, ht]
  have q : (0 : ℝ) ≤ 2 ^ m * s := by positivity
  exact ⟨le_of_abs_le (abs_le_of_sq_le_sq (by rw [e]; linarith) q), le_of_abs_le (abs_le_of_sq_le_sq (by rw [e]; linarith) b0)⟩

/-! ## The certificate -/
structure Cert where
  D : Dat
  g : Glob
  L3 : Lay
  w3 : ℕ
  L1 : Lay1
  w1 : ℕ
  tri : ℕ → Tri
  pr : ℕ → Pr
  /-- number of the share of the pair `(0, a)` in the triple `(0, a, b)`, by the role of `0` -/
  sn : Role → Label → Label → ℕ
  /-- representatives of the triples and witnesses that they are complete -/
  nT : ℕ
  A : ℕ → Label
  B : ℕ → Label
  cov : Label → Label → ℕ × Label × ℕ
  tix : Role → ℕ → ℕ
  /-- representatives of the pairs up to the order -/
  S : Label → Bool
  pix : St → Label → ℕ
  /-- square roots of the zonal matrices of degree `1, …, Lz` -/
  y : ℕ → Label → ℤ
  /-- constants of the loss -/
  K : ℤ
  w : Role → ℤ
  d1 : ℤ
  d2 : ℤ
  d3 : ℤ
  /-- the forces: number of the error polynomial of a label, the unit of the forces, a bound for the sum of the weights -/
  qe : Label → ℕ
  cF : ℕ
  bF : ℕ
  /-- unit of the area polynomials -/
  ua : ℕ
  /-- weights of the conditional forces -/
  cl : ℕ → ℕ := fun _ => 0
  /-- weights of the two ways to cut the quadrilaterals, in the unit of the areas: along the diagonal with the larger product and along the
  other one -/
  uL : ℕ
  uS : ℕ

/-- the pairs of sides whose angle is bounded in `P24.Area.claim_b` -/
def spP : List (Label × Label) := [(4, 8), (4, 16), (5, 12), (5, 16), (8, 12)]
def Spq (a b : Label) : Prop := (a = 4 ∧ (b = 8 ∨ b = 16)) ∨ (a = 5 ∧ (b = 12 ∨ b = 16)) ∨ (a = 8 ∧ b = 12)
instance (a b : Label) : Decidable (Spq a b) := by unfold Spq; infer_instance
theorem Spq.mem {a b : Label} (h : Spq a b) : (a, b) ∈ spP := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ <;> simp [spP]
/-- the role of a point seen along the label `a` -/
def rl (q : Role) (a : Label) : Role := if a = 4 ∨ a = 5 then flp q else q
/-- the quadrilaterals are cut along the longer product: the corners with the roles 0, 2, 4 -/
def wq (q : Role) : ℕ := if q = 0 ∨ q = 2 ∨ q = 4 then 6 else 0
/-- twelve times the weight of the area of a triangle at a corner of role `q` with the labels `a`, `b` -/
def Wn (q : Role) (a b : Label) : ℕ :=
  (if a = 4 then if b = 12 then 6 else 0 else 0) + (if a = 12 then if b = 4 then 6 else 0 else 0) +
  (if a = 12 then if b = 16 then 2 else 0 else 0) + (if a = 16 then if b = 12 then 2 else 0 else 0) +
  (if a = 4 then if b = 5 then wq q else 0 else 0) + (if a = 5 then if b = 4 then wq q else 0 else 0)
/-- the angle inequality of a triple belongs to its labels -/
def WFit (wt : ℕ) (a b : Label) : Prop :=
  (wt = 1 → Spq a b ∨ Spq b a) ∧ (wt = 2 → Spq (iv a) (mu (iv a) b) ∨ Spq (mu (iv a) b) (iv a)) ∧
    (wt = 3 → iv b = 5 ∧ mu (iv b) a = 4)
instance (wt : ℕ) (a b : Label) : Decidable (WFit wt a b) := by unfold WFit; infer_instance
/-- the intervals of the longer diagonal for the area polynomials 2, 3 -/
def dlo (ar : ℕ) : ℤ := match ar with | 2 => 5400 | _ => 4112
def dhi (ar : ℕ) : ℤ := match ar with | 2 => 8110 | _ => 5420
/-- the sum of the weights at the three corners of a triangle -/
def W3 (q : Role) (a b : Label) : ℕ := Wn q a b + Wn (rl q a) (iv a) (mu (iv a) b) + Wn (rl q b) (iv b) (mu (iv b) a)
/-- the area polynomial of a triple belongs to its labels; `W3 q` belongs to the cut along the larger product, `W3 (flp q)` to the other one -/
def AFit (q : Role) (ar : ℕ) (a b : Label) : Prop :=
  (ar = 0 ∧ W3 q a b = 0 ∧ W3 (flp q) a b = 0) ∨
  (ar = 1 ∧ (W3 q a b = 6 ∧ W3 (flp q) a b = 6) ∧ (5700 ≤ lo1 q a ∧ hi1 q a ≤ 8110) ∧ (5700 ≤ lo1 q b ∧ hi1 q b ≤ 8110) ∧
    5700 ≤ loT (mu (iv a) b) ∧ hiT (mu (iv a) b) ≤ 8110) ∨
  ((ar = 2 ∨ ar = 3) ∧ (W3 q a b = 6 ∧ W3 (flp q) a b = 0) ∧ (dlo ar ≤ lo1 q a ∧ hi1 q a ≤ dhi ar) ∧ (6000 ≤ lo1 q b ∧ hi1 q b ≤ 8110) ∧
    6000 ≤ loT (mu (iv a) b) ∧ hiT (mu (iv a) b) ≤ 8110) ∨
  (ar = 4 ∧ (W3 q a b = 0 ∧ W3 (flp q) a b = 6) ∧ (iv b = 5 ∧ mu (iv b) a = 4) ∧ (-2049 ≤ lo1 q a ∧ hi1 q a ≤ 5210) ∧
    (6000 ≤ lo1 q b ∧ hi1 q b ≤ 8110) ∧ 6000 ≤ loT (mu (iv a) b) ∧ hiT (mu (iv a) b) ≤ 8110)
instance (q : Role) (a b : Label) (n : ℕ) : Decidable (W3 q a b = n) := inferInstanceAs (Decidable (_ = n))
instance (q : Role) (ar : ℕ) (a b : Label) : Decidable (AFit q ar a b) := by unfold AFit; infer_instance

/-- the inequalities for the angles and the areas which the certificate uses; `Ω` is the area of a spherical triangle -/
structure Extra (Ω : ℝ → ℝ → ℝ → ℝ) (C : Cert) (Z : Config) : Prop where
  spoke : ∀ g, ∀ p ∈ spP, ⟪Z (mu g p.1), Z (mu g p.2)⟫ - ⟪Z g, Z (mu g p.1)⟫ * ⟪Z g, Z (mu g p.2)⟫ ≤
    0.15 / 2 * (2 - ⟪Z g, Z (mu g p.1)⟫ ^ 2 - ⟪Z g, Z (mu g p.2)⟫ ^ 2)
  ray : ∀ g, ⟪Z g, Z (mu g 4)⟫ * ⟪Z g, Z (mu g 5)⟫ - ⟪Z (mu g 4), Z (mu g 5)⟫ ≤
    0.905 / 2 * (2 - ⟪Z g, Z (mu g 4)⟫ ^ 2 - ⟪Z g, Z (mu g 5)⟫ ^ 2)
  sw1 : ∀ u v w, Ω v u w = Ω u v w
  sw2 : ∀ u v w, Ω u w v = Ω u v w
  area : ∑ g, (Ω ⟪Z g, Z (mu g 4)⟫ ⟪Z g, Z (mu g 12)⟫ ⟪Z (mu g 4), Z (mu g 12)⟫ +
    Ω ⟪Z g, Z (mu g 12)⟫ ⟪Z g, Z (mu g 16)⟫ ⟪Z (mu g 12), Z (mu g 16)⟫ / 3 +
    Ω ⟪Z g, Z (mu g 4)⟫ ⟪Z g, Z (mu g 5)⟫ ⟪Z (mu g 4), Z (mu g 5)⟫ / 2) = 4 * Real.pi
  quad : ∀ g, Ω ⟪Z g, Z (mu g 4)⟫ ⟪Z g, Z (mu g 5)⟫ ⟪Z (mu g 4), Z (mu g 5)⟫ +
      Ω ⟪Z (mu g 1), Z (mu (mu g 1) 4)⟫ ⟪Z (mu g 1), Z (mu (mu g 1) 5)⟫ ⟪Z (mu (mu g 1) 4), Z (mu (mu g 1) 5)⟫ =
    Ω ⟪Z (mu g 4), Z (mu (mu g 4) 4)⟫ ⟪Z (mu g 4), Z (mu (mu g 4) 5)⟫ ⟪Z (mu (mu g 4) 4), Z (mu (mu g 4) 5)⟫ +
      Ω ⟪Z (mu g 5), Z (mu (mu g 5) 4)⟫ ⟪Z (mu g 5), Z (mu (mu g 5) 5)⟫ ⟪Z (mu (mu g 5) 4), Z (mu (mu g 5) 5)⟫
  low0 : C.D.aL 0 = []
  low1 : ∀ u v w : ℝ, 0.57 ≤ u → u ≤ 0.811 → 0.57 ≤ v → v ≤ 0.811 → 0.57 ≤ w → w ≤ 0.811 →
    Ex.polR (C.D.aL 1) u v w ≤ C.ua * Ω u v w
  low2 : ∀ ar, ar = 2 ∨ ar = 3 → ∀ u v d : ℝ, 0.6 ≤ u → u ≤ 0.811 → 0.6 ≤ v → v ≤ 0.811 →
    (dlo ar : ℝ) / 10000 ≤ d → d ≤ (dhi ar : ℝ) / 10000 → Ex.polR (C.D.aL ar) u v d ≤ C.ua * Ω u v d

/-- The same inequalities when the quadrilaterals are cut along both diagonals, with the weights `C.uL` and `C.uS`; the polynomial 4 belongs to the
diagonal with the smaller product. -/
structure Extra2 (Ω : ℝ → ℝ → ℝ → ℝ) (C : Cert) (Z : Config) : Prop where
  spoke : ∀ g, ∀ p ∈ spP, ⟪Z (mu g p.1), Z (mu g p.2)⟫ - ⟪Z g, Z (mu g p.1)⟫ * ⟪Z g, Z (mu g p.2)⟫ ≤
    0.15 / 2 * (2 - ⟪Z g, Z (mu g p.1)⟫ ^ 2 - ⟪Z g, Z (mu g p.2)⟫ ^ 2)
  ray : ∀ g, ⟪Z g, Z (mu g 4)⟫ * ⟪Z g, Z (mu g 5)⟫ - ⟪Z (mu g 4), Z (mu g 5)⟫ ≤
    0.905 / 2 * (2 - ⟪Z g, Z (mu g 4)⟫ ^ 2 - ⟪Z g, Z (mu g 5)⟫ ^ 2)
  sw1 : ∀ u v w, Ω v u w = Ω u v w
  sw2 : ∀ u v w, Ω u w v = Ω u v w
  area : ∑ g, (Ω ⟪Z g, Z (mu g 4)⟫ ⟪Z g, Z (mu g 12)⟫ ⟪Z (mu g 4), Z (mu g 12)⟫ +
    Ω ⟪Z g, Z (mu g 12)⟫ ⟪Z g, Z (mu g 16)⟫ ⟪Z (mu g 12), Z (mu g 16)⟫ / 3 +
    Ω ⟪Z g, Z (mu g 4)⟫ ⟪Z g, Z (mu g 5)⟫ ⟪Z (mu g 4), Z (mu g 5)⟫ / 2) = 4 * Real.pi
  quad : ∀ g, Ω ⟪Z g, Z (mu g 4)⟫ ⟪Z g, Z (mu g 5)⟫ ⟪Z (mu g 4), Z (mu g 5)⟫ +
      Ω ⟪Z (mu g 1), Z (mu (mu g 1) 4)⟫ ⟪Z (mu g 1), Z (mu (mu g 1) 5)⟫ ⟪Z (mu (mu g 1) 4), Z (mu (mu g 1) 5)⟫ =
    Ω ⟪Z (mu g 4), Z (mu (mu g 4) 4)⟫ ⟪Z (mu g 4), Z (mu (mu g 4) 5)⟫ ⟪Z (mu (mu g 4) 4), Z (mu (mu g 4) 5)⟫ +
      Ω ⟪Z (mu g 5), Z (mu (mu g 5) 4)⟫ ⟪Z (mu g 5), Z (mu (mu g 5) 5)⟫ ⟪Z (mu (mu g 5) 4), Z (mu (mu g 5) 5)⟫
  split : C.ua = C.uL + C.uS
  low0 : C.D.aL 0 = []
  low1 : ∀ u v w : ℝ, 0.57 ≤ u → u ≤ 0.811 → 0.57 ≤ v → v ≤ 0.811 → 0.57 ≤ w → w ≤ 0.811 →
    Ex.polR (C.D.aL 1) u v w ≤ C.ua * Ω u v w
  low2 : ∀ ar, ar = 2 ∨ ar = 3 → ∀ u v d : ℝ, 0.6 ≤ u → u ≤ 0.811 → 0.6 ≤ v → v ≤ 0.811 →
    (dlo ar : ℝ) / 10000 ≤ d → d ≤ (dhi ar : ℝ) / 10000 → Ex.polR (C.D.aL ar) u v d ≤ C.uL * Ω u v d
  lowS : ∀ u v d : ℝ, 0.6 ≤ u → u ≤ 0.811 → 0.6 ≤ v → v ≤ 0.811 → -0.2049 ≤ d → d ≤ 0.521 →
    u * v - d ≤ 0.905 / 2 * (2 - u ^ 2 - v ^ 2) → Ex.polR (C.D.aL 4) u v d ≤ C.uS * Ω u v d

namespace Cert
variable (C : Cert)

/-- `q'` is a possible role of the point with the label `a` seen from a point of role `q` -/
def Nb (a : Label) (q q' : Role) : Prop := (a = 1 → q' = q) ∧ (a = 4 ∨ a = 5 → q' = flp q)
instance (a : Label) (q q' : Role) : Decidable (Nb a q q') := by unfold Nb; infer_instance

def Fit (q : Role) (a b : Label) (T : Tri) : Prop :=
  (a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ mu (iv a) b ≠ 0) ∧
  (T.a = a.val ∧ T.b = b.val ∧ T.a' = (iv a).val ∧ T.ab = (mu (iv a) b).val ∧ T.b' = (iv b).val ∧ T.ba = (mu (iv b) a).val) ∧
  (T.e1 = C.sn q a b ∧ T.e2 = C.sn q b a) ∧ (∀ q', Nb a q q' → T.e3 = C.sn q' (mu (iv a) b) (iv a)) ∧
  T.bu.Cov C.D.m (lo1 q a) (hi1 q a) ∧ T.bv.Cov C.D.m (lo1 q b) (hi1 q b) ∧
  T.bt.Cov C.D.m (loT (mu (iv a) b)) (hiT (mu (iv a) b)) ∧ WFit T.wt a b ∧ AFit q T.ar a b
instance (q : Role) (a b : Label) (T : Tri) : Decidable (C.Fit q a b T) := by unfold Fit; infer_instance

/-- the third points of a pair -/
def oth (a : Label) : List Label := (List.finRange 24).filter fun b => b ≠ 0 ∧ b ≠ a
def PFit (σ : St) (a : Label) (p : Pr) : Prop :=
  p.a = a.val ∧ p.a' = (iv a).val ∧ p.es = (oth a).map (C.sn σ.1 a) ++ [C.qe a] ∧ p.bs.CovS C.g.ms (lo2 σ a) (hi2 σ a)
instance (σ : St) (a : Label) (p : Pr) : Decidable (C.PFit σ a p) := by unfold PFit; infer_instance

def cor (l : ℕ) (a : Label) : ℤ := ∑ h, C.y l h * C.y l (mu h a)
/-- the variant of a pair up to the order -/
def pv (σ : St) (a : Label) : ℕ := if C.S a = true then C.pix σ a else C.pix σ (iv a)

/-- The errors of the approximate forces.  `H m` are weights at the label 1, `p m`, `e m` approximations of the force and their errors for the
stationarity projected on the neighbour with the label 1; `e m 1` bounds the term of this neighbour itself. -/
structure Env (H : Fin 3 → ℝ → ℝ) (p e : Fin 3 → Label → ℝ → ℝ) : Prop where
  form : ∀ (a : Label) (u v : ℝ), C.D.cf a.val u v = if a = 0 ∨ a = 1 then 0 else ∑ m, (C.cl m.val : ℝ) * (H m v * p m a u)
  abs : ∀ (m : Fin 3) (v : ℝ), (loT 1 : ℝ) / 10000 ≤ v → v ≤ (hiT 1 : ℝ) / 10000 → |H m v| ≤ 1
  far : ∀ (m : Fin 3) (a : Label), a ≠ 0 → a ≠ 1 → ∀ s : ℝ, 0 < s → (loT a : ℝ) / 10000 ≤ 1 - s ^ 2 / 2 → 1 - s ^ 2 / 2 ≤ (hiT a : ℝ) / 10000 →
    |p m a (1 - s ^ 2 / 2) - C.cF * s⁻¹ ^ 3| ≤ e m a (1 - s ^ 2 / 2)
  near : ∀ (m : Fin 3) (s : ℝ), 0 < s → (loT 1 : ℝ) / 10000 ≤ 1 - s ^ 2 / 2 → 1 - s ^ 2 / 2 ≤ (hiT 1 : ℝ) / 10000 →
    C.cF * H m (1 - s ^ 2 / 2) * (1 + (1 - s ^ 2 / 2)) / (2 * s) ≤ e m 1 (1 - s ^ 2 / 2)
  err : ∀ a : Label, a ≠ 0 → ∀ s : ℝ, 0 < s → (loT a : ℝ) / 10000 ≤ 1 - s ^ 2 / 2 → 1 - s ^ 2 / 2 ≤ (hiT a : ℝ) / 10000 →
    4 * C.bF * |C.D.pf a.val (1 - s ^ 2 / 2) - C.cF * s⁻¹ ^ 3| + 4 * ∑ m, (C.cl m.val : ℝ) * e m a (1 - s ^ 2 / 2) ≤ C.D.P (C.qe a) a.val (1 - s ^ 2 / 2)

/-- the finite checks -/
structure Valid (N : ℤ) : Prop where
  shok : C.D.ShOk
  psd : C.D.Psd
  inj3 : CAP.Wsos.LayoutInj C.L3.D C.L3.k1 C.L3.k2
  feat : ∀ a : Label, C.D.cp (iv a).val = C.D.cp a.val ∧ C.D.cn (iv a).val = C.D.cn a.val ∧ C.D.s (iv a).val = C.D.s a.val
  sym : ∀ (q : Role) (a b : Label), a ≠ 0 → b ≠ 0 → a ≠ b → ∀ q', Nb a q q' → C.sn q a b = C.sn q' (iv a) (mu (iv a) b)
  cover : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → (C.cov a b).1 < C.nT ∧
      match (C.cov a b).2.2 with
      | 0 => (C.cov a b).2.1 = 0 ∧ a = C.A (C.cov a b).1 ∧ b = C.B (C.cov a b).1
      | 1 => (C.cov a b).2.1 = 0 ∧ b = C.A (C.cov a b).1 ∧ a = C.B (C.cov a b).1
      | 2 => (C.cov a b).2.1 = a ∧ mu a (C.A (C.cov a b).1) = 0 ∧ mu a (C.B (C.cov a b).1) = b
      | 3 => (C.cov a b).2.1 = a ∧ mu a (C.A (C.cov a b).1) = b ∧ mu a (C.B (C.cov a b).1) = 0
      | 4 => (C.cov a b).2.1 = b ∧ mu b (C.A (C.cov a b).1) = 0 ∧ mu b (C.B (C.cov a b).1) = a
      | _ => (C.cov a b).2.1 = b ∧ mu b (C.A (C.cov a b).1) = a ∧ mu b (C.B (C.cov a b).1) = 0
  fit : ∀ c < C.nT, ∀ q, C.Fit q (C.A c) (C.B c) (C.tri (C.tix q c))
  tris : ∀ c < C.nT, ∀ q, (C.tri (C.tix q c)).ok C.D C.L3 C.w3 = true
  half : ∀ a : Label, a ≠ 0 → C.S a = true ∨ C.S (iv a) = true
  inv : ∀ a : Label, C.S a = true → C.S (iv a) = true → iv a = a ∧ ∀ σ, C.pix σ a = C.pix (if a = 1 then σ.1 else 0, false, false, false) a
  pfit : ∀ a : Label, a ≠ 0 → C.S a = true → ∀ σ, C.PFit σ a (C.pr (C.pix σ a))
  prs : ∀ a : Label, a ≠ 0 → C.S a = true → ∀ σ, (C.pr (C.pix σ a)).ok C.D C.g C.L1 C.w1 = true
  tau : ∀ a : Label, C.g.τ (iv a).val = C.g.τ a.val
  zc : ∀ a : Label, ∀ j ∈ range (C.g.Lz + 1), C.g.zc a.val j =
    ∑ l ∈ range C.g.Lz, C.cor l a * ((-1) ^ j * lb (l + 1) j * 2 ^ (C.g.Lz - j))
  loss : ∀ σ : St, 2 * (∑ a : Label, if a ≠ 0 then (C.pr (C.pv σ a)).l else 0) ≤ C.K + C.w σ.1 +
    (if σ.2.1 = true then C.d1 else -C.d1) + (if σ.2.2.1 = true then C.d2 else -C.d2) +
      (if σ.2.2.2 = true then C.d3 else -C.d3)
  wflp : ∀ q, C.w q + C.w (flp q) ≤ 0
  kap : 0 < C.g.κ
  one : C.D.cp 0 = 0 ∧ C.D.cn 0 = 0 ∧ C.D.s 0 = C.D.m
  qinv : ∀ a : Label, C.qe (iv a) = C.qe a
  lamB : ∑ a : Label, |C.D.la a.val| ≤ C.bF
  env : ∃ H p e, C.Env H p e
  final : (N : ℝ) ≤ -(6 * C.K : ℝ) - 24 * (∑ q ∈ range 6, ∑ p ∈ range 6, C.D.g 0 0 p 0 q) - 24 * ∑ l ∈ range C.g.Lz, (C.cor l 0 : ℝ) -
    4 * Real.pi * ((C.D.lA : ℝ) * C.ua)

end Cert
end P24.Term
