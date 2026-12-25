import CAP.Subdivision.BernSound

/-!
# A08. Simultaneous subdivision of slack and negative Gram determinant

Lean4CAP E11 proves a sign on a full box. The structural certificates
instead test a polynomial on the intersection with the Gram cone. The
two arrays below describe the slack and the negative determinant. Both
are rounded down. A putative counterexample must therefore survive in
the very same half of each array, including on their shared cut.

The half-array substitutions and the root-change identities are adapted
from Lean4CAP CAP/Subdivision/BernSound.lean (f307423).
-/

namespace P24.Sep
open CAP CAP.Bernstein Finset

def Bad (P : Params) (X : ℕ) (u v : ℕ → ℝ) (strict : Bool) : Prop :=
  ∃ f : ℕ → ℕ, X = packSum P.V ((P.n+1)*(P.n+1)*(P.n+1)) f ∧
    (∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) → f e ≤ 2 * P.A * cJ P.n e) ∧
    Phi (P.n+1) (hwω P.n u v) f ≤ (P.A : ℝ) * Jv P.n u v ∧
    (strict = true → Phi (P.n+1) (hwω P.n u v) f < (P.A : ℝ) * Jv P.n u v)

theorem transport {f f' J J' A t : ℝ} {s : Bool} (ht : 0 < t)
    (hJ : t * J' = J) (hF : t * f' ≤ f)
    (h : f ≤ A * J) (hs : s = true → f < A * J) :
    f' ≤ A * J' ∧ (s = true → f' < A * J') :=
  have e : t * (A * J') = A * J := (mul_left_comm t A J').trans (congrArg (A * ·) hJ)
  ⟨le_of_mul_le_mul_left ((hF.trans h).trans_eq e.symm) ht,
   fun he => lt_of_mul_lt_mul_left ((hF.trans_lt (hs he)).trans_eq e.symm) ht.le⟩

theorem descend (P : Params) (hp : Pre P) (a X : ℕ) {s : Bool} {u v : ℕ → ℝ}
    (hu : ∀ b, 0 ≤ u b) (hv : ∀ b, 0 ≤ v b) (bad : Bad P X u v s) :
    if u (min a 2) ≤ v (min a 2) then
      (∀ b, 0 ≤ updR v (min a 2) ((v (min a 2) - u (min a 2))/2) b) ∧
      Bad P (child P a 0 X) u (updR v (min a 2) ((v (min a 2) - u (min a 2))/2)) s
    else
      (∀ b, 0 ≤ updR u (min a 2) (v (min a 2)) b) ∧
      (∀ b, 0 ≤ updR v (min a 2) ((u (min a 2) - v (min a 2))/2) b) ∧
      Bad P (child P a 1 X) (updR u (min a 2) (v (min a 2)))
        (updR v (min a 2) ((u (min a 2)-v (min a 2))/2)) s := by
  obtain ⟨f, hX, hf, hbad, hstrict⟩ := bad

  obtain ⟨hV, hn, hfit⟩ := hp
  have hV2 : 2 ^ (P.V - 1) ≤ 2 ^ P.V := Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)
  have ha2 : min a 2 ≤ 2 := Nat.min_le_right a 2
  have hfV : ∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) → f e < 2 ^ P.V := fun e he =>
    lt_of_lt_of_le (entries_lt P ⟨hV, hn, hfit⟩ f hf e he) hV2
  have hf'V : ∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) → f e / 2 ^ P.n < 2 ^ P.V := fun e he =>
    lt_of_le_of_lt (Nat.div_le_self _ _) (hfV e he)
  have e0 : child P a 0 X = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1))
      (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 2 1 0 P.n)) (fun e => f e / 2 ^ P.n)) := by
    show half P.n (sel a (vs1 P) (vs2 P) (vs3 P)) (sel a (msk1 P) (msk2 P) (msk3 P)) (floorN P X) = _
    rw [hX, (geom P a).1, (geom P a).2, floorN_eq P hV hn f hfV, half_rep P.V P.n (min a 2) hV _ hf'V]
  have e1' : child P a 1 X = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1))
      (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 0 1 2 P.n)) (fun e => f e / 2 ^ P.n)) := by
    show halfR P.n (sel a (vs1 P) (vs2 P) (vs3 P)) (sel a (msk1 P) (msk2 P) (msk3 P)) (floorN P X) = _
    rw [hX, (geom P a).1, (geom P a).2, floorN_eq P hV hn f hfV, halfR_rep P.V P.n (min a 2) hV _ hf'V]
  -- the array and its floor
  have e2 : (2 : ℝ) ^ P.n * Phi (P.n + 1) (hwω P.n u v) (fun e => f e / 2 ^ P.n)
      ≤ Phi (P.n + 1) (hwω P.n u v) f := by
    have h0 := Phi_mono (P.n + 1) (hwω P.n u v) (W3_hw_nonneg P.n u v hu hv)
      (f := fun e => 2 ^ P.n * (f e / 2 ^ P.n)) (g := f) (fun e _ => Nat.mul_div_le (f e) (2 ^ P.n))
    rw [Phi_smul] at h0
    push_cast at h0
    exact h0
  have h2pos : (0 : ℝ) < 2 ^ P.n := by positivity
  split
  · rename_i huv
    have hv' : ∀ b, 0 ≤ updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2) b := by
      intro b
      by_cases hb : b = min a 2
      · rw [hb, updR_self]
        linarith
      · rw [updR_ne _ _ _ _ hb]
        exact hv b
    have e1 : Phi (P.n + 1) (hwω P.n u (updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2)))
          (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 2 1 0 P.n)) (fun e => f e / 2 ^ P.n))
        = Phi (P.n + 1) (hwω P.n u v) (fun e => f e / 2 ^ P.n) := by
      rw [Phi_col2 P.n (min a 2) ha2]
      refine Phi_congr_weight _ _ _ _ fun b k _ _ => ?_
      unfold hwω
      by_cases hb : b = min a 2
      · rw [hb, updR_self, updR_self, updR_self]
        have ea : ((1 : ℕ) : ℝ) * u (min a 2) + ((0 : ℕ) : ℝ) * ((v (min a 2) - u (min a 2)) / 2) = u (min a 2) := by
          push_cast
          ring
        have eb : ((1 : ℕ) : ℝ) * u (min a 2) + ((2 : ℕ) : ℝ) * ((v (min a 2) - u (min a 2)) / 2) = v (min a 2) := by
          push_cast
          ring
        rw [ea, eb]
      · rw [updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb]
    have e3 : (2 : ℝ) ^ P.n * Jv P.n u (updR v (min a 2) ((v (min a 2) - u (min a 2)) / 2)) = Jv P.n u v :=
      Jv_half P.n (min a 2) ha2 u v u _ (fun _ _ => rfl) (fun b hb => updR_ne _ _ _ _ hb)
        (by rw [updR_self]; ring)
    exact ⟨hv', _, e0, half_bound P.n (min a 2) P.A ha2 1 2 1 0 linP_half f hf,
      transport h2pos e3 (by rw [e1]; exact e2) hbad hstrict⟩
  · rename_i hnot
    have huv := le_of_not_ge hnot
    have hu' : ∀ b, 0 ≤ updR u (min a 2) (v (min a 2)) b := by
      intro b
      by_cases hb : b = min a 2
      · rw [hb, updR_self]
        exact hv _
      · rw [updR_ne _ _ _ _ hb]
        exact hu b
    have hv' : ∀ b, 0 ≤ updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2) b := by
      intro b
      by_cases hb : b = min a 2
      · rw [hb, updR_self]
        linarith
      · rw [updR_ne _ _ _ _ hb]
        exact hv b
    have e1 : Phi (P.n + 1) (hwω P.n (updR u (min a 2) (v (min a 2)))
            (updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2)))
          (act (stride (P.n + 1) (min a 2)) (P.n + 1) (tab (col2 1 0 1 2 P.n)) (fun e => f e / 2 ^ P.n))
        = Phi (P.n + 1) (hwω P.n u v) (fun e => f e / 2 ^ P.n) := by
      rw [Phi_col2 P.n (min a 2) ha2]
      refine Phi_congr_weight _ _ _ _ fun b k _ _ => ?_
      unfold hwω
      by_cases hb : b = min a 2
      · rw [hb, updR_self, updR_self, updR_self, updR_self]
        have ea : ((1 : ℕ) : ℝ) * v (min a 2) + ((2 : ℕ) : ℝ) * ((u (min a 2) - v (min a 2)) / 2) = u (min a 2) := by
          push_cast
          ring
        have eb : ((1 : ℕ) : ℝ) * v (min a 2) + ((0 : ℕ) : ℝ) * ((u (min a 2) - v (min a 2)) / 2) = v (min a 2) := by
          push_cast
          ring
        rw [ea, eb]
      · rw [updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb, updR_ne _ _ _ _ hb]
    have e3 : (2 : ℝ) ^ P.n * Jv P.n (updR u (min a 2) (v (min a 2)))
        (updR v (min a 2) ((u (min a 2) - v (min a 2)) / 2)) = Jv P.n u v :=
      Jv_half P.n (min a 2) ha2 u v _ _ (fun b hb => updR_ne _ _ _ _ hb) (fun b hb => updR_ne _ _ _ _ hb)
        (by rw [updR_self, updR_self]; ring)
    exact ⟨hu', hv', _, e1', half_bound P.n (min a 2) P.A ha2 1 0 1 2 linP_halfR f hf,
      transport h2pos e3 (by rw [e1]; exact e2) hbad hstrict⟩

end P24.Sep

/-!
# A08. Nonnegative multipliers for the Gram determinant

Each leaf supplies two integers p > 0, q ≥ 0. We compare p times the
slack plus q times minus the determinant with zero. This is one packed
coefficient comparison after checking the bit budget of both sides.
-/
namespace P24.Sep
open CAP CAP.Bernstein Finset

def leafOk (P : Params) (p q X Y : ℕ) : Bool :=
  Nat.ble 1 p &&
    Nat.blt (Nat.shiftLeft (Nat.mul (Nat.add p q) (Nat.mul 2 P.A)) (Nat.mul 3 P.n))
      (Nat.shiftLeft 1 (Nat.sub P.V 1)) &&
    UniPos.geTest P.V (cube P.n) (Nat.add (Nat.mul p X) (Nat.mul q Y))
      (Nat.mul (Nat.mul (Nat.add p q) P.A) (binomJ P))

def Safe (P : Params) (X Y : ℕ) : Prop :=
  ∀ u v : ℕ → ℝ, (∀ a, 0 ≤ u a) → (∀ a, 0 ≤ v a) →
    Bad P X u v true → Bad P Y u v false → False

private theorem combo {f g A p q : ℕ} (hf : f ≤ 2*A) (hg : g ≤ 2*A) :
    p*f + q*g ≤ (p+q)*(2*A) :=
  (Nat.add_le_add (Nat.mul_le_mul_left _ hf) (Nat.mul_le_mul_left _ hg)).trans_eq
    (Nat.add_mul _ _ _).symm

theorem leaf_sound (P : Params) (hp : Pre P) (p q X Y : ℕ)
    (h : leafOk P p q X Y = true) : Safe P X Y := by
  intro u v hu hv hx hy
  have h' : (Nat.ble 1 p && Nat.blt (((p+q)*(2*P.A)) <<< (3*P.n)) (1 <<< (P.V-1)) &&
      UniPos.geTest P.V ((P.n+1)*(P.n+1)*(P.n+1)) (p*X+q*Y) ((p+q)*P.A*binomJ P)) = true := h
  have h0 := Bool.and_eq_true_iff.mp h'
  have lo : 1 ≤ p := by simpa only [Nat.ble_eq] using (Bool.and_eq_true_iff.mp h0.1).1
  have bound : (p+q)*(2*P.A)*2^(3*P.n) < 2^(P.V-1) := by
    simpa only [Nat.blt_eq, Nat.shiftLeft_eq, one_mul] using (Bool.and_eq_true_iff.mp h0.1).2
  obtain ⟨f, hX, hf, _, hfx⟩ := hx
  obtain ⟨g, hY, hg, hgy, _⟩ := hy
  have bound₁ : ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) →
        (p+q) * (2*P.A) * cJ P.n e < 2^(P.V-1) :=
    fun e _ => lt_of_le_of_lt (Nat.mul_le_mul_left _ (cJ_le P.n e)) bound
  have hf' : ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) → p*f e + q*g e < 2^(P.V-1) :=
    fun e he => lt_of_le_of_lt
      (combo (A := P.A * cJ P.n e) (by simpa [Nat.mul_assoc] using hf e he)
        (by simpa [Nat.mul_assoc] using hg e he))
      (by simpa only [Nat.mul_assoc] using bound₁ e he)
  have hg' : ∀ e, e < (P.n+1)*(P.n+1)*(P.n+1) → (p+q)*P.A*cJ P.n e < 2^(P.V-1) :=
    fun e he => lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (show P.A ≤ 2*P.A by omega))) (bound₁ e he)
  have test := h0.2
  have hcmp := UniPos.geTest_sound P.V _ (fun e => p*f e + q*g e) (fun e => (p+q)*P.A*cJ P.n e)
    hp.1 hf' hg' (by simpa only [packSum_add, packSum_mul, binomJ_eq, hX, hY] using test)
  have hm := Phi_mono (P.n+1) (hwω P.n u v) (W3_hw_nonneg P.n u v hu hv) hcmp
  have hlo := mul_lt_mul_of_pos_left (hfx rfl) (show (0:ℝ) < p by exact_mod_cast lo)
  have hhi := mul_le_mul_of_nonneg_left hgy (Nat.cast_nonneg q : (0:ℝ) ≤ q)
  simp only [Phi_add, Phi_smul, Phi_cJ, Nat.cast_mul, Nat.cast_add] at hm
  unfold Jv at hlo hhi
  linarith only [hlo, hhi, hm]


end P24.Sep


namespace P24.Sep
open CAP CAP.Bernstein

inductive Cut where
  | leaf (p q : ℕ)
  | split (a : ℕ) (l r : Cut)

/-- Process the same split in both arrays. -/
noncomputable def valid (P : Params) : Cut → ℕ → ℕ → Bool :=
  Cut.rec (motive := fun _ => ℕ → ℕ → Bool)
    (fun p q X Y => leafOk P p q X Y)
    (fun a _ _ il ir X Y =>
      il (child P a 0 X) (child P a 0 Y) && ir (child P a 1 X) (child P a 1 Y))

theorem split_safe (P : Params) (hp : Pre P) (a X Y : ℕ)
    (hl : Safe P (child P a 0 X) (child P a 0 Y))
    (hr : Safe P (child P a 1 X) (child P a 1 Y)) : Safe P X Y :=
  fun u v hu hv hx hy =>
    have hx' := descend P hp a _ hu hv hx
    have hy' := descend P hp a _ hu hv hy
    if he : u (min a 2) ≤ v (min a 2) then
      have l := (if_pos he).mp hx'
      hl _ _ hu l.1 l.2 ((if_pos he).mp hy').2
    else
      have r := (if_neg he).mp hx'
      hr _ _ r.1 r.2.1 r.2.2 ((if_neg he).mp hy').2.2

theorem valid_safe (P : Params) (hp : Pre P) : ∀ T X Y, valid P T X Y = true → Safe P X Y :=
  Cut.rec (motive := fun T => ∀ X Y, valid P T X Y = true → Safe P X Y)
    (fun p q X Y h => leaf_sound P hp p q X Y h)
    (fun a l r il ir X Y h =>
      have h₁ : (valid P l (child P a 0 X) (child P a 0 Y) &&
        valid P r (child P a 1 X) (child P a 1 Y)) = true := h
      have h₂ := Bool.and_eq_true_iff.mp h₁
      split_safe P hp a X Y (il _ _ h₂.1) (ir _ _ h₂.2))

noncomputable def check (P : Params) (X Y : ℕ) (t : Cut) : Bool :=
  rootOk P X && rootOk P Y && valid P t (rootX P X) (rootX P Y)

end P24.Sep


/-!
# A08. From paired packed arrays to the constrained real polynomial
The representation equalities below are adapted from the proof of
CAP.Bernstein.root_sound. Shared homogeneous coordinates make the slack and
the negative determinant select identical children at every split.
-/
namespace P24.Sep
open CAP CAP.Bernstein Finset
theorem root_bad (P : Params) (Pp : ℕ) (h : rootOk P Pp = true) (x1 x2 x3 : ℝ)
    (t1 t2 t3 : ℝ)
    (e1 : P.q1 * x1 = P.c1 + P.w1 * t1 - P.o1)
    (e2 : P.q2 * x2 = P.c2 + P.w2 * t2 - P.o2)
    (e3 : P.q3 * x3 = P.c3 + P.w3 * t3 - P.o3)
    (s : Bool) (hne : pEval P Pp x1 x2 x3 ≤ 0) (hst : s = true → pEval P Pp x1 x2 x3 < 0) :
    Bad P (rootX P Pp)
      (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) s := by
  obtain ⟨⟨hV, hn, hfit⟩, hq1, hq2, hq3, hd, hb, hgP, hgN⟩ := rootOk_eq P Pp h
  obtain ⟨bP, bN, ⟨hXP, hbP⟩, ⟨hXN, hbN⟩, hPhi⟩ := root_rep P Pp hV hq1 hq2 hq3 hd hb
  have hF := fits_eq P hfit
  -- the two parts of the root are at most `A` times the binomial array
  have hAJ : ∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) → P.A * cJ P.n e < 2 ^ (P.V - 1) := by
    intro e _
    calc P.A * cJ P.n e ≤ P.A * 2 ^ (3 * P.n) := Nat.mul_le_mul_left _ (cJ_le P.n e)
      _ ≤ (2 * P.A + P.th) * 2 ^ (3 * P.n) := Nat.mul_le_mul_right _ (by omega)
      _ < 2 ^ (P.V - 1) := hF
  have hAJeq : P.A * binomJ P = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1)) (fun e => P.A * cJ P.n e) := by
    rw [binomJ_eq, ← packSum_mul]
  rw [hAJeq, hXP] at hgP
  rw [hAJeq, hXN] at hgN
  have gP := UniPos.geTest_sound P.V _ (fun e => P.A * cJ P.n e) bP hV hAJ
    (fun e he => lt_of_le_of_lt (hbP e he) hb) hgP
  have gN := UniPos.geTest_sound P.V _ (fun e => P.A * cJ P.n e) bN hV hAJ
    (fun e he => lt_of_le_of_lt (hbN e he) hb) hgN
  -- the array of the tree
  have hX : rootP P Pp + (P.A * binomJ P - rootN P Pp)
      = packSum P.V ((P.n + 1) * (P.n + 1) * (P.n + 1)) (fun e => bP e + (P.A * cJ P.n e - bN e)) := by
    rw [hAJeq, hXP, hXN, packSum_sub P.V _ _ _ gN, ← packSum_add]
  have hbound : ∀ e, e < (P.n + 1) * (P.n + 1) * (P.n + 1) →
      bP e + (P.A * cJ P.n e - bN e) ≤ 2 * P.A * cJ P.n e := by
    intro e he
    have a1 := gP e he
    have a2 : P.A * cJ P.n e - bN e ≤ P.A * cJ P.n e := Nat.sub_le _ _
    have a3 : 2 * P.A * cJ P.n e = P.A * cJ P.n e + P.A * cJ P.n e := by ring
    omega
  have hJv : Jv P.n (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) = 1 := by
    unfold Jv
    simp
  -- the weighted sum of the array of the tree
  have hsum : Phi (P.n + 1) (hwω P.n (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
        (fun a => if a = 0 then t1 else if a = 1 then t2 else t3)) (fun e => bP e + (P.A * cJ P.n e - bN e))
      = (P.A : ℝ) + (Phi (P.n + 1) (hwω P.n (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
          (fun a => if a = 0 then t1 else if a = 1 then t2 else t3)) bP
        - Phi (P.n + 1) (hwω P.n (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
          (fun a => if a = 0 then t1 else if a = 1 then t2 else t3)) bN) := by
    rw [Phi_add, Phi_sub _ _ gN, Phi_smul, Phi_cJ]
    simp
    ring
  -- the substituted point
  have hU0 : subU P (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) 0 = P.q1 := by simp [subU]
  have hU1 : subU P (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) 1 = P.q2 := by simp [subU]
  have hU2 : subU P (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) 2 = P.q3 := by simp [subU]
  have hV0 : subV P (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) 0 = P.q1 * x1 := by
    rw [e1]
    simp [subV]
  have hV1 : subV P (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) 1 = P.q2 * x2 := by
    rw [e2]
    simp [subV]
  have hV2 : subV P (fun a => 1 - (if a = 0 then t1 else if a = 1 then t2 else t3))
      (fun a => if a = 0 then t1 else if a = 1 then t2 else t3) 2 = P.q3 * x3 := by
    rw [e3]
    simp [subV]
  have hQ : (0 : ℝ) < (P.q1 : ℝ) ^ P.n * (P.q2 : ℝ) ^ P.n * (P.q3 : ℝ) ^ P.n := by
    have a1 : (0 : ℝ) < P.q1 := by exact_mod_cast hq1
    have a2 : (0 : ℝ) < P.q2 := by exact_mod_cast hq2
    have a3 : (0 : ℝ) < P.q3 := by exact_mod_cast hq3
    positivity
  have hfin : ∑ e3 ∈ range (P.n + 1), ∑ e2 ∈ range (P.n + 1), ∑ e1 ∈ range (P.n + 1),
        (coef P Pp (e1 + (P.n + 1) * (e2 + (P.n + 1) * e3)) : ℝ)
          * (hw P.n (P.q1 : ℝ) (P.q1 * x1) e1 * hw P.n (P.q2 : ℝ) (P.q2 * x2) e2 * hw P.n (P.q3 : ℝ) (P.q3 * x3) e3)
      = (P.q1 : ℝ) ^ P.n * (P.q2 : ℝ) ^ P.n * (P.q3 : ℝ) ^ P.n * pEval P Pp x1 x2 x3 := by
    unfold pEval
    rw [mul_sum]
    refine sum_congr rfl fun e3 he3 => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e2 he2 => ?_
    rw [mul_sum]
    refine sum_congr rfl fun e1 he1 => ?_
    rw [hw_scale P.n e1 (Nat.lt_succ_iff.mp (mem_range.mp he1)), hw_scale P.n e2 (Nat.lt_succ_iff.mp (mem_range.mp he2)),
      hw_scale P.n e3 (Nat.lt_succ_iff.mp (mem_range.mp he3))]
    ring

  refine ⟨_, hX, hbound, ?_⟩
  rw [hJv, mul_one, hsum, hPhi, Phi_data, hU0, hU1, hU2, hV0, hV1, hV2, hfin]
  exact ⟨add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hQ.le hne),
    fun he => add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hQ (hst he))⟩

end P24.Sep
