import P24.SepBern
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Fin

/-! Multihomogeneous polynomials in three pairs of variables, their values and their packed numbers.
Products of packed arrays stand for products of the values. -/
namespace P24.Sep
open CAP CAP.Bernstein Finset MvPolynomial

abbrev H6 := MvPolynomial (Fin 3 ⊕ Fin 3) ℕ

def Hom (d : ℕ) (F : H6) : Prop := ∀ s ∈ F.support, ∀ a : Fin 3, s (.inl a) + s (.inr a) = d

noncomputable def hval (u v : ℕ → ℝ) : H6 →+* ℝ :=
  eval₂Hom (Nat.castRingHom ℝ) (Sum.elim (fun a => u a) (fun a => v a))

def pt (V m : ℕ) : Fin 3 ⊕ Fin 3 → ℕ := Sum.elim (fun _ => 1) (fun a => 2 ^ (V * stride m a))
noncomputable def hnum (V m : ℕ) : H6 →+* ℕ := eval (pt V m)
noncomputable def hsum : H6 →+* ℕ := eval (fun _ => 1)

theorem Hom.add {d F G} (h : Hom d F) (h' : Hom d G) : Hom d (F + G) := fun s hs a =>
  (Finset.mem_union.mp (support_add hs)).elim (fun k => h s k a) (fun k => h' s k a)

theorem Hom.mul {d e F G} (h : Hom d F) (h' : Hom e G) : Hom (d + e) (F * G) := fun s hs a => by
  classical
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul F G hs)
  have h1 := h x hx a
  have h2 := h' y hy a
  simp only [Finsupp.add_apply]
  omega

theorem Hom.C_mul {d F} (h : Hom d F) (c : ℕ) : Hom d (C c * F) := fun s hs a => by
  refine h s ?_ a
  rw [mem_support_iff, coeff_C_mul] at hs
  exact mem_support_iff.mpr (right_ne_zero_of_mul hs)

theorem Hom.sum {ι : Type*} {d} (s : Finset ι) (F : ι → H6) (h : ∀ i ∈ s, Hom d (F i)) : Hom d (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro s hs; simp at hs
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem coeff_le_hsum (F : H6) (s) : coeff s F ≤ hsum F := by
  unfold hsum
  rw [eval_eq']
  simp only [one_pow, prod_const_one, mul_one]
  by_cases h : s ∈ F.support
  · exact single_le_sum (f := fun s => coeff s F) (fun _ _ => Nat.zero_le _) h
  · rw [notMem_support_iff.mp h]; exact Nat.zero_le _

/-- The digits of an address. -/
def dig (m e : ℕ) (a : Fin 3) : ℕ := if a = 0 then e % m else if a = 1 then e / m % m else e / (m * m)

noncomputable def mon (n e : ℕ) : (Fin 3 ⊕ Fin 3) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun a => n - dig (n+1) e a) (dig (n+1) e))

theorem dig_addr {m a b c : ℕ} (ha : a < m) (hb : b < m) :
    dig m (a + m * (b + m * c)) 0 = a ∧ dig m (a + m * (b + m * c)) 1 = b ∧ dig m (a + m * (b + m * c)) 2 = c := by
  have hm : 0 < m := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [dig, Nat.mod_eq_of_lt ha]
  · simp [dig, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  · simp [dig, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]

theorem addr_lt {m a b c : ℕ} (ha : a < m) (hb : b < m) (hc : c < m) : a + m * (b + m * c) < m * m * m := by
  have h1 : b + m * c + 1 ≤ m * m := by nlinarith
  have h2 : m * (b + m * c + 1) ≤ m * (m * m) := Nat.mul_le_mul_left _ h1
  nlinarith

theorem dig_inj {m e : ℕ} (hm : 0 < m) : dig m e 0 + m * (dig m e 1 + m * dig m e 2) = e := by
  have h1 := Nat.mod_add_div e m
  have h2 := Nat.mod_add_div (e / m) m
  rw [Nat.div_div_eq_div_mul] at h2
  simp only [dig]
  simp
  rw [h2, h1]

theorem mon_inj {n e e' : ℕ} (h : mon n e = mon n e') : e = e' := by
  have k : ∀ a, dig (n+1) e a = dig (n+1) e' a := fun a => by
    have := DFunLike.congr_fun h (.inr a)
    simpa [mon] using this
  rw [← dig_inj (m := n+1) (Nat.succ_pos n) (e := e), ← dig_inj (m := n+1) (Nat.succ_pos n) (e := e'), k 0, k 1, k 2]

theorem Hom.supp {n F} (h : Hom n F) : F.support ⊆ (range ((n+1)*(n+1)*(n+1))).image (mon n) := fun s hs => by
  have k := h s hs
  have l : ∀ a, s (.inr a) < n + 1 := fun a => by have := k a; omega
  refine mem_image.mpr ⟨s (.inr 0) + (n+1) * (s (.inr 1) + (n+1) * s (.inr 2)), mem_range.mpr (addr_lt (l 0) (l 1) (l 2)), ?_⟩
  obtain ⟨d0, d1, d2⟩ := dig_addr (c := s (.inr 2)) (l 0) (l 1)
  have d : ∀ a, dig (n+1) (s (.inr 0) + (n+1) * (s (.inr 1) + (n+1) * s (.inr 2))) a = s (.inr a) := fun a => by
    fin_cases a
    · exact d0
    · exact d1
    · exact d2
  ext i
  rcases i with a | a
  · have := k a
    simp only [mon, Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inl, d]; omega
  · simp only [mon, Finsupp.equivFunOnFinite_symm_apply_apply, Sum.elim_inr, d]

/-- A multihomogeneous polynomial is its array of coefficients. -/
theorem Hom.arr {n F} (h : Hom n F) (V : ℕ) :
    hnum V (n+1) F = packSum V ((n+1)*(n+1)*(n+1)) (fun e => coeff (mon n e) F) ∧
    ∀ u v, hval u v F = Phi (n+1) (hwω n u v) (fun e => coeff (mon n e) F) := by
  have key : ∀ {R : Type} [CommSemiring R] (g : ℕ → R) (w : ((Fin 3 ⊕ Fin 3) →₀ ℕ) → R), (∀ e, e < (n+1)*(n+1)*(n+1) → w (mon n e) = g e) →
      ∑ s ∈ F.support, ((coeff s F : ℕ) : R) * w s = ∑ e ∈ range ((n+1)*(n+1)*(n+1)), ((coeff (mon n e) F : ℕ) : R) * g e := by
    intro R _ g w hw
    rw [sum_subset h.supp (fun s _ hs => by rw [notMem_support_iff.mp hs]; simp), sum_image (fun a _ b _ hab => mon_inj hab)]
    exact sum_congr rfl fun e he => by rw [hw e (mem_range.mp he)]
  constructor
  · unfold hnum packSum
    rw [eval_eq']
    refine key (R := ℕ) (fun e => 2 ^ (V * e)) (fun s => ∏ i, pt V (n+1) i ^ s i) fun e _ => ?_
    simp only [pt, mon, Fintype.prod_sum_type, Fin.prod_univ_three, Sum.elim_inl, Sum.elim_inr, one_pow, one_mul,
      Finsupp.equivFunOnFinite_symm_apply_apply, ← pow_mul, ← pow_add]
    congr 1
    conv_rhs => rw [← dig_inj (m := n+1) (Nat.succ_pos n) (e := e)]
    simp [stride]
    ring
  · intro u v
    unfold hval Phi
    rw [coe_eval₂Hom, eval₂_eq']
    refine key (R := ℝ) (W3 (n+1) (hwω n u v)) (fun s => ∏ i, (Sum.elim (fun a : Fin 3 => u a) (fun a : Fin 3 => v a) i) ^ s i) fun e _ => ?_
    simp [mon, Fintype.prod_sum_type, Fin.prod_univ_three, W3, hwω, hw, dig]
    ring

/-- `(u+v)^d` in each coordinate. -/
noncomputable def binH (d : ℕ) : H6 := ∏ a : Fin 3, (X (.inl a) + X (.inr a)) ^ d

theorem Hom.one : Hom 0 1 := fun s hs a => by
  have : s = 0 := by
    by_contra h
    rw [mem_support_iff, coeff_one, if_neg (Ne.symm h)] at hs
    exact hs rfl
  simp [this]

theorem Hom.monomial {d : ℕ} (s : (Fin 3 ⊕ Fin 3) →₀ ℕ) (c : ℕ) (h : ∀ a, s (.inl a) + s (.inr a) = d) : Hom d (monomial s c) := by
  classical
  exact fun t ht a => by
    have := support_monomial_subset ht
    rw [Finset.mem_singleton.mp this]; exact h a

/-- degree `d a` in the coordinate `a` -/
def HomV (d : Fin 3 → ℕ) (F : H6) : Prop := ∀ s ∈ F.support, ∀ a : Fin 3, s (.inl a) + s (.inr a) = d a
theorem HomV.mul {d e F G} (h : HomV d F) (h' : HomV e G) : HomV (d + e) (F * G) := fun s hs a => by
  classical
  obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp (support_mul F G hs)
  have h1 := h x hx a
  have h2 := h' y hy a
  simp only [Finsupp.add_apply, Pi.add_apply]
  omega
theorem HomV.one : HomV 0 1 := fun s hs a => by simpa using Hom.one s hs a
theorem HomV.pow {d F} (h : HomV d F) : ∀ n : ℕ, HomV (n • d) (F ^ n)
  | 0 => by simpa using HomV.one
  | n + 1 => by rw [pow_succ, succ_nsmul]; exact (HomV.pow h n).mul h
theorem HomV.lin (a : Fin 3) : HomV (fun b => if b = a then 1 else 0) (X (.inl a) + X (.inr a)) := fun s hs b => by
  classical
  rcases Finset.mem_union.mp (support_add hs) with k | k <;>
  · rw [support_X, Finset.mem_singleton] at k
    rw [k]
    by_cases h : b = a
    · simp [h]
    · simp [h, Ne.symm h]

theorem hom_binH (d : ℕ) : Hom d (binH d) := by
  have h : HomV (fun _ => d) (binH d) := by
    unfold binH
    rw [Fin.prod_univ_three]
    have := (((HomV.lin 0).pow d).mul ((HomV.lin 1).pow d)).mul ((HomV.lin 2).pow d)
    convert this using 1
    funext a; fin_cases a <;> simp
  exact h

theorem hval_binH (d : ℕ) (u v) : hval u v (binH d) = Jv d u v := by
  simp [binH, hval, Fin.prod_univ_three, Jv, mul_comm]

/-- The packed number of `binH d` in the layout with the digits below `m`. -/
def binN (V m d : ℕ) : ℕ :=
  Nat.mul (Nat.mul (Nat.pow (Nat.add 1 (Nat.shiftLeft 1 V)) d) (Nat.pow (Nat.add 1 (Nat.shiftLeft 1 (Nat.mul V m))) d))
    (Nat.pow (Nat.add 1 (Nat.shiftLeft 1 (Nat.mul (Nat.mul V m) m))) d)

theorem hnum_binH (V m d : ℕ) : hnum V m (binH d) = binN V m d := by
  show _ = (1 + 1 <<< V) ^ d * (1 + 1 <<< (V*m)) ^ d * (1 + 1 <<< (V*m*m)) ^ d
  simp [binH, hnum, Fin.prod_univ_three, pt, stride, Nat.one_shiftLeft, mul_assoc]

theorem hsum_binH (d : ℕ) : hsum (binH d) = 2 ^ (3 * d) := by
  simp [binH, hsum, Fin.prod_univ_three]
  ring

end P24.Sep
