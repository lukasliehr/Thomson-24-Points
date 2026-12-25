import P24.RefRoot
import P24.Stationary
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.WithLp

/-! The rotations act on the reference family; the critical configuration is stationary: the variation of the two
parameters that follows the force at the first point is the force field itself, by equivariance. -/

namespace P24.Ref
open Finset Filter
open scoped RealInnerProductSpace Topology
noncomputable section

private def symLin (k : Fin 24) : V →ₗ[ℝ] V where
  toFun v := WithLp.toLp 2 (act k v)
  map_add' x y := by
    ext i; simp only [act, PiLp.add_apply, mul_add, sum_add_distrib]
  map_smul' c x := by
    ext i; simp only [act, PiLp.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply]
    exact sum_congr rfl fun _ _ => by ring

private def symIso (k : Fin 24) : V →ₗᵢ[ℝ] V where
  toLinearMap := symLin k
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq3, norm_sq3]
    have h := dot_act k x x
    simp only [dot, ← sq] at h
    exact h

/-- The rotation with label `k` as an isometry. -/
def symMap (k : Fin 24) : V ≃ₗᵢ[ℝ] V := (symIso k).toLinearIsometryEquiv rfl

theorem symMap_apply (k : Fin 24) (v : V) (i : Fin 3) : symMap k v i = act k v i := rfl

theorem conf_ofLp (b c : ℝ) (g : Fin 24) : (conf b c g).ofLp = act g (xv b c) := funext fun i => conf_apply b c g i

theorem sym_conf (b c : ℝ) (k g : Fin 24) : symMap k (conf b c g) = conf b c (mul k g) := by
  ext i
  rw [symMap_apply, conf_apply, conf_ofLp, act_act]

theorem force_act (b c : ℝ) (k i : Fin 24) :
    symMap k (rowForce (conf b c) i) = rowForce (conf b c) (mul k i) := by
  have tr (x y : V) : symMap k (forceTerm x y) = forceTerm (symMap k x) (symMap k y) := by
    rw [forceTerm, forceTerm, map_smul, map_sub, map_smul, ← (symMap k).map_sub x y, (symMap k).norm_map,
      (symMap k).inner_map_map]
  calc
    _ = ∑ j, symMap k (forceTerm (conf b c i) (conf b c j)) := map_sum _ _ _
    _ = ∑ j, forceTerm (conf b c (mul k i)) (conf b c (lperm k j)) :=
      sum_congr rfl fun j _ => by rw [tr, sym_conf, sym_conf]; rfl
    _ = _ := Equiv.sum_comp (lperm k) fun j => forceTerm (conf b c (mul k i)) (conf b c j)

theorem conf_diff (b c d e : ℝ) (i : Fin 24) :
    DifferentiableAt ℝ (fun t => conf (b + t * d) (c + t * e) i) 0 := by
  have lb : DifferentiableAt ℝ (fun t : ℝ => b + t * d) 0 := by fun_prop
  have lc : DifferentiableAt ℝ (fun t : ℝ => c + t * e) 0 := by fun_prop
  have ls : DifferentiableAt ℝ (fun t : ℝ => scale (b + t * d) (c + t * e)) 0 := by
    have p : (0:ℝ) < 1 + (b + 0 * d) ^ 2 + (c + 0 * e) ^ 2 := by positivity
    have q : DifferentiableAt ℝ (fun t : ℝ => 1 + (b + t * d) ^ 2 + (c + t * e) ^ 2) 0 := by fun_prop
    exact (q.sqrt p.ne').inv (Real.sqrt_pos.mpr p).ne'
  apply (differentiableAt_piLp 2).mpr
  intro k
  simp only [conf_apply, act]
  refine DifferentiableAt.fun_sum fun l _ => DifferentiableAt.const_mul ?_ _
  fin_cases l
  · exact ls
  · exact lb.mul ls
  · exact lc.mul ls

theorem conf_zero (b c : ℝ) : (conf b c 0).ofLp = xv b c := by rw [conf_ofLp, act_zero]

theorem _root_.P24.Critical.inQ {b c : ℝ} (h : Critical b c) : InQ b c := ⟨h.1, h.2.1⟩

theorem stationary_of_critical {b c : ℝ} (hc : Critical b c) (had : admissible (conf b c)) : stationary (conf b c) := by
  have hq := hc.inQ
  let A := rowForce (conf b c)
  let s := scale b c
  have s0 : s ≠ 0 := (scale_pos b c).ne'
  let d := (A 0 1 * s - A 0 0 * (b * s)) / s ^ 2
  let e := (A 0 2 * s - A 0 0 * (c * s)) / s ^ 2
  let Z : ℝ → Config := fun t => conf (b + t * d) (c + t * e)
  have zz : Z 0 = conf b c := by simp [Z]
  have pb : HasDerivAt (fun t : ℝ => b + t * d) d 0 :=
    (((hasDerivAt_id' (0:ℝ)).mul_const d).const_add b).congr_deriv (one_mul d)
  have pc : HasDerivAt (fun t : ℝ => c + t * e) e 0 :=
    (((hasDerivAt_id' (0:ℝ)).mul_const e).const_add c).congr_deriv (one_mul e)
  have hD : ∀ i, ∃ v, HasDerivAt (fun t => Z t i) v 0 := fun i => ⟨_, (conf_diff b c d e i).hasDerivAt⟩
  choose D hd using hD
  have ht (i : Fin 24) : ⟪Z 0 i, D i⟫ = 0 := by
    have eq1 : (fun t => ‖Z t i‖ ^ 2) = fun _ : ℝ => (1:ℝ) := by
      funext t; simp only [Z, conf_unit, one_pow]
    have h := (hd i).norm_sq
    rw [eq1] at h
    have e := h.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
    linarith
  have vel (k i : Fin 24) : symMap k (D i) = D (mul k i) := by
    have hm : HasDerivAt (fun t => symMap k (Z t i)) (symMap k (D i)) 0 :=
      (symMap k).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 (hd i)
    have e' : (fun t => symMap k (Z t i)) = (fun t => Z t (mul k i)) := funext fun t => sym_conf _ _ k i
    rw [e'] at hm
    exact hm.unique (hd _)
  have ds (k : Fin 3) : HasDerivAt (fun t => Z t 0 k) (D 0 k) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun w : V => w k) (l' := PiLp.proj 2 (fun _ : Fin 3 => ℝ) k)
      (f := fun t => Z t 0) (f' := D 0) 0 (PiLp.hasFDerivAt_apply (𝕜 := ℝ) (p := 2) (Z 0 0) k) (hd 0)
  have co (t : ℝ) : Z t 0 0 = scale (b + t * d) (c + t * e) ∧ Z t 0 1 = (b + t * d) * Z t 0 0 ∧
      Z t 0 2 = (c + t * e) * Z t 0 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp only [Z, conf_zero] <;> rfl
  have z0 : Z 0 0 0 = s := by rw [(co 0).1]; simp [s]
  have v1 : D 0 1 = d * s + b * D 0 0 := by
    have h := (pb.fun_mul (ds 0)).unique (((ds 1).congr_of_eventuallyEq (Eventually.of_forall fun t => ((co t).2.1).symm)))
    rw [z0, zero_mul, add_zero] at h
    exact h.symm
  have v2 : D 0 2 = e * s + c * D 0 0 := by
    have h := (pc.fun_mul (ds 0)).unique (((ds 2).congr_of_eventuallyEq (Eventually.of_forall fun t => ((co t).2.2).symm)))
    rw [z0, zero_mul, add_zero] at h
    exact h.symm
  have d1 : d * s = A 0 1 - A 0 0 * b := by simp only [d]; field_simp
  have e1 : e * s = A 0 2 - A 0 0 * c := by simp only [e]; field_simp
  have cz (v : V) : ⟪conf b c 0, v⟫ = s * (v 0 + b * v 1 + c * v 2) := by
    rw [inner_sum3, conf_zero, Fin.sum_univ_three]
    show scale b c * v 0 + b * scale b c * v 1 + c * scale b c * v 2 = _
    simp only [s]; ring
  have tD := ht 0
  have tA := rowForce_tangent had 0
  rw [zz, cz] at tD
  rw [cz] at tA
  have tD' := (mul_eq_zero.mp tD).resolve_left s0
  have tA' : A 0 0 + b * A 0 1 + c * A 0 2 = 0 := (mul_eq_zero.mp tA).resolve_left s0
  rw [v1, v2, d1, e1] at tD'
  have w0 : D 0 0 = A 0 0 := by
    have : (1 + b ^ 2 + c ^ 2) * (D 0 0 - A 0 0) = 0 := by linear_combination tD' - tA'
    exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (by positivity))
  have first : D 0 = A 0 := by
    refine ext3 w0 ?_ ?_
    · rw [v1, d1, w0]; ring
    · rw [v2, e1, w0]; ring
  have hDA : D = A := funext fun i => by
    have h := vel i 0
    rw [mul_one', first, force_act, mul_one'] at h
    exact h.symm
  have hE := hasDerivAt_energy (Z := Z) (s := 0) (D := D) (zz.symm ▸ had) hd ht
  obtain ⟨_, g1, g2⟩ := critical_iff.mp hc
  have hF : HasDerivAt (fun t => energy (Z t)) 0 0 := by
    have w := ((wide hq).smooth _ _ d e 0 (by simp) (by simp) pb pc).1
    rw [g1, g2, zero_mul, zero_mul, add_zero] at w
    exact w.congr_of_eventuallyEq (Eventually.of_forall fun t => F_eq _ _)
  have sum0 : ∑ i, ⟪A i, A i⟫ = 0 := by
    have e' := hE.unique hF
    simpa only [zz, hDA, A] using e'
  intro i
  exact inner_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ => real_inner_self_nonneg).mp sum0 i (mem_univ i))

end
end P24.Ref
