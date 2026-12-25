import P24.PriceStmt
import P24.PriceSum
/-! # The Gram numbers of a price table are positive semidefinite on a labelled triangulation -/
set_option linter.style.longLine false
namespace P24.Price
open Finset CaseGeometry Hull24
open scoped RealInnerProductSpace
open T24.Price (Tb Fa dg)
noncomputable section
/-- a value for the diagonal, one for the edges, one for the other pairs -/
def tri3 (G : AdjTable) (A : Label → ℝ) (B C : Label → Label → ℝ) (i j : Label) : ℝ := if i = j then A i else if G i j = true then B i j else C i j
section
variable {G : AdjTable} (m : Mesh G)
include m
/-- the row `(p, q)` -/
def row (G : AdjTable) (p q : Label → ℝ) : Label → Label → ℝ := fun i j =>
  24 * tri3 G (fun i => p i * p i + deg G i * (q i * q i)) (fun i j => p i * q j + q i * p j + 2 * (q i * q j)) (fun i j => (com G i j).card * (q i * q j)) i j -
    (p i + deg G i * q i) * (p j + deg G j * q j)
def vec (G : AdjTable) (p q : Label → ℝ) (v i : Label) : ℝ := (if v = i then p i else 0) + (if G i v = true then q i else 0) - (p i + deg G i * q i) / 24
theorem row_eq (p q : Label → ℝ) (i j : Label) : row G p q i j = ∑ v, 24 * (vec G p q v i * vec G p q v j) := by
  have cnt (i : Label) (x : ℝ) : ∑ v, (if G i v = true then x else 0) = deg G i * x := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  have one (i : Label) : ∑ v, ((if v = i then p i else 0) + (if G i v = true then q i else 0)) = p i + deg G i * q i := by
    rw [sum_add_distrib, cnt, sum_ite_eq' univ i fun _ => p i, if_pos (mem_univ _)]
  have two : ∑ v, ((if v = i then p i else 0) + (if G i v = true then q i else 0)) * ((if v = j then p j else 0) + (if G j v = true then q j else 0)) =
      tri3 G (fun i => p i * p i + deg G i * (q i * q i)) (fun i j => p i * q j + q i * p j + 2 * (q i * q j)) (fun i j => (com G i j).card * (q i * q j)) i j := by
    have e1 : ∑ v, (if v = i then p i else 0) * ((if v = j then p j else 0) + (if G j v = true then q j else 0)) = p i * ((if i = j then p j else 0) + if G j i = true then q j else 0) := by
      simp only [ite_mul, zero_mul]; rw [sum_ite_eq' univ i fun v => p i * ((if v = j then p j else 0) + if G j v = true then q j else 0), if_pos (mem_univ _)]
    have e2 : ∑ v, (if G i v = true then q i else 0) * (if v = j then p j else 0) = (if G i j = true then q i else 0) * p j := by
      simp only [mul_ite, mul_zero]; rw [sum_ite_eq' univ j fun v => (if G i v = true then q i else 0) * p j, if_pos (mem_univ _)]
    have e3 : ∑ v, (if G i v = true then q i else 0) * (if G j v = true then q j else 0) = (com G i j).card * (q i * q j) := by
      have : (com G i j).card * (q i * q j) = ∑ v ∈ com G i j, q i * q j := by rw [sum_const, nsmul_eq_mul]
      rw [this, ← univ_inter (com G i j), ← sum_ite_mem]
      refine sum_congr rfl fun v _ => ?_
      have : v ∈ com G i j ↔ G i v = true ∧ G j v = true := by unfold com; rw [mem_inter, hood_mem, hood_mem]
      simp only [this]
      by_cases h : G i v = true <;> by_cases k : G j v = true <;> simp [h, k]
    have : ∑ v, ((if v = i then p i else 0) + (if G i v = true then q i else 0)) * ((if v = j then p j else 0) + (if G j v = true then q j else 0)) =
        p i * ((if i = j then p j else 0) + if G j i = true then q j else 0) + (if G i j = true then q i else 0) * p j + (com G i j).card * (q i * q j) := by
      rw [← e1, ← e2, ← e3, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
    rw [this]; unfold tri3
    by_cases ij : i = j
    · subst ij; rw [if_pos rfl, if_pos rfl, m.loop i]
      have : (com G i i).card = deg G i := by unfold com deg; rw [inter_self]
      rw [this]; simp
    · rw [if_neg ij, if_neg ij, m.sym j i]
      by_cases k : G i j = true
      · rw [if_pos k, if_pos k, if_pos k, show (com G i j).card = 2 from m.adj i j k]; push_cast; ring
      · rw [if_neg k, if_neg k, if_neg k]; ring
  unfold row vec
  rw [← two, ← mul_sum]
  have : ∑ v, ((if v = i then p i else 0) + (if G i v = true then q i else 0) - (p i + deg G i * q i) / 24) * ((if v = j then p j else 0) + (if G j v = true then q j else 0) - (p j + deg G j * q j) / 24) =
      ∑ v, ((if v = i then p i else 0) + (if G i v = true then q i else 0)) * ((if v = j then p j else 0) + (if G j v = true then q j else 0)) -
      (∑ v, ((if v = i then p i else 0) + (if G i v = true then q i else 0))) * ((p j + deg G j * q j) / 24) - (∑ v, ((if v = j then p j else 0) + (if G j v = true then q j else 0))) * ((p i + deg G i * q i) / 24) +
      ∑ v : Label, (p i + deg G i * q i) / 24 * ((p j + deg G j * q j) / 24) := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_congr rfl fun v _ => by ring
  rw [this, one, one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
variable {Y : Config} (hY : ∀ i, ‖Y i‖ = 1)
include hY
theorem row_pos (p q : Label → ℝ) (n : ℕ) : 0 ≤ ∑ i, ∑ j, row G p q i j * Zonal.P n (prod Y i j) := by
  have : ∑ i, ∑ j, row G p q i j * Zonal.P n (prod Y i j) = ∑ v, 24 * ∑ i, ∑ j, vec G p q v i * vec G p q v j * Zonal.P n (prod Y i j) := by
    simp only [row_eq m, mul_sum, sum_mul]
    rw [sum_comm' (s := univ) (t := fun _ => univ) (t' := univ) (s' := fun _ => univ) (by simp)]
    rw [sum_comm]
    refine (sum_congr rfl fun i _ => sum_comm).trans ?_
    rw [sum_comm]
    exact sum_congr rfl fun v _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [this]
  exact sum_nonneg fun v _ => mul_nonneg (by norm_num) (zonal_weights _ hY n)
end
theorem list_pos {α : Type} (l : List α) (F : α → Label → Label → ℝ) (w : Label → Label → ℝ) (h : ∀ r ∈ l, 0 ≤ ∑ i, ∑ j, F r i j * w i j) :
    0 ≤ ∑ i, ∑ j, (l.map fun r => F r i j).sum * w i j := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
    exact add_nonneg (h a List.mem_cons_self) (ih fun r hr => h r (List.mem_cons_of_mem _ hr))
theorem list_comb (z pq : List ℕ) (f g h : ℕ → ℤ) : ((24 * ((z.map f).sum + (pq.map g).sum) - (pq.map h).sum : ℤ) : ℝ) =
    (z.map fun r => 24 * (f r : ℝ)).sum + (pq.map fun r => 24 * (g r : ℝ) - (h r : ℝ)).sum := by
  induction z with
  | nil =>
    induction pq with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at ih ⊢; push_cast at ih ⊢; linarith
  | cons a l ih => simp only [List.map_cons, List.sum_cons] at ih ⊢; push_cast at ih ⊢; linarith
/-- the Gram number of the pair `i j` for the factor `x`, times `DEN` -/
def gram (G : AdjTable) (T : Tb) (a : Label → ℕ) (x : Fa) (i j : Label) : ℝ :=
  tri3 G (fun i => (Zd T (a i) x : ℝ)) (fun i j => (Ze T (a i) (a j) x : ℝ)) (fun i j => (Zm T (com G i j).card (a i) (a j) x : ℝ)) i j
section
variable {G : AdjTable} (m : Mesh G) {T : Tb} {a : Label → ℕ} (hd : ∀ i, dg T (a i) = deg G i)
include hd
theorem gram_eq (x : Fa) (i j : Label) : gram G T a x i j = (x.z.map fun r => 24 * ((ent r (a i) : ℝ) * ent r (a j))).sum +
    (x.pq.map fun r => row G (fun i => ent r (a i)) (fun i => ent r (T.n + a i)) i j).sum := by
  unfold gram tri3 row tri3
  by_cases ij : i = j
  · subst ij; simp only [if_true]
    unfold Zd; rw [list_comb]; unfold rs; rw [hd]; push_cast; rfl
  · by_cases k : G i j = true
    · simp only [ij, k, if_true, if_false]
      unfold Ze; rw [list_comb]; unfold rs; rw [hd, hd]; push_cast; rfl
    · simp only [ij, k, if_false]
      unfold Zm
      rw [← List.sum_map_mul_left, list_comb]; unfold rs; rw [hd, hd]; push_cast; rfl
include m
theorem gram_pos {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) (x : Fa) (n : ℕ) : 0 ≤ ∑ i, ∑ j, gram G T a x i j * Zonal.P n (prod Y i j) := by
  simp only [gram_eq hd, add_mul, sum_add_distrib]
  refine add_nonneg (list_pos _ (fun r i j => 24 * ((ent r (a i) : ℝ) * ent r (a j))) _ fun r _ => ?_) (list_pos _ (fun r => row G (fun i => ent r (a i)) (fun i => ent r (T.n + a i))) _ fun r _ => row_pos m hY _ _ n)
  have := mul_nonneg (show (0:ℝ) ≤ 24 by norm_num) (zonal_weights (fun i => (ent r (a i) : ℝ)) hY n)
  rw [mul_sum] at this
  refine this.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [mul_sum]; exact sum_congr rfl fun j _ => by unfold prod; ring
/-- **the harmonic part of the energy bound** -/
theorem leg_pos {Y : Config} (hY : ∀ i, ‖Y i‖ = 1) :
    0 ≤ ∑ i, ∑ j, tri3 G (fun i => leg T (Zd T (a i)) 1) (fun i j => leg T (Ze T (a i) (a j)) (prod Y i j)) (fun i j => leg T (Zm T (com G i j).card (a i) (a j)) (prod Y i j)) i j := by
  have e (i j : Label) : tri3 G (fun i => leg T (Zd T (a i)) 1) (fun i j => leg T (Ze T (a i) (a j)) (prod Y i j)) (fun i j => leg T (Zm T (com G i j).card (a i) (a j)) (prod Y i j)) i j =
      (∑ k ∈ range T.fac.length, gram G T a (T.fac.getD k ⟨[], []⟩) i j * Zonal.P (k + 1) (prod Y i j)) / DEN := by
    unfold gram tri3 leg
    by_cases ij : i = j
    · subst ij
      have : prod Y i i = 1 := by unfold prod; rw [real_inner_self_eq_norm_sq, hY]; norm_num
      simp only [if_true, this]
    · by_cases k : G i j = true
      · simp only [ij, k, if_true, if_false]
      · simp only [ij, k, if_false, Bool.false_eq_true]
  simp only [e, ← sum_div]
  refine div_nonneg ?_ (by unfold DEN; positivity)
  rw [(sum_congr rfl fun i _ => sum_comm : ∑ i, ∑ j, ∑ k ∈ range T.fac.length, gram G T a (T.fac.getD k ⟨[], []⟩) i j * Zonal.P (k + 1) (prod Y i j) = ∑ i, ∑ k ∈ range T.fac.length, ∑ j, _), sum_comm]
  exact sum_nonneg fun k _ => gram_pos m hd hY _ _
end
end
end P24.Price
