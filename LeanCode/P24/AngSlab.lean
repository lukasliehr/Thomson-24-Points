import P24.AngFace
import P24.AngLow

/-! # The stored slabs contain the tables at the nodes -/
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
set_option maxRecDepth 20000
set_option linter.style.longLine false
namespace P24.Ang
open Finset T24.Nodes P24.Walk
noncomputable section

theorem horner (W : ℕ) (g : ℕ → ℕ) : ∀ n s a0, (List.range' s n).foldr (fun k a => a * W + g k) a0 = a0 * W^n + ∑ i ∈ range n, g (s + i) * W^i
  | 0, s, a0 => by simp
  | n+1, s, a0 => by
    rw [List.range'_succ, List.foldr_cons, horner W g n (s+1) a0, sum_range_succ', add_mul, sum_mul, pow_succ, pow_zero, mul_one, add_zero, ← add_assoc]
    congr 1; congr 1
    · ring
    · exact sum_congr rfl fun i _ => by rw [pow_succ, show s + 1 + i = s + (i + 1) by ring]; ring
theorem rec_foldl {α : Type} (h : α → ℕ → ℕ) : ∀ (l : List α) (a : ℕ),
    (List.rec (motive := fun _ => ℕ → ℕ) (fun a => a) (fun J _ ih a => ih (h J a)) l : ℕ → ℕ) a = l.foldl (fun a J => h J a) a
  | [], a => rfl
  | J :: l, a => rec_foldl h l (h J a)
theorem strongR_eq : strongR = ((List.range' 8 18).reverse).map nva := by
  rw [show (List.range' 8 18).reverse = [25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8] from by decide]
  simp [strongR, nva, T24.One.nvL, weakV, strongV]

theorem pn_two (g : Fin 18 → Fin 18 → ℕ) : ∑ i : Fin 18, ∑ j : Fin 18, g i j * 2^(1152 * (i : ℕ) + 64 * (j : ℕ)) = pn 324 fun k => g (rw' k) (cl' k) := by
  unfold pn pl
  rw [← sum_product', univ_product_univ]
  refine sum_nbij' (fun p : Fin 18 × Fin 18 => (⟨18 * p.1 + p.2, by omega⟩ : Fin 324)) (fun k => (rw' k, cl' k)) (by simp) (by simp) ?_ ?_ ?_
  · rintro ⟨a, b⟩ -; refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · show (18 * (a : ℕ) + b) / 18 = a; omega
    · show (18 * (a : ℕ) + b) % 18 = b; omega
  · intro k _; refine Fin.ext ?_
    show 18 * ((k : ℕ) / 18) + (k : ℕ) % 18 = k; omega
  · rintro ⟨a, b⟩ -
    have h1 : rw' ⟨18 * a + b, by omega⟩ = a := Fin.ext (by show (18 * (a : ℕ) + b) / 18 = a; omega)
    have h2 : cl' ⟨18 * a + b, by omega⟩ = b := Fin.ext (by show (18 * (a : ℕ) + b) % 18 = b; omega)
    show g a b * 2^(1152 * (a : ℕ) + 64 * (b : ℕ)) = g (rw' ⟨18 * a + b, by omega⟩) (cl' ⟨18 * a + b, by omega⟩) * 2^(64 * (18 * (a : ℕ) + b))
    rw [h1, h2, show 64 * (18 * (a : ℕ) + b) = 1152 * a + 64 * b by ring]

theorem pk_eq (f : Nv → Nv → ℕ) : pk f = pn 324 fun k => f (nva (8 + rw' k)) (nva (8 + cl' k)) := by
  have inner (J : Nv) (a : ℕ) : (List.rec (motive := fun _ => ℕ → ℕ) (fun a => a) (fun L _ jh a => jh (Nat.add (Nat.mul a 18446744073709551616) (f J L))) strongR : ℕ → ℕ) a =
      a * 2^1152 + ∑ l ∈ range 18, f J (nva (8 + l)) * 2^(64 * l) := by
    refine (rec_foldl (fun L a => a * 18446744073709551616 + f J L) strongR a).trans ?_
    rw [strongR_eq, List.foldl_map, List.foldl_reverse]
    refine (horner 18446744073709551616 (fun l => f J (nva l)) 18 8 a).trans ?_
    rw [show (18446744073709551616 : ℕ) = 2^64 by norm_num, ← pow_mul]
    exact congrArg _ (sum_congr rfl fun i _ => by rw [← pow_mul])
  have rc {α : Type} (g h : α → ℕ → ℕ) (e : ∀ x a, g x a = h x a) : ∀ (l : List α) (a : ℕ), (List.rec (motive := fun _ => ℕ → ℕ) (fun a => a) (fun J _ ih a => ih (g J a)) l : ℕ → ℕ) a =
      (List.rec (motive := fun _ => ℕ → ℕ) (fun a => a) (fun J _ ih a => ih (h J a)) l : ℕ → ℕ) a := by
    intro l; induction l with
    | nil => intro a; rfl
    | cons J l ih => intro a; show _ = (List.rec (motive := fun _ => ℕ → ℕ) (fun a => a) (fun J _ ih a => ih (h J a)) l : ℕ → ℕ) (h J a); rw [← e, ← ih]
  have outer : pk f = (List.rec (motive := fun _ => ℕ → ℕ) (fun a => a) (fun J _ ih a => ih (a * 2^1152 + ∑ l ∈ range 18, f J (nva (8 + l)) * 2^(64 * l))) strongR : ℕ → ℕ) 0 := by
    exact rc _ _ inner strongR 0
  rw [outer]
  refine (rec_foldl (fun J a => a * 2^1152 + ∑ l ∈ range 18, f J (nva (8 + l)) * 2^(64 * l)) strongR 0).trans ?_
  rw [strongR_eq, List.foldl_map, List.foldl_reverse]
  refine (horner (2^1152) (fun j => ∑ l ∈ range 18, f (nva j) (nva (8 + l)) * 2^(64 * l)) 18 8 0).trans ?_
  rw [zero_mul, zero_add, ← pn_two fun i j => f (nva (8 + i)) (nva (8 + j)), sum_range]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range, sum_mul]
  exact sum_congr rfl fun j _ => by rw [mul_assoc, ← pow_mul, ← pow_add, add_comm (64 * (j : ℕ))]

theorem slab_all : ∀ n : Fin 26, slabEq (nva n) (sb n) = true := by decide +kernel

theorem val_lt (r p : ℕ) : val r p < 2^44 := lt_of_le_of_lt (Nat.and_le_right) (by decide)
theorem low_lt (r p : ℕ) : low r p < 2^44 := by
  have : low r p ≤ val r p := by rw [low_eq]; exact Nat.sub_le _ _
  exact this.trans_lt (val_lt r p)

/-- **The lanes of a slab.** `q`, `r` are the nodes of lane `k` -/
theorem slab_at (n : Fin 26) (k : Fin 324) : ∀ q r : ℕ, q = 8 + rw' k → r = 8 + cl' k →
    (sv (sb n).a k : ℝ) = tv n q r + tv q n r + tv r n q ∧ (sv (sb n).t0 k : ℝ) = tl n q r ∧ (sv (sb n).t1 k : ℝ) = tl q n r ∧ (sv (sb n).t2 k : ℝ) = tl r n q ∧
    (sv (sb n).e0 k : ℝ) = el n q r ∧ (sv (sb n).e1 k : ℝ) = el q n r ∧ (sv (sb n).e2 k : ℝ) = el r n q := by
  rintro q r rfl rfl
  have h := slab_all n
  unfold slabEq at h
  have sp {a b : Bool} (h : T24.Curv.both a b = true) : a = true ∧ b = true := by cases a <;> cases b <;> simp_all [T24.Curv.both]
  obtain ⟨h0, h⟩ := sp h
  obtain ⟨h1, h2⟩ := sp h
  obtain ⟨t0, h1⟩ := sp h1
  obtain ⟨t1, t2⟩ := sp h1
  obtain ⟨e0, h2⟩ := sp h2
  obtain ⟨e1, e2⟩ := sp h2
  have mm (j : ℕ) (hj : j < 26) : (nva j).m = j := (nva_mem j hj).2
  have m0 := mm n n.2
  have mq := mm (8 + rw' k) (by omega)
  have mr := mm (8 + cl' k) (by omega)
  have go {f : Nv → Nv → ℕ} {c : ℕ} (h : Nat.beq (pk f) c = true) (hf : ∀ J L, f J L < 2^64) : sv c k = f (nva (8 + rw' k)) (nva (8 + cl' k)) := by
    rw [← Nat.eq_of_beq_eq_true h, pk_eq]; exact sv_pn (fun k => hf _ _) k
  have lt (r p : ℕ) : low r p < 2^64 := (low_lt r p).trans (by decide)
  have r0 := go h0 fun J L => by
    have := val_lt (nva n).t (pos J.m L.m); have := val_lt J.t (pos (nva n).m L.m); have := val_lt L.t (pos (nva n).m J.m)
    show val _ _ + val _ _ + val _ _ < 2^64; omega
  have r1 := go t0 fun J L => lt _ _
  have r2 := go t1 fun J L => lt _ _
  have r3 := go t2 fun J L => lt _ _
  have r4 := go e0 fun J L => lt _ _
  have r5 := go e1 fun J L => lt _ _
  have r6 := go e2 fun J L => lt _ _
  simp only [m0, mq, mr] at r0 r1 r2 r3 r4 r5 r6
  refine ⟨?_, congrArg _ r1, congrArg _ r2, congrArg _ r3, congrArg _ r4, congrArg _ r5, congrArg _ r6⟩
  rw [r0]; unfold tv; exact (Nat.cast_add _ _).trans (congrArg (· + _) (Nat.cast_add _ _))
end
end P24.Ang
