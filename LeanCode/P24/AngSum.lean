import P24.AngBits

/-! # The angles at a vertex, as the sum over the list of corners of the checker -/

namespace P24.Ang
open P24 CaseGeometry Finset
noncomputable section

theorem inner_sum (A u y : ℕ) (f : ℕ → ℝ) (l : List ℕ) (n : ℕ) :
    ((Nat.rec (motive := fun _ => List ℕ) l (fun x jh =>
      bif adj A u x && adj A x y then (Nat.add (Nat.add (Nat.mul 1024 u) (Nat.mul 32 x)) y) :: jh else jh) n : List ℕ).map f).sum =
    (l.map f).sum + ∑ x ∈ range n, if adj A u x = true ∧ adj A x y = true then f (1024 * u + 32 * x + y) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih]
    show ((bif adj A u n && adj A n y then _ :: _ else _ : List ℕ).map f).sum = _
    cases h1 : adj A u n <;> cases h2 : adj A n y <;> simp [add_comm]
theorem list_sum (A u : ℕ) (f : ℕ → ℝ) : ((cornersAt A u).map f).sum =
    ∑ y ∈ range 24, ∑ x ∈ range y, if adj A u y = true ∧ adj A u x = true ∧ adj A x y = true then f (1024 * u + 32 * x + y) else 0 := by
  unfold cornersAt
  generalize 24 = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    show ((bif adj A u n then _ else _ : List ℕ).map f).sum = _
    cases h1 : adj A u n with
    | false => simp
    | true =>
      simp only [cond_true, true_and]
      exact inner_sum A u n f _ n

/-- a symmetric family with zero diagonal: the sum over `j < k` is half of the whole sum -/
theorem half_sum (F : Label → Label → ℝ) (hs : ∀ j k, F j k = F k j) (h0 : ∀ j, F j j = 0) :
    2 * ∑ j, ∑ k, (if j < k then F j k else 0) = ∑ j, ∑ k, F j k := by
  have e : ∑ j, ∑ k, (if j < k then F j k else 0) = ∑ j, ∑ k, (if k < j then F j k else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hs]
  rw [two_mul]; nth_rewrite 2 [e]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases lt_trichotomy j k with h | h | h
  · rw [if_pos h, if_neg (asymm h), add_zero]
  · subst h; simp [h0]
  · rw [if_neg (asymm h), if_pos h, zero_add]

theorem angle_comm (u v w : ℝ) : angle u v w = angle u w v := by
  unfold angle; rw [mul_comm v w, mul_comm (1 - v ^ 2)]

theorem ang_code (Z : Config) {u x y : ℕ} (hx : x < 32) (hy : y < 32) : ang Z (1024 * u + cp x y) =
    angle (prod Z (vx x) (vx y)) (prod Z (vx u) (vx x)) (prod Z (vx u) (vx y)) := by
  unfold cp ang
  cases Nat.blt x y with
  | true =>
    show angle (prod Z (vx ((1024 * u + (32 * x + y)) / 32 % 32)) (vx ((1024 * u + (32 * x + y)) % 32))) (prod Z (vx ((1024 * u + (32 * x + y)) / 1024)) (vx ((1024 * u + (32 * x + y)) / 32 % 32)))
      (prod Z (vx ((1024 * u + (32 * x + y)) / 1024)) (vx ((1024 * u + (32 * x + y)) % 32))) = _
    rw [show (1024 * u + (32 * x + y)) / 1024 = u by omega, show (1024 * u + (32 * x + y)) / 32 % 32 = x by omega,
      show (1024 * u + (32 * x + y)) % 32 = y by omega]
  | false =>
    show angle (prod Z (vx ((1024 * u + (32 * y + x)) / 32 % 32)) (vx ((1024 * u + (32 * y + x)) % 32))) (prod Z (vx ((1024 * u + (32 * y + x)) / 1024)) (vx ((1024 * u + (32 * y + x)) / 32 % 32)))
      (prod Z (vx ((1024 * u + (32 * y + x)) / 1024)) (vx ((1024 * u + (32 * y + x)) % 32))) = _
    rw [show (1024 * u + (32 * y + x)) / 1024 = u by omega, show (1024 * u + (32 * y + x)) / 32 % 32 = y by omega,
      show (1024 * u + (32 * y + x)) % 32 = x by omega, prod_comm Z (vx y), angle_comm]

/-- the angles at the vertex `u` of the numbering -/
theorem corner_sum {Y : Config} {A : Faceted Y} {M : ℕ} {σ : Equiv.Perm Label} (h12 : S12) (h16 : S16) (hY : Low Y) (hσ : Num A M σ)
    {u : ℕ} (hu : u < 24) : ((cornersAt M u).map (ang fun i => Y (σ i))).sum = 2 * Real.pi := by
  classical
  set Z : Config := fun i => Y (σ i) with hZ
  set i := σ (vx u) with hi
  have sy (a b : Label) : A.tab a b = A.tab b a := A.mask_sym a b
  have lp (a : Label) : A.tab a a = false := A.mask_loop a
  have ne {a b : Label} (h : A.tab a b = true) : a ≠ b := fun e => by rw [e, lp] at h; exact absurd h (by decide)
  let F : Label → Label → ℝ := fun j k => if A.tab i j = true ∧ A.tab i k = true ∧ A.tab j k = true then
    angle (prod Y j k) (prod Y i j) (prod Y i k) else 0
  have Fs (j k : Label) : F j k = F k j := by
    show (if _ then _ else _) = (if _ then _ else _)
    rw [sy k j, prod_comm Y k j, angle_comm _ (prod Y i k)]
    congr 1; exact propext ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  have F0 (j : Label) : F j j = 0 := if_neg fun h => by rw [lp] at h; exact absurd h.2.2 (by decide)
  have h := (h12 Y hY A).2.1 i
  have e1 : ∑ j, ∑ k, (if j < k then F j k else 0) = 2 * Real.pi := by
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hjk : j < k
    · rw [if_pos hjk]
      show (if _ then _ else _) = (if _ then _ else _)
      congr 1; refine propext ⟨fun ⟨a, b, c⟩ => ⟨hjk, ?_, ?_, ?_⟩, fun ⟨_, t, a, b⟩ => ?_⟩
      · exact h16 Y hY A (triangle_in_faces A.mask_sym ⟨ne a, ne c, (ne b).symm, a, c, (sy _ _).trans b⟩)
      · exact ne a
      · exact ne b
      · obtain ⟨-, -, -, x, y, z⟩ := A.tile_triangle a b hjk.ne t; exact ⟨x, (sy _ _).trans z, y⟩
    · rw [if_neg hjk, if_neg fun h => hjk h.1]
  have e2 : ∑ j, ∑ k, (if j < k then F (σ j) (σ k) else 0) = 2 * Real.pi := by
    have a := half_sum F Fs F0
    have b := half_sum (fun j k => F (σ j) (σ k)) (fun j k => Fs _ _) (fun j => F0 _)
    have c : ∑ j, ∑ k, F (σ j) (σ k) = ∑ j, ∑ k, F j k := by
      rw [← Equiv.sum_comp σ (fun j => ∑ k, F j k)]
      exact Finset.sum_congr rfl fun j _ => Equiv.sum_comp σ (fun k => F (σ j) k)
    rw [c, ← a, e1] at b; linarith
  rw [← e2, list_sum, Finset.sum_range, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e3 (g : ℕ → ℝ) : ∑ x ∈ range k.val, g x = ∑ j : Label, if j < k then g j.val else 0 := by
    refine Eq.trans ?_ ((Finset.sum_range (n := 24) fun x => if x < k.val then g x else 0).trans
      (Finset.sum_congr rfl fun j _ => by simp only [Fin.lt_def]))
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext x; simp only [Finset.mem_range, Finset.mem_filter]; have := k.isLt; omega
  rw [e3]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjk : j < k
  · rw [if_pos hjk, if_pos hjk]
    show _ = (if _ then _ else _)
    have t (a b : Label) : A.tab (σ a) (σ b) = adj M a.val b.val := by rw [hσ, tab_adj]
    have tu (a : Label) : A.tab i (σ a) = adj M u a.val := by rw [hi, t, vx_val hu]
    rw [tu, tu, t]
    have hj := j.isLt; have hk := k.isLt
    have v : ang Z (1024 * u + 32 * j.val + k.val) = angle (prod Y (σ j) (σ k)) (prod Y i (σ j)) (prod Y i (σ k)) := by
      unfold ang
      rw [show (1024 * u + 32 * j.val + k.val) / 1024 = u by omega, show (1024 * u + 32 * j.val + k.val) / 32 % 32 = j.val by omega,
        show (1024 * u + 32 * j.val + k.val) % 32 = k.val by omega, vx_fin, vx_fin]; rfl
    rw [v]
    congr 1; exact propext ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  · rw [if_neg hjk, if_neg hjk]
end
end P24.Ang
