import P24.TermGood
import P24.Interface

/-! The labelled graph in relative labels: `g` and `mu g c` are adjacent for the five relative sides `c`, and for `c = 1`
if the diagonal at `g` is present.  All tables below have the relative label as index, no list of 64 graphs is needed. -/

namespace P24.Good
open Finset P24.Term

/-- the five sides -/
def S (c : Label) : Bool := (0x11130 >>> c.val) % 2 == 1
/-- the neighbours of a point; `x` tells whether its diagonal is present -/
def E (x : Bool) (c : Label) : Bool := S c || (c == 1 && x)
/-- number of common neighbours of `g` and `mu g a` -/
def cn (a : Label) (x y : Bool) : ℕ := (univ.filter fun c => (E x c && E y (mu (iv a) c)) = true).card
/-- lower bound of a side in units of `1/10000` -/
def es (c : Label) : ℤ := if c = 4 ∨ c = 5 then 6000 else 5700

instance (i j : Label) : Decidable (Side i j) := by unfold Side; infer_instance
instance (i j : Label) : Decidable (Diag i j) := by unfold Diag; infer_instance

/-- two common neighbours of `0` and `a` -/
def k1 (a : Label) : Label := ![0, 4, 0, 0, 0, 0, 0, 0, 0, 16, 4, 0, 0, 12, 5, 0, 0, 8, 0, 1, 12, 4, 5, 0] a
def k2 (a : Label) : Label := ![0, 5, 0, 0, 0, 0, 0, 0, 0, 8, 1, 0, 0, 0, 1, 0, 0, 16, 0, 0, 16, 12, 8, 0] a

theorem four_one : ∀ g, mu (mu g 4) 1 = mu g 5 := by decide +kernel
theorem iv_mu : ∀ g c, mu g (mu (iv g) c) = c := by decide +kernel
theorem mu_ne : ∀ g a, a ≠ 0 → g ≠ mu g a := by decide +kernel
theorem iv_cancel (g c : Label) : mu (iv g) (mu g c) = c := mu_left_inj g _ _ (iv_mu g (mu g c))

/-! ## The graph -/
theorem side_low : ∀ g c, S c = true →
    ((g, mu g c) ∈ sideB ∨ (mu g c, g) ∈ sideB) ∨ (es c = 5700 ∧ ((g, mu g c) ∈ sideO ∨ (mu g c, g) ∈ sideO)) := by
  decide +kernel
private theorem side_chk : ((sideB ++ sideO).all fun p => S (mu (iv p.1) p.2) && S (mu (iv p.2) p.1)) = true := by decide +kernel
private theorem diag_chk : (quads.all fun q => (mu (iv q.1) q.2.2.1 == 1 && mu (iv q.2.2.1) q.1 == 1) &&
    (mu (iv q.2.1) q.2.2.2 == 1 && mu (iv q.2.2.2) q.2.1 == 1)) = true := by decide +kernel
theorem side_rel : ∀ p ∈ sideB ++ sideO, S (mu (iv p.1) p.2) = true ∧ S (mu (iv p.2) p.1) = true := fun p hp => by
  have := List.all_eq_true.mp side_chk p hp; rwa [Bool.and_eq_true] at this
theorem diag_rel : ∀ q ∈ quads, (mu (iv q.1) q.2.2.1 = 1 ∧ mu (iv q.2.2.1) q.1 = 1) ∧
    (mu (iv q.2.1) q.2.2.2 = 1 ∧ mu (iv q.2.2.2) q.2.1 = 1) := fun q hq => by
  have := List.all_eq_true.mp diag_chk q hq; simpa only [Bool.and_eq_true, beq_iff_eq] using this
/-- the pairs `g, mu g 1` and `mu g 4, mu g 5` are the diagonals of a quadrilateral -/
theorem quad_at : ∀ g, ∃ q ∈ quads,
    (((q.1 = g ∧ q.2.2.1 = mu g 1) ∨ (q.1 = mu g 1 ∧ q.2.2.1 = g)) ∧
      ((q.2.1 = mu g 4 ∧ q.2.2.2 = mu g 5) ∨ (q.2.1 = mu g 5 ∧ q.2.2.2 = mu g 4))) ∨
    (((q.1 = mu g 4 ∧ q.2.2.1 = mu g 5) ∨ (q.1 = mu g 5 ∧ q.2.2.1 = mu g 4)) ∧
      ((q.2.1 = g ∧ q.2.2.2 = mu g 1) ∨ (q.2.1 = mu g 1 ∧ q.2.2.2 = g))) := by decide +kernel

theorem side_of {g c : Label} (h : S c = true) : Side g (mu g c) := by
  rcases side_low g c h with (h | h) | ⟨-, h | h⟩
  · exact .inl (List.mem_append_left _ h)
  · exact .inr (List.mem_append_left _ h)
  · exact .inl (List.mem_append_right _ h)
  · exact .inr (List.mem_append_right _ h)

theorem no_side {g c : Label} (h : S c = false) : ¬Side g (mu g c) := by
  rintro (m | m)
  · have := (side_rel _ m).1
    rw [iv_cancel, h] at this; exact Bool.noConfusion this
  · have := (side_rel _ m).2
    rw [iv_cancel, h] at this; exact Bool.noConfusion this

theorem no_diag {g c : Label} (h : c ≠ 1) : ¬Diag g (mu g c) := by
  rintro ⟨q, hq, ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩⟩ <;> obtain ⟨⟨d1, d2⟩, d3, d4⟩ := diag_rel q hq
  · rw [← a, ← b, iv_cancel] at d1; exact h d1
  · rw [← a, ← b, iv_cancel] at d2; exact h d2
  · rw [← a, ← b, iv_cancel] at d3; exact h d3
  · rw [← a, ← b, iv_cancel] at d4; exact h d4

/-! ## Tables -/
/-- where the lower bounds come from -/
theorem low_tab : ∀ a, a ≠ 0 → loT a = -10000 ∨ (S a = true ∧ loT a = es a) ∨
    (S (k1 a) = true ∧ S (mu (iv a) (k1 a)) = true ∧
      20000 * (loT a + 10000) ≤ (es (k1 a) + es (mu (iv a) (k1 a))) ^ 2) ∨
    (S (k1 a) = true ∧ S (mu (iv a) (k1 a)) = true ∧ S (k2 a) = true ∧ S (mu (iv a) (k2 a)) = true ∧ k1 a ≠ k2 a ∧
      72440 * (loT a + 10000) ≤ (es (k1 a) + es (mu (iv a) (k1 a)) + es (k2 a) + es (mu (iv a) (k2 a))) ^ 2) := by
  decide +kernel

/-- where the upper bounds come from -/
theorem high_tab : ∀ a x y, a ≠ 0 → a ≠ 1 → S a = false →
    (hiT a = 2510 ∧ cn a x y = 0) ∨ (hiT a = 4860 ∧ cn a x y ≤ 1) ∨
    (hiT a = 5160 ∧ (cn a x y = 1 ∨ (cn a x y = 2 ∧
      k1 a ≠ k2 a ∧ S (mu (iv (k1 a)) (k2 a)) = true ∧ E x (k1 a) = true ∧ E x (k2 a) = true ∧
        E y (mu (iv a) (k1 a)) = true ∧ E y (mu (iv a) (k2 a)) = true ∧
        (S (k1 a) || S (mu (iv a) (k1 a))) = true ∧ (S (k2 a) || S (mu (iv a) (k2 a))) = true))) := by
  decide +kernel
theorem high_one : ∀ a, a = 1 ∨ S a = true → hiT a = 8110 := by decide +kernel
theorem cn13 : ∀ x y, cn 13 x y = if y then 1 else 0 := by decide +kernel
theorem cn9 : ∀ x y, cn 9 x y = if y then 2 else 1 := by decide +kernel
theorem cn14 : ∀ x y, cn 14 x y = if x then 2 else 1 := by decide +kernel

/-- Half of the points have a diagonal. -/
theorem half {on : Label → Bool} (h : ∀ g, on (mu g 4) = !on g) : (univ.filter fun g => on g = false).card = 12 := by
  have e : (univ.filter fun g => on g = false).card = (univ.filter fun g => ¬on g = false).card := by
    refine card_bij (fun g _ => mu g 4) (fun g hg => ?_) (fun a _ b _ e => mu_right_inj _ _ _ e) fun g hg => ?_
    · have := (mem_filter.mp hg).2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [h, this]; decide
    · have := (mem_filter.mp hg).2
      have back : mu (mu g 5) 4 = g := (by decide +kernel : ∀ g, mu (mu g 5) 4 = g) g
      refine ⟨mu g 5, mem_filter.mpr ⟨mem_univ _, ?_⟩, back⟩
      have k := h (mu g 5)
      rw [back] at k
      cases o : on (mu g 5)
      · rfl
      · rw [o] at k; exact absurd k this
  have t := card_filter_add_card_filter_not (s := (univ : Finset Label)) (fun g => on g = false)
  rw [← e, card_univ, Fintype.card_fin] at t
  omega

/-- The same after a right multiplication. -/
theorem half_at {on : Label → Bool} (h : ∀ g, on (mu g 4) = !on g) (a : Label) :
    (univ.filter fun g => on (mu g a) = false).card = 12 := by
  rw [← half h]
  have inj : Function.Injective fun g => mu g a := fun x y e => mu_right_inj _ _ _ e
  refine card_bij (fun g _ => mu g a) (fun g hg => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2⟩)
    (fun x _ y _ e => inj e) fun g hg => ?_
  obtain ⟨k, rfl⟩ := Finite.surjective_of_injective inj g
  exact ⟨k, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hg).2⟩, rfl⟩

end P24.Good
