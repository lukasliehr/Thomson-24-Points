import P24.ClsTab
import P24.ClsWin
import P24.ClsCyc
/-! # Labels of the vertices for a class certificate, numbers of labels -/
namespace P24.Class
open Finset P24.Walk P24.Hull24
/-- the sum over the vertices, ordered by the value of `h` -/
theorem fiber (s : Finset ℕ) {h : Vertex → ℕ} (hs : ∀ i, h i ∈ s) (g : ℕ → ℤ) : ∑ i, g (h i) = ∑ x ∈ s, ((univ.filter fun i => h i = x).card : ℤ) * g x := by
  rw [← sum_fiberwise_of_maps_to (t := s) (fun i _ => hs i)]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], sum_const, nsmul_eq_mul]
section
variable {T : AdjTable} (A : Adm T)
include A
theorem dg_mem (i : Vertex) : dgr T i ∈ Icc 4 7 := mem_Icc.mpr ⟨A.low i, A.high i⟩
theorem nums : (num T 4 : ℤ) + num T 5 + num T 6 + num T 7 = 24 ∧ 4 * (num T 4 : ℤ) + 5 * num T 5 + 6 * num T 6 + 7 * num T 7 = 132 := by
  have h (g : ℕ → ℤ) : ∑ i, g (dgr T i) = num T 4 * g 4 + num T 5 * g 5 + num T 6 * g 6 + num T 7 * g 7 := by
    rw [fiber (Icc 4 7) (dg_mem A) g, show Icc 4 7 = ({4, 5, 6, 7} : Finset ℕ) by decide, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
    rw [← add_assoc, ← add_assoc]; rfl
  have h1 := h fun _ => 1
  have h2 := h fun x => x
  have s : (∑ i, (dgr T i : ℤ)) = 132 := by exact_mod_cast A.sum
  rw [s] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1 h2
  constructor <;> linarith
theorem nd_num {d : ℕ} (h4 : 4 ≤ d) (h7 : d ≤ 7) : T24.nd (num T 4) (num T 7) d = num T d := by
  obtain ⟨h1, h2⟩ := nums A
  unfold T24.nd
  simp only [ifz_ite, Nat.sub_eq, Nat.add_eq, Nat.mul_eq]
  have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simp
  · simp only [Nat.reduceSub, if_true, if_false, one_ne_zero]; omega
  · simp only [Nat.reduceSub, if_true, if_false, one_ne_zero, OfNat.ofNat_ne_zero]; omega
  · simp only [Nat.reduceSub, if_false, one_ne_zero, OfNat.ofNat_ne_zero]
end
/-- the label tables: `a d b` is the label of a vertex of degree `d`, `b` tells if it has no neighbour of degree 7 -/
def Shape (n dgs fls : ℕ) : Prop := (n = 4 ∧ dgs = 0x7654 ∧ fls = 0) ∨ (n = 5 ∧ dgs = 0x76554 ∧ fls = 0x210) ∨ (n = 6 ∧ dgs = 0x766554 ∧ fls = 0x21210)
def flgN (n dgs fls d : ℕ) : ℕ := T24.sumN n (fun i => Nat.mul (T24.eqn (T24.nib4 dgs i) d) (T24.eqn (T24.nib4 fls i) 1))
def lab4 (d : ℕ) (_ : Bool) : ℕ := d - 4
def lab5 (d : ℕ) (b : Bool) : ℕ := if d = 4 then 0 else if d = 5 then (if b then 1 else 2) else if d = 6 then 3 else 4
def lab6 (d : ℕ) (b : Bool) : ℕ := if d = 4 then 0 else if d = 5 then (if b then 1 else 2) else if d = 6 then (if b then 3 else 4) else 5
def TabA (n dgs fls : ℕ) (a : ℕ → Bool → ℕ) : Prop := (∀ d : Fin 8, ∀ b, 4 ≤ d.val → a d b < n) ∧
  ∀ d : Fin 8, ∀ b, ∀ x : Fin n, 4 ≤ d.val → (a d b = x.val ↔ T24.nib4 dgs x = d ∧ (T24.nib4 fls x = 0 ∨ (T24.nib4 fls x = 1 ∧ b = true) ∨ (T24.nib4 fls x = 2 ∧ b = false)))
def TabB (n dgs fls : ℕ) : Prop := ∀ x : Fin n, (4 ≤ T24.nib4 dgs x ∧ T24.nib4 dgs x ≤ 7) ∧ (T24.nib4 fls x = 0 ∨ ((T24.nib4 fls x = 1 ∨ T24.nib4 fls x = 2) ∧
      ((T24.nib4 dgs x = 5 ∧ flgN n dgs fls 5 = 1) ∨ (T24.nib4 dgs x = 6 ∧ flgN n dgs fls 6 = 1))))
instance (n dgs fls a) : Decidable (TabA n dgs fls a) := by unfold TabA; infer_instance
instance (n dgs fls) : Decidable (TabB n dgs fls) := by unfold TabB; infer_instance
theorem tabA {n dgs fls : ℕ} {a : ℕ → Bool → ℕ} (h : TabA n dgs fls a) : ∀ d < 8, 4 ≤ d → ∀ b, a d b < n ∧ ∀ x < n, (a d b = x ↔ T24.nib4 dgs x = d ∧ (T24.nib4 fls x = 0 ∨ (T24.nib4 fls x = 1 ∧ b = true) ∨ (T24.nib4 fls x = 2 ∧ b = false))) :=
  fun d hd h4 b => ⟨h.1 ⟨d, hd⟩ b h4, fun x hx => h.2 ⟨d, hd⟩ b ⟨x, hx⟩ h4⟩
theorem lab_table {n dgs fls
 : ℕ} (h : Shape n dgs fls) :
    (∃ a : ℕ → Bool → ℕ, ∀ d < 8, 4 ≤ d → ∀ b, a d b < n ∧ ∀ x < n, (a d b = x ↔ T24.nib4 dgs x = d ∧ (T24.nib4 fls x = 0 ∨ (T24.nib4 fls x = 1 ∧ b = true) ∨ (T24.nib4 fls x = 2 ∧ b = false)))) ∧
    ∀ x < n, (4 ≤ T24.nib4 dgs x ∧ T24.nib4 dgs x ≤ 7) ∧ (T24.nib4 fls x = 0 ∨ ((T24.nib4 fls x = 1 ∨ T24.nib4 fls x = 2) ∧
      ((T24.nib4 dgs x = 5 ∧ flgN n dgs fls 5 = 1) ∨ (T24.nib4 dgs x = 6 ∧ flgN n dgs fls 6 = 1)))) := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨⟨lab4, tabA (by decide +kernel)⟩, fun x hx => (show TabB _ _ _ by decide +kernel) ⟨x, hx⟩⟩
  · exact ⟨⟨lab5, tabA (by decide +kernel)⟩, fun x hx => (show TabB _ _ _ by decide +kernel) ⟨x, hx⟩⟩
  · exact ⟨⟨lab6, tabA (by decide +kernel)⟩, fun x hx => (show TabB _ _ _ by decide +kernel) ⟨x, hx⟩⟩
theorem num_val (c : T24.Cls) (k l x : ℕ) : T24.num c k l x = T24.sw (T24.nib4 c.fls x) (T24.nd c.n4 c.n7 (T24.nib4 c.dgs x)) (if T24.nib4 c.dgs x ≤ 5 then k else l)
    (T24.nd c.n4 c.n7 (T24.nib4 c.dgs x) - (if T24.nib4 c.dgs x ≤ 5 then k else l)) 0 0 0 0 0 := by
  unfold T24.num
  have : T24.ifz (Nat.sub (T24.nib4 c.dgs x) 5) k l = if T24.nib4 c.dgs x ≤ 5 then k else l := by
    rw [ifz_ite]; simp only [Nat.sub_eq, Nat.sub_eq_zero_iff_le]
  change T24.sw _ _ (T24.ifz (Nat.sub (T24.nib4 c.dgs x) 5) k l) (Nat.sub _ (T24.ifz (Nat.sub (T24.nib4 c.dgs x) 5) k l)) 0 0 0 0 0 = _
  rw [this]; rfl
/-- labels of the vertices of `T` for the certificate `c` -/
structure Lab (T : AdjTable) (c : T24.Cls) (a : Vertex → ℕ) : Prop where
  lt : ∀ i, a i < c.n
  dg : ∀ i, T24.nib4 c.dgs (a i) = dgr T i
  one : ∀ i, T24.nib4 c.fls (a i) = 1 → ∀ j, T i j = true → dgr T j ≠ 7
  two : ∀ i, T24.nib4 c.fls (a i) = 2 → ∃ j, T i j = true ∧ dgr T j = 7
  cnt : ∃ N : ℕ → ℕ, T24.value c N ≠ 0 ∧ ∀ x < c.n, N x = (univ.filter fun i => a i = x).card
theorem lab_exists {T : AdjTable} (A : Adm T) {c : T24.Cls} (sh : Shape c.n c.dgs c.fls) (h4 : c.n4 = num T 4) (h7 : c.n7 = num T 7) (hv : T24.values c ≠ 0) : ∃ a, Lab T c a := by
  obtain ⟨⟨a, ha⟩, hx⟩ := lab_table sh
  let free (i : Vertex) : Bool := decide (∀ j, T i j = true → dgr T j ≠ 7)
  have fr (i) : free i = true ↔ ∀ j, T i j = true → dgr T j ≠ 7 := decide_eq_true_iff
  have ha' (i : Vertex) := ha (dgr T i) (by have := A.high i; change dgr T i ≤ 7 at this; omega) (A.low i) (free i)
  have hb (i : Vertex) := ((ha' i).2 _ (ha' i).1).mp rfl
  let K (d : ℕ) : ℕ := (univ.filter fun i => dgr T i = d ∧ free i = true).card
  have Kle (d) : K d ≤ num T d := card_le_card fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.1
  refine ⟨fun i => a (dgr T i) (free i), fun i => (ha' i).1, fun i => (hb i).1, fun i h => ?_, fun i h => ?_, ?_⟩
  · rcases (hb i).2 with h' | h' | h'
    · rw [h'] at h; omega
    · exact (fr i).mp h'.2
    · rw [h'.1] at h; omega
  · rcases (hb i).2 with h' | h' | h'
    · rw [h'] at h; omega
    · rw [h'.1] at h; omega
    · by_contra no
      have := (fr i).mpr fun j h1 h2 => no ⟨j, h1, h2⟩
      rw [h'.2] at this; exact Bool.noConfusion this
  · let k := flgN c.n c.dgs c.fls 5 * K 5
    let l := flgN c.n c.dgs c.fls 6 * K 6
    refine ⟨T24.num c k l, ?_, fun x hx' => ?_⟩
    · refine allN_spec (allN_spec hv k (Nat.zero_le _) ?_) l (Nat.zero_le _) ?_
      · rw [h4, h7]; change flgN c.n c.dgs c.fls 5 * K 5 < Nat.succ (flgN c.n c.dgs c.fls 5 * T24.nd (num T 4) (num T 7) 5)
        rw [nd_num A (by decide) (by decide)]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Kle 5))
      · rw [h4, h7]; change flgN c.n c.dgs c.fls 6 * K 6 < Nat.succ (flgN c.n c.dgs c.fls 6 * T24.nd (num T 4) (num T 7) 6)
        rw [nd_num A (by decide) (by decide)]; exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (Kle 6))
    · obtain ⟨⟨d4, d7⟩, fl⟩ := hx x hx'
      have eq : (univ.filter fun i => a (dgr T i) (free i) = x) = univ.filter fun i => T24.nib4 c.dgs x = dgr T i ∧
          (T24.nib4 c.fls x = 0 ∨ (T24.nib4 c.fls x = 1 ∧ free i = true) ∨ (T24.nib4 c.fls x = 2 ∧ free i = false)) :=
        filter_congr fun i _ => (ha' i).2 x hx'
      rw [eq, num_val, h4, h7, nd_num A d4 d7]
      generalize T24.nib4 c.dgs x = d at *
      generalize T24.nib4 c.fls x = g at *
      have dK (h : d = 5 ∧ flgN c.n c.dgs c.fls 5 = 1 ∨ d = 6 ∧ flgN c.n c.dgs c.fls 6 = 1) : (if d ≤ 5 then k else l) = K d := by
        rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
        · rw [if_pos le_rfl]; simp only [k, h, one_mul]
        · rw [if_neg (by decide)]; simp only [l, h, one_mul]
      rcases fl with rfl | ⟨rfl | rfl, h⟩
      · change num T d = _
        exact congrArg card (filter_congr fun i _ => ⟨fun h => ⟨h.symm, .inl rfl⟩, fun h => h.1.symm⟩)
      · rw [dK h]; change K d = _
        refine congrArg card (filter_congr fun i _ => ⟨fun h => ⟨h.1.symm, .inr (.inl ⟨rfl, h.2⟩)⟩, fun h => ⟨h.1.symm, ?_⟩⟩)
        rcases h.2 with k | k | k; exacts [absurd k (by decide), k.2, absurd k.1 (by decide)]
      · rw [dK h]; change num T d - K d = _
        have : num T d = K d + (univ.filter fun i => dgr T i = d ∧ free i = false).card := by
          unfold num
          rw [← card_filter_add_card_filter_not (s := univ.filter fun i => deg T i = d) (p := fun i => free i = true), filter_filter, filter_filter]
          simp only [Bool.not_eq_true]; rfl
        rw [this, Nat.add_sub_cancel_left]
        refine congrArg card (filter_congr fun i _ => ⟨fun h => ⟨h.1.symm, .inr (.inr ⟨rfl, h.2⟩)⟩, fun h => ⟨h.1.symm, ?_⟩⟩)
        rcases h.2 with k | k | k; exacts [absurd k (by decide), absurd k.1 (by decide), k.2]
end P24.Class
