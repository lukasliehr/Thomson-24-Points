import P24.ShapeDefs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The polyhedron of the configuration

This file proves that the convex hull of `X(b, c)` has the 24 points of the configuration as
vertices, the 60 edges of the list `edges` and, as faces, the 32 triangles of the list `triangles`
and the 6 quadrilaterals of the list `squares` (`P24.Shape.polyhedron`).

1. The points of `X(b, c)` are multiples, with the same positive factor, of the points `P₀, …, P₂₃`
   that arise from `P₀ = (1, b, c)`. So it suffices to compare the numbers `value b c x y z j`, the
   inner products of a vector `(x, y, z) ≠ 0` with the points `Pⱼ` (`IsFlat`).
2. Two rotations of the cube permute the points by the permutations `turnA`, `turnB` of the labels.
   They carry faces to faces, and they leave the family of the 122 listed sets invariant, which is
   a finite check. Their products move the label `0` to every other label. So it suffices to
   consider the sets that contain the label `0` (`transport`).
3. The neighbours of `P₀` are `P₄, P₁₂, P₁₆, P₈, P₅`, in this cyclic order. If `P₀` has the maximal
   value and `x, y, z` are not all zero, then `x > 0`, the 17 points other than `P₀`, its
   neighbours and `P₁` have a smaller value, and two neighbours that are not consecutive do not both
   have the maximal value (`cone`). As `P₀ + P₁ = P₄ + P₅`, the point `P₁` has the maximal value
   exactly if `P₄` and `P₅` have it: this is the square `0, 4, 1, 5`. So at most the 11 sets
   of the list `facesAtZero` occur (`flat_imp`).
4. Each of these 11 sets occurs: a normal of a face at `P₀` is given by a formula, and a sum of
   the normals of adjacent faces belongs to the common edge or vertex (`flat_of_mem`).
-/

noncomputable section

namespace P24.Shape

namespace Poly

/-! ## Values of a linear function at the points -/

/-- The inner products of the vector `(x, y, z)` with the points `P₀, …, P₂₃`, where
`P₀ = (1, b, c)` and `X b c j` is a fixed positive multiple of `Pⱼ`. -/
def value (b c x y z : ℝ) : Fin 24 → ℝ :=
  ![x + b * y + c * z, x - b * y - c * z, -x + b * y - c * z, -x - b * y + c * z,
    x - c * y + b * z, x + c * y - b * z, -x + c * y + b * z, -x - c * y - b * z,
    b * x + y - c * z, -(b * x) + y + c * z, b * x - y + c * z, -(b * x) - y - c * z,
    b * x + c * y + z, -(b * x) - c * y + z, b * x - c * y - z, -(b * x) + c * y - z,
    c * x + y + b * z, -(c * x) + y - b * z, -(c * x) - y + b * z, c * x - y - b * z,
    -(c * x) + b * y + z, c * x - b * y + z, c * x + b * y - z, -(c * x) - b * y - z]

/-- The factor `1 / √(1 + b² + c²)` between `Pⱼ` and `X b c j`. -/
theorem inner_X (b c : ℝ) (n : Point) (j : Fin 24) :
    inner ℝ n (X b c j) = 1 / √(1 + b ^ 2 + c ^ 2) * value b c (n 0) (n 1) (n 2) j := by
  fin_cases j <;> simp [X, value, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- The points `Pⱼ` with a label in `S` are those on which some linear function, which is not zero,
attains its maximum over `P₀, …, P₂₃`. -/
def IsFlat (b c : ℝ) (S : Set (Fin 24)) : Prop :=
  ∃ x y z d : ℝ, ¬(x = 0 ∧ y = 0 ∧ z = 0) ∧
    ∀ j, value b c x y z j ≤ d ∧ (value b c x y z j = d ↔ j ∈ S)

/-- The faces of `X b c` are the nonempty sets `S` with `IsFlat b c S`. -/
theorem isFace_iff (b c : ℝ) (S : Set (Fin 24)) :
    IsFace (X b c) S ↔ S.Nonempty ∧ IsFlat b c S := by
  have hr : 0 < 1 / √(1 + b ^ 2 + c ^ 2) := by positivity
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨n, d, hn, h⟩
    refine ⟨n 0, n 1, n 2, d / (1 / √(1 + b ^ 2 + c ^ 2)), ?_, fun j => ?_⟩
    · rintro ⟨h0, h1, h2⟩
      exact hn (by ext k; fin_cases k <;> simp [h0, h1, h2])
    · have hj := h j
      rw [inner_X] at hj
      rw [le_div_iff₀' hr, eq_div_iff hr.ne', mul_comm (value _ _ _ _ _ _)]
      exact hj
  · rintro ⟨x, y, z, d, hn, h⟩
    refine ⟨!₂[x, y, z], 1 / √(1 + b ^ 2 + c ^ 2) * d, ?_, fun j => ?_⟩
    · intro h0
      refine hn ⟨?_, ?_, ?_⟩
      · simpa using congrArg (fun p : Point => p 0) h0
      · simpa using congrArg (fun p : Point => p 1) h0
      · simpa using congrArg (fun p : Point => p 2) h0
    · have hj := h j
      rw [inner_X, mul_le_mul_iff_right₀ hr, mul_right_inj' hr.ne']
      simpa using hj

/-! ## Two rotations and the reduction to the label `0` -/

/-- The permutation of the labels under the rotation `(p₀, p₁, p₂) ↦ (p₂, p₀, p₁)`. -/
def turnA : Fin 24 → Fin 24 :=
  ![16, 17, 18, 19, 8, 9, 10, 11, 20, 21, 22, 23, 0, 1, 2, 3, 12, 13, 14, 15, 4, 5, 6, 7]

/-- The permutation of the labels under the rotation `(p₀, p₁, p₂) ↦ (-p₁, p₀, p₂)`. -/
def turnB : Fin 24 → Fin 24 :=
  ![9, 8, 11, 10, 16, 17, 18, 19, 2, 3, 0, 1, 20, 21, 22, 23, 6, 7, 4, 5, 13, 12, 15, 14]

theorem value_turnA (b c x y z : ℝ) (j : Fin 24) :
    value b c x y z (turnA j) = value b c y z x j := by
  fin_cases j <;> simp [value, turnA] <;> ring

theorem value_turnB (b c x y z : ℝ) (j : Fin 24) :
    value b c x y z (turnB j) = value b c y (-x) z j := by
  fin_cases j <;> simp [value, turnB] <;> ring

theorem IsFlat.turnA {b c : ℝ} {S : Set (Fin 24)} (h : IsFlat b c S) :
    IsFlat b c (turnA ⁻¹' S) := by
  obtain ⟨x, y, z, d, hn, h⟩ := h
  refine ⟨y, z, x, d, fun h0 => hn ⟨h0.2.2, h0.1, h0.2.1⟩, fun j => ?_⟩
  rw [← value_turnA]
  exact h _

theorem IsFlat.turnB {b c : ℝ} {S : Set (Fin 24)} (h : IsFlat b c S) :
    IsFlat b c (turnB ⁻¹' S) := by
  obtain ⟨x, y, z, d, hn, h⟩ := h
  refine ⟨y, -x, z, d, fun h0 => hn ⟨neg_eq_zero.1 h0.2.1, h0.1, h0.2.2⟩, fun j => ?_⟩
  rw [← value_turnB]
  exact h _

/-- The 24 vertices, 60 edges, 32 triangles and 6 squares, each given by the list of its labels. -/
def allFaces : List (List (Fin 24)) :=
  (List.finRange 24).map (fun i => [i]) ++ (edges.map (fun e => [e.1, e.2]) ++
    (triangles.map (fun t => [t.1, t.2.1, t.2.2]) ++
      squares.map (fun q => [q.1, q.2.1, q.2.2.1, q.2.2.2])))

/-- `S` is one of the 122 listed sets. -/
def IsListed (S : Set (Fin 24)) : Prop := ∃ l ∈ allFaces, S = {j | j ∈ l}

theorem isListed_iff (S : Set (Fin 24)) : IsListed S ↔
    (∃ i, S = {i}) ∨ (∃ i j, (i, j) ∈ edges ∧ S = {i, j}) ∨
      (∃ i j k, (i, j, k) ∈ triangles ∧ S = {i, j, k}) ∨
        (∃ i j k l, (i, j, k, l) ∈ squares ∧ S = {i, j, k, l}) := by
  have s1 : ∀ i : Fin 24, {j | j ∈ [i]} = ({i} : Set (Fin 24)) := by intros; ext; simp
  have s2 : ∀ i j : Fin 24, {m | m ∈ [i, j]} = ({i, j} : Set (Fin 24)) := by intros; ext; simp
  have s3 : ∀ i j k : Fin 24, {m | m ∈ [i, j, k]} = ({i, j, k} : Set (Fin 24)) := by
    intros; ext; simp
  have s4 : ∀ i j k l : Fin 24, {m | m ∈ [i, j, k, l]} = ({i, j, k, l} : Set (Fin 24)) := by
    intros; ext; simp
  simp only [IsListed, allFaces, List.mem_append, List.mem_map, List.mem_finRange, true_and,
    or_and_right, exists_or, Prod.exists]
  refine or_congr ?_ (or_congr ?_ (or_congr ?_ ?_))
  · constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, s1 i⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, (s1 i).symm⟩
  · constructor
    · rintro ⟨_, ⟨i, j, h, rfl⟩, rfl⟩
      exact ⟨i, j, h, s2 i j⟩
    · rintro ⟨i, j, h, rfl⟩
      exact ⟨_, ⟨i, j, h, rfl⟩, (s2 i j).symm⟩
  · constructor
    · rintro ⟨_, ⟨i, j, k, h, rfl⟩, rfl⟩
      exact ⟨i, j, k, h, s3 i j k⟩
    · rintro ⟨i, j, k, h, rfl⟩
      exact ⟨_, ⟨i, j, k, h, rfl⟩, (s3 i j k).symm⟩
  · constructor
    · rintro ⟨_, ⟨i, j, k, l, h, rfl⟩, rfl⟩
      exact ⟨i, j, k, l, h, s4 i j k l⟩
    · rintro ⟨i, j, k, l, h, rfl⟩
      exact ⟨_, ⟨i, j, k, l, h, rfl⟩, (s4 i j k l).symm⟩

/-- The set of the labels in a list, coded by the binary digits of a natural number. The finite
checks compare these numbers, so that the order of the labels plays no role. -/
def mask (l : List (Fin 24)) : ℕ := l.foldr (fun j m => 2 ^ j.val ||| m) 0

theorem testBit_mask (l : List (Fin 24)) (j : Fin 24) : (mask l).testBit j.val = true ↔ j ∈ l := by
  induction l with
  | nil => simp [mask]
  | cons i l ih =>
    change (2 ^ i.val ||| mask l).testBit j.val = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_iff,
      List.mem_cons, Fin.val_inj, eq_comm]

theorem set_eq_of_mask {l l' : List (Fin 24)} (h : mask l = mask l') :
    ({j | j ∈ l} : Set (Fin 24)) = {j | j ∈ l'} := by
  ext j
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← testBit_mask, h, testBit_mask]

/-- If the inverse `g` of a permutation `f` of the labels maps every listed set to a listed set,
then the inverse image of a listed set under `f` is a listed set. -/
theorem IsListed.preimage {f g : Fin 24 → Fin 24} (h₁ : ∀ j, f (g j) = j) (h₂ : ∀ j, g (f j) = j)
    (h : ∀ l ∈ allFaces, mask (l.map g) ∈ allFaces.map mask) {S : Set (Fin 24)}
    (hS : IsListed S) : IsListed (f ⁻¹' S) := by
  obtain ⟨l, hl, rfl⟩ := hS
  obtain ⟨l', hl', e⟩ := List.mem_map.1 (h l hl)
  refine ⟨l', hl', ?_⟩
  rw [set_eq_of_mask e]
  ext j
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.mem_map]
  exact ⟨fun hj => ⟨_, hj, h₂ j⟩, by rintro ⟨i, hi, rfl⟩; rwa [h₁]⟩

theorem IsListed.turnA {S : Set (Fin 24)} (h : IsListed S) : IsListed (turnA ⁻¹' S) :=
  h.preimage (g := fun j => Poly.turnA (Poly.turnA j)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem IsListed.turnB {S : Set (Fin 24)} (h : IsListed S) : IsListed (turnB ⁻¹' S) :=
  h.preimage (g := fun j => Poly.turnB (Poly.turnB (Poly.turnB j))) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The product of a sequence of the permutations `turnA` (for `true`) and `turnB` (for `false`). -/
def turns : List Bool → Fin 24 → Fin 24
  | [], j => j
  | true :: w, j => turnA (turns w j)
  | false :: w, j => turnB (turns w j)

/-- For every label `i` a product of the two permutations that maps `0` to `i`. -/
def path : Fin 24 → List Bool :=
  ![[], [true, false, false, true, true], [true, true, false, false, true], [false, false],
    [true, false, true, true], [true, true, false], [false, true],
    [false, false, true, true, false], [true, true, false, true, true], [false],
    [true, false, true], [false, true, true, false, false, true], [true, true],
    [false, false, true, true], [true, false, false, true], [true, true, false, false], [true],
    [false, true, true, false], [false, false, true], [true, false, false], [false, true, true],
    [true, false], [true, true, false, true], [false, true, true, false, false]]

theorem turns_path : ∀ i, turns (path i) 0 = i := by decide +kernel

/-- A property of sets of labels that is preserved by the two permutations holds for `S` exactly
if it holds for the inverse image of `S` under a product of them. -/
theorem transport (Q : Set (Fin 24) → Prop) (hA : ∀ S, Q S → Q (turnA ⁻¹' S))
    (hB : ∀ S, Q S → Q (turnB ⁻¹' S)) (w : List Bool) :
    ∀ S, Q (turns w ⁻¹' S) ↔ Q S := by
  have h3 : ∀ j, turnA (turnA (turnA j)) = j := by decide +kernel
  have h4 : ∀ j, turnB (turnB (turnB (turnB j))) = j := by decide +kernel
  induction w with
  | nil => exact fun S => Iff.rfl
  | cons t w ih =>
    intro S
    cases t with
    | true =>
      refine (ih (turnA ⁻¹' S)).trans ⟨fun h => ?_, hA S⟩
      have h' := hA _ (hA _ h)
      have e : turnA ⁻¹' (turnA ⁻¹' (turnA ⁻¹' S)) = S := by
        ext j
        simp only [Set.mem_preimage, h3]
      rwa [e] at h'
    | false =>
      refine (ih (turnB ⁻¹' S)).trans ⟨fun h => ?_, hB S⟩
      have h' := hB _ (hB _ (hB _ h))
      have e : turnB ⁻¹' (turnB ⁻¹' (turnB ⁻¹' (turnB ⁻¹' S))) = S := by
        ext j
        simp only [Set.mem_preimage, h4]
      rwa [e] at h'

/-! ## The faces that contain the label `0` -/

/-- The vertex `0`, its five edges, its four triangles and its square. -/
def facesAtZero : List (List (Fin 24)) :=
  [[0], [0, 4], [0, 12], [0, 16], [0, 8], [0, 5],
    [0, 4, 12], [0, 12, 16], [0, 8, 16], [0, 5, 8], [0, 4, 1, 5]]

/-- These are the listed sets that contain the label `0`. -/
theorem mem_facesAtZero : (∀ l ∈ allFaces, 0 ∈ l → mask l ∈ facesAtZero.map mask) ∧
    ∀ l ∈ facesAtZero, mask l ∈ allFaces.map mask := by
  decide +kernel

/-- If `P₀` has the maximal value, compared with its five neighbours, for the vector
`(x, y, z) ≠ 0`, then the 17 points that are neither neighbours nor opposite corners of the square
at `P₀` have a smaller value, and of two neighbours that are not consecutive in the cyclic order
`4, 12, 16, 8, 5` at least one has a smaller value. -/
theorem cone {b c : ℝ} (hb : 0.51248 < b ∧ b < 0.51249) (hc : 0.29046 < c ∧ c < 0.29047)
    {x y z : ℝ} (hn : ¬(x = 0 ∧ y = 0 ∧ z = 0))
    (h4 : 0 ≤ (b + c) * y - (b - c) * z) (h5 : 0 ≤ (b - c) * y + (b + c) * z)
    (h8 : 0 ≤ (1 - b) * x - (1 - b) * y + 2 * c * z)
    (h12 : 0 ≤ (1 - b) * x + (b - c) * y - (1 - c) * z)
    (h16 : 0 ≤ (1 - c) * x - (1 - b) * y - (b - c) * z) :
    (∀ j ∈ [2, 3, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23],
      value b c x y z j < value b c x y z 0) ∧
    (0 < ((b + c) * y - (b - c) * z) + ((1 - c) * x - (1 - b) * y - (b - c) * z) ∧
     0 < ((b + c) * y - (b - c) * z) + ((1 - b) * x - (1 - b) * y + 2 * c * z) ∧
     0 < ((1 - b) * x + (b - c) * y - (1 - c) * z) + ((1 - b) * x - (1 - b) * y + 2 * c * z) ∧
     0 < ((1 - b) * x + (b - c) * y - (1 - c) * z) + ((b - c) * y + (b + c) * z) ∧
     0 < ((1 - c) * x - (1 - b) * y - (b - c) * z) + ((b - c) * y + (b + c) * z)) := by
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  -- `M` is the largest absolute value of the coordinates
  obtain ⟨M, hM, hx, hy, hz, hor⟩ : ∃ M : ℝ, 0 < M ∧ |x| ≤ M ∧ |y| ≤ M ∧ |z| ≤ M ∧
      (M = x ∨ M = -x ∨ M = y ∨ M = -y ∨ M = z ∨ M = -z) := by
    have hpos : 0 < max |x| (max |y| |z|) := by
      by_contra h
      have h' := not_lt.1 h
      simp only [max_le_iff, abs_nonpos_iff] at h'
      exact hn ⟨h'.1, h'.2.1, h'.2.2⟩
    refine ⟨max |x| (max |y| |z|), hpos, le_max_left _ _, (le_max_left _ _).trans (le_max_right _ _),
      (le_max_right _ _).trans (le_max_right _ _), ?_⟩
    rcases max_choice |x| (max |y| |z|) with h | h <;> rw [h]
    · rcases abs_choice x with h | h <;> simp [h]
    · rcases max_choice |y| |z| with h | h <;> rw [h]
      · rcases abs_choice y with h | h <;> simp [h]
      · rcases abs_choice z with h | h <;> simp [h]
  -- the products of `b`, `c` with the coordinates are replaced by linear terms with a small error
  have err : ∀ a a₀ t : ℝ, |a - a₀| ≤ 0.00001 → |t| ≤ M →
      -(0.00001 * M) ≤ a * t - a₀ * t ∧ a * t - a₀ * t ≤ 0.00001 * M := by
    intro a a₀ t ha ht
    rw [← abs_le, ← sub_mul, abs_mul]
    exact mul_le_mul ha ht (abs_nonneg _) (by norm_num)
  have eb : |b - 0.512485| ≤ 0.00001 := by rw [abs_le]; constructor <;> linarith
  have ec : |c - 0.290465| ≤ 0.00001 := by rw [abs_le]; constructor <;> linarith
  obtain ⟨bx1, bx2⟩ := err b _ x eb hx
  obtain ⟨by1, by2⟩ := err b _ y eb hy
  obtain ⟨bz1, bz2⟩ := err b _ z eb hz
  obtain ⟨cx1, cx2⟩ := err c _ x ec hx
  obtain ⟨cy1, cy2⟩ := err c _ y ec hy
  obtain ⟨cz1, cz2⟩ := err c _ z ec hz
  rw [abs_le] at hx hy hz
  have hxM : 0.7 * M ≤ x := by
    rcases hor with h | h | h | h | h | h <;> linarith
  clear err eb ec hb1 hb2 hc1 hc2 hor hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [value] <;> linarith
  all_goals linarith

/-- The differences between the values at `P₀` and at `P₄, P₅, P₈, P₁₂, P₁₆, P₁`. -/
theorem value_sub (b c x y z : ℝ) :
    value b c x y z 0 - value b c x y z 4 = (b + c) * y - (b - c) * z ∧
    value b c x y z 0 - value b c x y z 5 = (b - c) * y + (b + c) * z ∧
    value b c x y z 0 - value b c x y z 8 = (1 - b) * x - (1 - b) * y + 2 * c * z ∧
    value b c x y z 0 - value b c x y z 12 = (1 - b) * x + (b - c) * y - (1 - c) * z ∧
    value b c x y z 0 - value b c x y z 16 = (1 - c) * x - (1 - b) * y - (b - c) * z ∧
    value b c x y z 0 - value b c x y z 1 =
      ((b + c) * y - (b - c) * z) + ((b - c) * y + (b + c) * z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [value] <;> ring

/-- Only the 11 sets of the list `facesAtZero` can be faces that contain the label `0`. -/
theorem flat_imp {b c : ℝ} (hb : 0.51248 < b ∧ b < 0.51249) (hc : 0.29046 < c ∧ c < 0.29047)
    {S : Set (Fin 24)} (h0 : 0 ∈ S) (h : IsFlat b c S) :
    ∃ F ∈ facesAtZero, S = {j | j ∈ F} := by
  obtain ⟨x, y, z, d, hn, h⟩ := h
  obtain rfl : value b c x y z 0 = d := (h 0).2.2 h0
  obtain ⟨e4, e5, e8, e12, e16, e1⟩ := value_sub b c x y z
  have key := cone hb hc hn (e4 ▸ sub_nonneg.2 (h 4).1) (e5 ▸ sub_nonneg.2 (h 5).1)
    (e8 ▸ sub_nonneg.2 (h 8).1) (e12 ▸ sub_nonneg.2 (h 12).1) (e16 ▸ sub_nonneg.2 (h 16).1)
  rw [← e4, ← e5, ← e8, ← e12, ← e16] at key
  obtain ⟨far, k1, k2, k3, k4, k5⟩ := key
  -- the 17 other labels are not in `S`
  have out : ∀ j ∈ [2, 3, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23], j ∉ S :=
    fun j hj hS => (far j hj).ne ((h j).2.2 hS)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at out
  -- two neighbours that are not consecutive are not both in `S`
  have two : ∀ i j, 0 < (value b c x y z 0 - value b c x y z i) +
      (value b c x y z 0 - value b c x y z j) → i ∈ S → j ∉ S := by
    intro i j hp hi hj
    rw [(h i).2.2 hi, (h j).2.2 hj] at hp
    simp at hp
  have n1 := two _ _ k1
  have n2 := two _ _ k2
  have n3 := two _ _ k3
  have n4 := two _ _ k4
  have n5 := two _ _ k5
  -- the label `1` is in `S` exactly if `4` and `5` are
  have s1 : 1 ∈ S ↔ 4 ∈ S ∧ 5 ∈ S := by
    rw [← (h 1).2, ← (h 4).2, ← (h 5).2]
    have a4 := (h 4).1
    have a5 := (h 5).1
    constructor
    · intro a
      constructor <;> linarith
    · rintro ⟨a, a'⟩
      linarith
  clear h far k1 k2 k3 k4 k5 two e1 e4 e5 e8 e12 e16 hn
  obtain ⟨o2, o3, o6, o7, o9, o10, o11, o13, o14, o15, o17, o18, o19, o20, o21, o22, o23⟩ := out
  have fin : ∀ F ∈ facesAtZero, (∀ j ∈ [1, 4, 5, 8, 12, 16], (j ∈ S ↔ j ∈ F)) →
      (0 ∈ F ∧ ∀ j ∈ F, j ∈ ([0, 1, 4, 5, 8, 12, 16] : List (Fin 24))) →
      ∃ F ∈ facesAtZero, S = {j | j ∈ F} := by
    intro F hF h1 h2
    refine ⟨F, hF, ?_⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at h1
    obtain ⟨a1, a4, a5, a8, a12, a16⟩ := h1
    have no : ∀ j, j ∉ ([0, 1, 4, 5, 8, 12, 16] : List (Fin 24)) → j ∉ F :=
      fun j hj hF => hj (h2.2 j hF)
    ext j
    rw [Set.mem_ofPred_eq]
    fin_cases j
    · exact iff_of_true h0 h2.1
    · exact a1
    · exact iff_of_false o2 (no _ (by decide))
    · exact iff_of_false o3 (no _ (by decide))
    · exact a4
    · exact a5
    · exact iff_of_false o6 (no _ (by decide))
    · exact iff_of_false o7 (no _ (by decide))
    · exact a8
    · exact iff_of_false o9 (no _ (by decide))
    · exact iff_of_false o10 (no _ (by decide))
    · exact iff_of_false o11 (no _ (by decide))
    · exact a12
    · exact iff_of_false o13 (no _ (by decide))
    · exact iff_of_false o14 (no _ (by decide))
    · exact iff_of_false o15 (no _ (by decide))
    · exact a16
    · exact iff_of_false o17 (no _ (by decide))
    · exact iff_of_false o18 (no _ (by decide))
    · exact iff_of_false o19 (no _ (by decide))
    · exact iff_of_false o20 (no _ (by decide))
    · exact iff_of_false o21 (no _ (by decide))
    · exact iff_of_false o22 (no _ (by decide))
    · exact iff_of_false o23 (no _ (by decide))
  by_cases m4 : 4 ∈ S
  · have m16 := n1 m4
    have m8 := n2 m4
    by_cases m12 : 12 ∈ S
    · have m5 := n4 m12
      exact fin [0, 4, 12] (by decide) (by simp [s1, m4, m5, m8, m12, m16]) (by decide)
    · by_cases m5 : 5 ∈ S
      · exact fin [0, 4, 1, 5] (by decide) (by simp [s1, m4, m5, m8, m12, m16]) (by decide)
      · exact fin [0, 4] (by decide) (by simp [s1, m4, m5, m8, m12, m16]) (by decide)
  · by_cases m12 : 12 ∈ S
    · have m8 := n3 m12
      have m5 := n4 m12
      by_cases m16 : 16 ∈ S
      · exact fin [0, 12, 16] (by decide) (by simp [s1, m4, m5, m8, m12, m16]) (by decide)
      · exact fin [0, 12] (by decide) (by simp [s1, m4, m5, m8, m12, m16]) (by decide)
    · by_cases m16 : 16 ∈ S
      · have m5 := n5 m16
        by_cases m8 : 8 ∈ S
        · exact fin [0, 8, 16] (by decide) (by simp [s1, m4, m5, m8, m12, m16]) (by decide)
        · exact fin [0, 16] (by decide) (by simp [s1, m4, m5, m8, m12, m16]) (by decide)
      · by_cases m8 : 8 ∈ S
        · by_cases m5 : 5 ∈ S
          · exact fin [0, 5, 8] (by decide) (by simp [s1, m4, m5, m8, m12, m16]) (by decide)
          · exact fin [0, 8] (by decide) (by simp [s1, m4, m5, m8, m12, m16]) (by decide)
        · by_cases m5 : 5 ∈ S
          · exact fin [0, 5] (by decide) (by simp [s1, m4, m5, m8, m12, m16]) (by decide)
          · exact fin [0] (by decide) (by simp [s1, m4, m5, m8, m12, m16]) (by decide)

/-- A vector `(x, y, z)` whose value at `P₀` is at least its values at the five neighbours shows
that a set of the list `facesAtZero` is a face; the set is determined by the neighbours with the
same value as `P₀`. -/
theorem flat_of_signs {b c : ℝ} (hb : 0.51248 < b ∧ b < 0.51249) (hc : 0.29046 < c ∧ c < 0.29047)
    {F : List (Fin 24)} (hF : F ∈ facesAtZero) (x y z : ℝ) (hx : x ≠ 0)
    (h4 : 0 ≤ (b + c) * y - (b - c) * z ∧ ((b + c) * y - (b - c) * z = 0 ↔ 4 ∈ F))
    (h12 : 0 ≤ (1 - b) * x + (b - c) * y - (1 - c) * z ∧
      ((1 - b) * x + (b - c) * y - (1 - c) * z = 0 ↔ 12 ∈ F))
    (h16 : 0 ≤ (1 - c) * x - (1 - b) * y - (b - c) * z ∧
      ((1 - c) * x - (1 - b) * y - (b - c) * z = 0 ↔ 16 ∈ F))
    (h8 : 0 ≤ (1 - b) * x - (1 - b) * y + 2 * c * z ∧
      ((1 - b) * x - (1 - b) * y + 2 * c * z = 0 ↔ 8 ∈ F))
    (h5 : 0 ≤ (b - c) * y + (b + c) * z ∧ ((b - c) * y + (b + c) * z = 0 ↔ 5 ∈ F)) :
    IsFlat b c {j | j ∈ F} := by
  have hn : ¬(x = 0 ∧ y = 0 ∧ z = 0) := fun h => hx h.1
  obtain ⟨far, -⟩ := cone hb hc hn h4.1 h5.1 h8.1 h12.1 h16.1
  obtain ⟨e4, e5, e8, e12, e16, e1⟩ := value_sub b c x y z
  -- in each of the 11 sets the labels are among `0, 1, 4, 5, 8, 12, 16`, and `1` occurs with `4, 5`
  have hl : ∀ F ∈ facesAtZero, 0 ∈ F ∧ (1 ∈ F ↔ 4 ∈ F ∧ 5 ∈ F) ∧
      ∀ j ∈ ([2, 3, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)),
        j ∉ F := by
    decide +kernel
  obtain ⟨l0, l1, lout⟩ := hl F hF
  have conv : ∀ (j : Fin 24) (e : ℝ), value b c x y z 0 - value b c x y z j = e →
      0 ≤ e ∧ (e = 0 ↔ j ∈ F) →
      value b c x y z j ≤ value b c x y z 0 ∧
        (value b c x y z j = value b c x y z 0 ↔ j ∈ {j | j ∈ F}) := by
    rintro j e rfl ⟨h1, h2⟩
    refine ⟨sub_nonneg.1 h1, ?_⟩
    rw [Set.mem_ofPred_eq, ← h2, sub_eq_zero, eq_comm]
  have hfar : ∀ j ∈ ([2, 3, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23] :
      List (Fin 24)), value b c x y z j ≤ value b c x y z 0 ∧
        (value b c x y z j = value b c x y z 0 ↔ j ∈ {j | j ∈ F}) :=
    fun j hj => ⟨(far j hj).le, iff_of_false (far j hj).ne (lout j hj)⟩
  have split : ∀ j : Fin 24, j = 0 ∨ j = 1 ∨ j = 4 ∨ j = 5 ∨ j = 8 ∨ j = 12 ∨ j = 16 ∨
      j ∈ ([2, 3, 6, 7, 9, 10, 11, 13, 14, 15, 17, 18, 19, 20, 21, 22, 23] : List (Fin 24)) := by
    decide +kernel
  refine ⟨x, y, z, value b c x y z 0, hn, fun j => ?_⟩
  rcases split j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | hj
  · exact ⟨le_rfl, iff_of_true rfl l0⟩
  · refine conv 1 _ e1 ⟨add_nonneg h4.1 h5.1, ?_⟩
    rw [add_eq_zero_iff_of_nonneg h4.1 h5.1, h4.2, h5.2, l1]
  · exact conv 4 _ e4 h4
  · exact conv 5 _ e5 h5
  · exact conv 8 _ e8 h8
  · exact conv 12 _ e12 h12
  · exact conv 16 _ e16 h16
  · exact hfar j hj

/-- Each of the 11 sets of the list `facesAtZero` is a face. The normal of the square is `(1, 0, 0)`,
that of the triangle `0, 12, 16` is `(1, 1, 1)`, and those of the triangles `0, 4, 12`, `0, 8, 16`
and `0, 5, 8` are `(p, q, r)`, `(r, p, q)` and `(p, r, -q)`. The normal of an edge is the sum of
the normals of the two faces at this edge, that of the vertex the sum of all five. -/
theorem flat_of_mem {b c : ℝ} (hb : 0.51248 < b ∧ b < 0.51249) (hc : 0.29046 < c ∧ c < 0.29047)
    {F : List (Fin 24)} (hF : F ∈ facesAtZero) : IsFlat b c {j | j ∈ F} := by
  obtain ⟨p, hp⟩ : ∃ p, p = (b + c) * (1 - c) - (b - c) ^ 2 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (b - c) * (1 - b) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (b + c) * (1 - b) := ⟨_, rfl⟩
  have b1 := hb.1
  have b2 := hb.2
  have c1 := hc.1
  have c2 := hc.2
  -- intervals for the products that occur in the normals and in the differences
  have I : ∀ {s t s₀ s₁ t₀ t₁ : ℝ}, 0 < s₀ → 0 < t₀ → s₀ < s ∧ s < s₁ → t₀ < t ∧ t < t₁ →
      s₀ * t₀ < s * t ∧ s * t < s₁ * t₁ := by
    intro s t s₀ s₁ t₀ t₁ hs ht h h'
    exact ⟨mul_lt_mul'' h.1 h'.1 hs.le ht.le,
      mul_lt_mul'' h.2 h'.2 (hs.trans h.1).le (ht.trans h'.1).le⟩
  obtain ⟨bb, bb'⟩ := I (by norm_num) (by norm_num) hb hb
  obtain ⟨bc, bc'⟩ := I (by norm_num) (by norm_num) hb hc
  obtain ⟨cc, cc'⟩ := I (by norm_num) (by norm_num) hc hc
  have p1 : 0.5204 < p ∧ p < 0.5205 := by constructor <;> linarith
  have q1 : 0.1082 < q ∧ q < 0.1083 := by constructor <;> linarith
  have r1 : 0.3914 < r ∧ r < 0.3915 := by constructor <;> linarith
  obtain ⟨bp, bp'⟩ := I (by norm_num) (by norm_num) hb p1
  obtain ⟨bq, bq'⟩ := I (by norm_num) (by norm_num) hb q1
  obtain ⟨br, br'⟩ := I (by norm_num) (by norm_num) hb r1
  obtain ⟨cp, cp'⟩ := I (by norm_num) (by norm_num) hc p1
  obtain ⟨cq, cq'⟩ := I (by norm_num) (by norm_num) hc q1
  obtain ⟨cr, cr'⟩ := I (by norm_num) (by norm_num) hc r1
  have p0 : 0 < p := by linarith
  have r0 : 0 < r := by linarith
  -- the vanishing differences
  have a4 : (b + c) * q - (b - c) * r = 0 := by rw [hq, hr]; ring
  have a12 : (1 - b) * p + (b - c) * q - (1 - c) * r = 0 := by rw [hp, hq, hr]; ring
  have a16 : (1 - c) * r - (1 - b) * p - (b - c) * q = 0 := by rw [hp, hq, hr]; ring
  have a8 : (1 - b) * r - (1 - b) * p + 2 * c * q = 0 := by rw [hp, hq, hr]; ring
  have a8' : (1 - b) * p - (1 - b) * r + 2 * c * (-q) = 0 := by rw [hp, hq, hr]; ring
  have a5 : (b - c) * r + (b + c) * (-q) = 0 := by rw [hq, hr]; ring
  -- the positive differences
  have s4 : 0 < (b + c) * p - (b - c) * q := by linarith
  have s4' : 0 < (b + c) * r + (b - c) * q := by linarith
  have s5 : 0 < (b - c) * p + (b + c) * q := by linarith
  have s12 : 0 < (1 - b) * r + (b - c) * p - (1 - c) * q := by linarith
  have s12' : 0 < (1 - b) * p + (b - c) * r + (1 - c) * q := by linarith
  have s16 : 0 < (1 - c) * p - (1 - b) * q - (b - c) * r := by linarith
  have s16' : 0 < (1 - c) * p - (1 - b) * r + (b - c) * q := by linarith
  have s8 : 0 < (1 - b) * p - (1 - b) * q + 2 * c * r := by linarith
  -- a face at `P₀` gets the weight 1 if it contains `F` and the weight 0 otherwise
  have wt : ∀ G : List (Fin 24), ∃ k : ℝ, 0 ≤ k ∧ (k = 0 ↔ ¬F ⊆ G) := by
    intro G
    by_cases h : F ⊆ G
    · exact ⟨1, zero_le_one, by simp [h]⟩
    · exact ⟨0, le_rfl, by simp [h]⟩
  obtain ⟨k₁, n₁, e₁⟩ := wt [0, 4, 1, 5]
  obtain ⟨k₂, n₂, e₂⟩ := wt [0, 4, 12]
  obtain ⟨k₃, n₃, e₃⟩ := wt [0, 12, 16]
  obtain ⟨k₄, n₄, e₄⟩ := wt [0, 8, 16]
  obtain ⟨k₅, n₅, e₅⟩ := wt [0, 5, 8]
  have table : ∀ F ∈ facesAtZero,
      (¬F ⊆ [0, 12, 16] ∧ ¬F ⊆ [0, 8, 16] ∧ ¬F ⊆ [0, 5, 8] ↔ 4 ∈ F) ∧
      (¬F ⊆ [0, 4, 1, 5] ∧ ¬F ⊆ [0, 8, 16] ∧ ¬F ⊆ [0, 5, 8] ↔ 12 ∈ F) ∧
      (¬F ⊆ [0, 4, 1, 5] ∧ ¬F ⊆ [0, 4, 12] ∧ ¬F ⊆ [0, 5, 8] ↔ 16 ∈ F) ∧
      (¬F ⊆ [0, 4, 1, 5] ∧ ¬F ⊆ [0, 4, 12] ∧ ¬F ⊆ [0, 12, 16] ↔ 8 ∈ F) ∧
      (¬F ⊆ [0, 4, 12] ∧ ¬F ⊆ [0, 12, 16] ∧ ¬F ⊆ [0, 8, 16] ↔ 5 ∈ F) ∧
      ¬(¬F ⊆ [0, 4, 1, 5] ∧ ¬F ⊆ [0, 4, 12] ∧ ¬F ⊆ [0, 12, 16] ∧ ¬F ⊆ [0, 8, 16] ∧
        ¬F ⊆ [0, 5, 8]) := by
    decide +kernel
  have t := table F hF
  rw [← e₁, ← e₂, ← e₃, ← e₄, ← e₅] at t
  obtain ⟨t4, t12, t16, t8, t5, t0⟩ := t
  have sum : ∀ {k l m α β γ e : ℝ} {R : Prop}, 0 ≤ k → 0 ≤ l → 0 ≤ m → 0 < α → 0 < β → 0 < γ →
      e = k * α + l * β + m * γ → (k = 0 ∧ l = 0 ∧ m = 0 ↔ R) → 0 ≤ e ∧ (e = 0 ↔ R) := by
    intro k l m α β γ e R hk hl hm hα hβ hγ he hR
    have u1 := mul_nonneg hk hα.le
    have u2 := mul_nonneg hl hβ.le
    have u3 := mul_nonneg hm hγ.le
    refine ⟨by rw [he]; positivity, ?_⟩
    rw [he, add_eq_zero_iff_of_nonneg (add_nonneg u1 u2) u3, add_eq_zero_iff_of_nonneg u1 u2,
      mul_eq_zero_iff_right hα.ne', mul_eq_zero_iff_right hβ.ne', mul_eq_zero_iff_right hγ.ne',
      and_assoc]
    exact hR
  refine flat_of_signs hb hc hF (k₁ + k₂ * p + k₃ + k₄ * r + k₅ * p)
    (k₂ * q + k₃ + k₄ * p + k₅ * r) (k₂ * r + k₃ + k₄ * q - k₅ * q) ?_
    (sum n₃ n₄ n₅ (by linarith : 0 < 2 * c) s4 s4' ?_ t4)
    (sum n₁ n₄ n₅ (by linarith : 0 < 1 - b) s12 s12' ?_ t12)
    (sum n₁ n₂ n₅ (by linarith : 0 < 1 - c) s16 s16' ?_ t16)
    (sum n₁ n₂ n₃ (by linarith : 0 < 1 - b) s8 (by linarith : 0 < 2 * c) ?_ t8)
    (sum n₂ n₃ n₄ s4' (by linarith : 0 < 2 * b) s5 ?_ t5)
  · intro hx
    have v2 := mul_nonneg n₂ p0.le
    have v4 := mul_nonneg n₄ r0.le
    have v5 := mul_nonneg n₅ p0.le
    refine t0 ⟨by linarith, ?_, by linarith, ?_, ?_⟩
    · exact (mul_eq_zero_iff_right p0.ne').1 (by linarith)
    · exact (mul_eq_zero_iff_right r0.ne').1 (by linarith)
    · exact (mul_eq_zero_iff_right p0.ne').1 (by linarith)
  · linear_combination k₂ * a4
  · linear_combination k₂ * a12
  · linear_combination k₄ * a16
  · linear_combination k₄ * a8 + k₅ * a8'
  · linear_combination k₅ * a5

/-- The faces that contain the label `0` are the listed sets that contain it. -/
theorem flat_iff_of_zero {b c : ℝ} (hb : 0.51248 < b ∧ b < 0.51249)
    (hc : 0.29046 < c ∧ c < 0.29047) {S : Set (Fin 24)} (h0 : 0 ∈ S) :
    IsFlat b c S ↔ IsListed S := by
  constructor
  · intro h
    obtain ⟨l, hl, rfl⟩ := flat_imp hb hc h0 h
    obtain ⟨l', hl', e⟩ := List.mem_map.1 (mem_facesAtZero.2 l hl)
    exact ⟨l', hl', (set_eq_of_mask e).symm⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨l', hl', e⟩ := List.mem_map.1 (mem_facesAtZero.1 l hl h0)
    rw [← set_eq_of_mask e]
    exact flat_of_mem hb hc hl'

end Poly

open Poly in
/-- **The polyhedron.** The faces of the convex hull of `X(b, c)` are the 24 points, the 60 edges,
the 32 triangles and the 6 squares of the lists, and no other sets. -/
theorem polyhedron {b c : ℝ} (hb : 0.51248 < b ∧ b < 0.51249) (hc : 0.29046 < c ∧ c < 0.29047) :
    IsPolyhedron (X b c) := by
  intro S
  rw [isFace_iff, ← isListed_iff]
  have main : ∀ i ∈ S, (IsFlat b c S ↔ IsListed S) := by
    intro i hi
    rw [← transport (IsFlat b c) (fun _ => IsFlat.turnA) (fun _ => IsFlat.turnB) (path i) S,
      ← transport IsListed (fun _ => IsListed.turnA) (fun _ => IsListed.turnB) (path i) S]
    exact flat_iff_of_zero hb hc (by rw [Set.mem_preimage, turns_path]; exact hi)
  constructor
  · rintro ⟨⟨i, hi⟩, h⟩
    exact (main i hi).1 h
  · intro h
    have hne : S.Nonempty := by
      rcases (isListed_iff S).1 h with ⟨i, rfl⟩ | ⟨i, j, -, rfl⟩ | ⟨i, j, k, -, rfl⟩ |
        ⟨i, j, k, l, -, rfl⟩ <;> exact ⟨i, by simp⟩
    exact ⟨hne, (main _ hne.some_mem).2 h⟩

end P24.Shape
