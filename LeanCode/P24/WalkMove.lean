import P24.WalkRank
/-! # The moves of the search, as tables and as words -/
namespace P24.Walk
open Finset Hull24

/-- the new vertex `n` is joined to `X`; the edge `a b` is removed -/
def insT (G : AdjTable) (n a b : Vertex) (X : Finset Vertex) : AdjTable := fun i j =>
  if i = n then decide (j ∈ X) else if j = n then decide (i ∈ X) else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then false else G i j
/-- the new vertex `n` is joined to `X`; the edges from `u` to `m` are removed -/
def splT (G : AdjTable) (n u : Vertex) (X m : Finset Vertex) : AdjTable := fun i j =>
  if i = n then decide (j ∈ X) else if j = n then decide (i ∈ X) else if (i = u ∧ j ∈ m) ∨ (j = u ∧ i ∈ m) then false else G i j
/-- the edge `c e` is replaced by `a b` -/
def flpT (G : AdjTable) (c e a b : Vertex) : AdjTable := fun i j =>
  if (i = c ∧ j = e) ∨ (i = e ∧ j = c) then false else if (i = a ∧ j = b) ∨ (i = b ∧ j = a) then true else G i j

/-- a graph without a vertex `n` -/
structure Off (G : AdjTable) (n : Vertex) : Prop where
  sym : ∀ i j, G i j = G j i
  loop : ∀ i, G i i = false
  off : ∀ j, G n j = false
theorem Off.off' {G : AdjTable} {n : Vertex} (h : Off G n) (j : Vertex) : G j n = false := (h.sym _ _).trans (h.off j)
theorem Off.ne {G : AdjTable} {n i j : Vertex} (h : Off G n) (e : G i j = true) : i ≠ n ∧ j ≠ n :=
  ⟨fun k => by rw [k, h.off] at e; exact Bool.false_ne_true e, fun k => by rw [k, h.off'] at e; exact Bool.false_ne_true e⟩

theorem one_bit (i j : Vertex) : 1 <<< ((i.val <<< 5) + j.val) = mb {(i, j)} := by
  rw [shl5, Nat.shiftLeft_eq, one_mul, mb, bw_single]; rfl
theorem spr_shl (r : Finset Vertex) (n : Vertex) : T24.spr (wd r) <<< n.val = mb (r ×ˢ {n}) := by
  rw [spr_wd, ls, bw_shift, mb]
  refine bw_congr (fun a b h => Fin.ext ?_) inj_M fun k => ?_
  · simp only [e32] at h; omega
  · simp [e32, eM]
theorem wd_shl (r : Finset Vertex) (n : Vertex) : wd r <<< (n.val <<< 5) = mb ({n} ×ˢ r) := by
  rw [wd, bw_shift, mb, shl5]
  refine bw_congr (fun a b h => Fin.ext ?_) inj_M fun k => ?_
  · simp only [eV] at h; omega
  · simp [eV, eM, add_comm]

section
variable {G : AdjTable} {n a b u c e : Vertex} {X m C : Finset Vertex}

theorem insA_word (h : Off G n) (ab : G a b = true) (nX : n ∉ X) :
    T24.insA (word G) n.val a.val b.val (wd X) = word (insT G n a b X) := by
  change ((word G - (1 <<< ((a.val <<< 5) + b.val) + 1 <<< ((b.val <<< 5) + a.val))) + T24.spr (wd X) <<< n.val) + wd X <<< (n.val <<< 5) = _
  have ne : a ≠ b := fun e => by rw [e, h.loop] at ab; exact Bool.false_ne_true ab
  have na := h.ne ab
  rw [one_bit, one_bit, spr_shl, wd_shl, mb_add (by simp [ne]), word, mb_sub, mb_add, mb_add, word]
  · refine congrArg mb ?_; ext ⟨i, j⟩
    simp only [mem_union, mem_sdiff, mem_dart, mem_singleton, mem_product, Prod.mk.injEq, insT]
    by_cases i1 : i = n
    · subst i1; by_cases j1 : j = i
      · subst j1; simp [h.loop, nX]
      · simp [h.off, j1]
    · by_cases j1 : j = n
      · subst j1; simp [h.off', i1]
      · simp only [i1, j1, if_false, and_false, false_and, or_false]
        split <;> rename_i t <;> simp [t]
  · rw [disjoint_left]; rintro ⟨i, j⟩ h1 h2
    simp only [mem_union, mem_sdiff, mem_dart, mem_singleton, mem_product, Prod.mk.injEq] at h1 h2
    rcases h1 with h1|h1
    · exact (h.ne h1.1).1 h2.1
    · exact nX (h2.1 ▸ h1.1)
  · rw [disjoint_left]; rintro ⟨i, j⟩ h1 h2
    simp only [mem_sdiff, mem_dart, mem_singleton, mem_product] at h1 h2
    exact (h.ne h1.1).2 h2.2
  · intro p hp
    simp only [mem_union, mem_singleton] at hp
    rcases hp with rfl|rfl
    · simpa using ab
    · simpa [h.sym b a] using ab

theorem splA_word (h : Off G n) (nX : n ∉ X) (sm : m ⊆ hood G u) :
    T24.splA (word G) n.val u.val (wd X) (wd m) = word (splT G n u X m) := by
  change ((word G - (wd m <<< (u.val <<< 5) + T24.spr (wd m) <<< u.val)) + T24.spr (wd X) <<< n.val) + wd X <<< (n.val <<< 5) = _
  have um : u ∉ m := fun e => by have := hood_mem.mp (sm e); rw [h.loop] at this; exact Bool.false_ne_true this
  rw [spr_shl, spr_shl, wd_shl, wd_shl, mb_add, word, mb_sub, mb_add, mb_add, word]
  · refine congrArg mb ?_; ext ⟨i, j⟩
    simp only [mem_union, mem_sdiff, mem_dart, mem_singleton, mem_product, splT]
    by_cases i1 : i = n
    · subst i1; by_cases j1 : j = i
      · subst j1; simp [h.loop, nX]
      · simp [h.off, j1]
    · by_cases j1 : j = n
      · subst j1; simp [h.off', i1]
      · simp only [i1, j1, if_false, and_false, false_and, or_false]
        split <;> rename_i t
        · simp only [Bool.false_eq_true, iff_false, not_and, not_not]; intro _; tauto
        · simp only [and_iff_left_iff_imp]; intro _; tauto
  · rw [disjoint_left]; rintro ⟨i, j⟩ h1 h2
    simp only [mem_union, mem_sdiff, mem_dart, mem_singleton, mem_product] at h1 h2
    rcases h1 with h1|h1
    · exact (h.ne h1.1).1 h2.1
    · exact nX (h2.1 ▸ h1.1)
  · rw [disjoint_left]; rintro ⟨i, j⟩ h1 h2
    simp only [mem_sdiff, mem_dart, mem_singleton, mem_product] at h1 h2
    exact (h.ne h1.1).2 h2.2
  · rintro ⟨i, j⟩ hp
    simp only [mem_union, mem_product, mem_singleton] at hp
    rw [mem_dart]
    rcases hp with ⟨rfl, k⟩|⟨k, rfl⟩
    · exact hood_mem.mp (sm k)
    · exact (h.sym _ _).trans (hood_mem.mp (sm k))
  · rw [disjoint_left]; rintro ⟨i, j⟩ h1 h2
    simp only [mem_product, mem_singleton] at h1 h2
    exact um (h1.1 ▸ h2.1)

theorem flpA_word (sym : ∀ i j, G i j = G j i) (loop : ∀ i, G i i = false) (ce : G c e = true) (ab : G a b = false) (ne : a ≠ b) :
    T24.flpA (word G) c.val e.val a.val b.val = word (flpT G c e a b) := by
  change (word G - (1 <<< ((c.val <<< 5) + e.val) + 1 <<< ((e.val <<< 5) + c.val))) + (1 <<< ((a.val <<< 5) + b.val) + 1 <<< ((b.val <<< 5) + a.val)) = _
  have ne' : c ≠ e := fun k => by rw [k, loop] at ce; exact Bool.false_ne_true ce
  have ba : G b a = false := (sym _ _).trans ab
  rw [one_bit, one_bit, one_bit, one_bit, mb_add (by simp [ne']), mb_add (by simp [ne]), word, mb_sub, mb_add, word]
  · refine congrArg mb ?_; ext ⟨i, j⟩
    simp only [mem_union, mem_sdiff, mem_dart, mem_singleton, Prod.mk.injEq, flpT]
    by_cases t : (i = c ∧ j = e) ∨ (i = e ∧ j = c)
    · have : ¬((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
        have ij : G i j = true := by rcases t with ⟨rfl, rfl⟩|⟨rfl, rfl⟩; exact ce; exact (sym _ _).trans ce
        rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩)
        · rw [ab] at ij; exact Bool.false_ne_true ij
        · rw [ba] at ij; exact Bool.false_ne_true ij
      simp [t, this]
    · by_cases t' : (i = a ∧ j = b) ∨ (i = b ∧ j = a) <;> simp [t, t']
  · rw [disjoint_left]; rintro ⟨i, j⟩ h1 h2
    simp only [mem_union, mem_sdiff, mem_dart, mem_singleton, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨rfl, rfl⟩|⟨rfl, rfl⟩
    · rw [ab] at h1; exact Bool.false_ne_true h1.1
    · rw [ba] at h1; exact Bool.false_ne_true h1.1
  · intro p hp
    simp only [mem_union, mem_singleton] at hp
    rcases hp with rfl|rfl
    · simpa using ce
    · simpa [sym e c] using ce

/-! ### Neighbourhoods and degrees after a move -/
theorem insT_new : hood (insT G n a b X) n = X := by ext j; simp [insT]
theorem insT_hood (h : Off G n) {i : Vertex} (hi : i ≠ n) (nX : n ∉ X) :
    hood (insT G n a b X) i = (if i = a then (hood G i).erase b else if i = b then (hood G i).erase a else hood G i) ∪ (if i ∈ X then {n} else ∅) := by
  ext j
  simp only [hood_mem, insT, hi, if_false, mem_union]
  by_cases j1 : j = n
  · subst j1
    have k : j ∉ hood G i := by simp [h.off']
    have k1 : j ∉ (if i = a then (hood G i).erase b else if i = b then (hood G i).erase a else hood G i) := by
      split; exact fun e => k (mem_of_mem_erase e); split; exact fun e => k (mem_of_mem_erase e); exact k
    simp only [if_true, decide_eq_true_eq, k1, false_or]; split <;> simp_all
  · have k : j ∉ (if i ∈ X then ({n} : Finset Vertex) else ∅) := by split <;> simp [j1]
    simp only [j1, if_false, k, or_false]
    by_cases ia : i = a
    · subst ia; by_cases ib : i = b
      · subst ib; by_cases jb : j = i <;> simp [jb]
      · by_cases jb : j = b <;> simp [jb, ib]
    · by_cases ib : i = b
      · subst ib; by_cases ja : j = a <;> simp [ja, ia]
      · simp [ia, ib]
theorem splT_new : hood (splT G n u X m) n = X := by ext j; simp [splT]
theorem splT_hood (h : Off G n) {i : Vertex} (hi : i ≠ n) (nX : n ∉ X) :
    hood (splT G n u X m) i = (((hood G i) \ (if i = u then m else ∅)) \ (if i ∈ m then {u} else ∅)) ∪ (if i ∈ X then {n} else ∅) := by
  ext j
  simp only [hood_mem, splT, hi, if_false, mem_union, mem_sdiff]
  by_cases j1 : j = n
  · subst j1
    simp only [if_true, decide_eq_true_eq, h.off', Bool.false_eq_true, false_and, false_or]; split <;> simp_all
  · have k : j ∉ (if i ∈ X then ({n} : Finset Vertex) else ∅) := by split <;> simp [j1]
    simp only [j1, if_false, k, or_false]
    by_cases t : (i = u ∧ j ∈ m) ∨ (j = u ∧ i ∈ m)
    · simp only [t, if_true, Bool.false_eq_true, false_iff, not_and, not_not]
      rintro ⟨_, h1⟩
      rcases t with ⟨rfl, t⟩|⟨rfl, t⟩
      · simp [t] at h1
      · simp [t]
    · simp only [t, if_false]
      push Not at t
      refine ⟨fun e => ⟨⟨e, ?_⟩, ?_⟩, fun e => e.1.1⟩
      · split
        · exact t.1 ‹_›
        · simp
      · split
        · rw [mem_singleton]; exact fun e => t.2 e ‹_›
        · simp
theorem flpT_hood (sym : ∀ i j, G i j = G j i) (ce : G c e = true) (ab : G a b = false) (i : Vertex) :
    hood (flpT G c e a b) i = ((hood G i) \ ((if i = c then {e} else ∅) ∪ (if i = e then {c} else ∅))) ∪ ((if i = a then {b} else ∅) ∪ (if i = b then {a} else ∅)) := by
  have ba : G b a = false := (sym _ _).trans ab
  have ec : G e c = true := (sym _ _).trans ce
  ext j
  simp only [hood_mem, flpT, mem_union, mem_sdiff]
  have k1 : j ∈ (if i = a then ({b} : Finset Vertex) else ∅) ↔ i = a ∧ j = b := by split <;> simp_all
  have k2 : j ∈ (if i = b then ({a} : Finset Vertex) else ∅) ↔ i = b ∧ j = a := by split <;> simp_all
  have k3 : j ∈ (if i = c then ({e} : Finset Vertex) else ∅) ↔ i = c ∧ j = e := by split <;> simp_all
  have k4 : j ∈ (if i = e then ({c} : Finset Vertex) else ∅) ↔ i = e ∧ j = c := by split <;> simp_all
  rw [k1, k2, k3, k4]
  by_cases t : (i = c ∧ j = e) ∨ (i = e ∧ j = c)
  · have : ¬((i = a ∧ j = b) ∨ (i = b ∧ j = a)) := by
      have ij : G i j = true := by rcases t with ⟨rfl, rfl⟩|⟨rfl, rfl⟩ <;> assumption
      rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩) <;> simp_all
    simp [t, this]
  · by_cases t' : (i = a ∧ j = b) ∨ (i = b ∧ j = a) <;> simp [t, t']
end
end P24.Walk
