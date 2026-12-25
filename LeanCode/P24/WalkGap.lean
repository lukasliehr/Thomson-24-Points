import P24.WalkFam
/-! # Good edges between vertices of degree five, up to 24 vertices

A side of a separating induced square. Any new square made up of these four
vertices and that side, using at least one new vertex, cuts off a strictly
smaller side; a side has at least eight vertices, and at least ten if two
adjacent corners have degree 5. The case 24 = 4 + 10 + 10 is excluded
by a deep vertex of a side with eight vertices. -/
noncomputable section
namespace P24.Walk.Layers
open P24.Hull24 Finset
open scoped Classical
variable {G : AdjTable} {x y z w a b i j t : Vertex} {S A B : Finset Vertex}


structure Side (G : AdjTable) (S A : Finset Vertex) : Prop where
  part : A ⊆ support G \ S
  some : A.Nonempty
  other : ∃ j ∈ support G \ S, j ∉ A
  closed : ClosedOn G (support G \ S) (· ∈ A)

structure Surface (G : AdjTable) : Prop where
  m : Mesh G
  sup : Linked G (support G)
  sep : Separates G
  low : ∀ i ∈ support G, 5 ≤ (hood G i).card

theorem make_side (s : Surface G) (cy : RingSet G S) :
    ∃ A, Side G S A := by
  have sep := s.sep S cy
  unfold Linked at sep
  push Not at sep
  obtain ⟨P,cl,i,hi,e,j,hj,n⟩ := sep
  exact ⟨(support G \ S).filter P,filter_subset _ _,⟨i,mem_filter.mpr ⟨hi,e⟩⟩,
    ⟨j,hj,fun t => n (mem_filter.mp t).2⟩,fun u v a b uv up =>
      mem_filter.mpr ⟨b,cl u v a b uv (mem_filter.mp up).2⟩⟩

namespace Side
variable (h : Side G S A)
include h

theorem active (e : i ∈ A) : i ∈ support G := (mem_sdiff.mp (h.part e)).1

theorem away (e : i ∈ A) : i ∉ S := (mem_sdiff.mp (h.part e)).2

theorem complement (m : Mesh G) : Side G S ((support G \ S) \ A) :=
  ⟨sdiff_subset,
   let ⟨u,r,t⟩ := h.other
   ⟨u,mem_sdiff.mpr ⟨r,t⟩⟩,
   let ⟨u,r⟩ := h.some
   ⟨u,h.part r,fun f => (mem_sdiff.mp f).2 r⟩,
   fun u v p q uv gu => mem_sdiff.mpr ⟨q,fun gv =>
     (mem_sdiff.mp gu).2 (h.closed v u q p (m.rev uv) gv)⟩⟩

theorem contain (m : Mesh G) (e : i ∈ A) (edge : G i j = true) (out : j ∉ S) : j ∈ A :=
  h.closed i j (h.part e) (mem_sdiff.mpr ⟨m.vertex (m.rev edge),out⟩) edge e

theorem hood_le (m : Mesh G) (e : i ∈ A) : hood G i ⊆ S ∪ A :=
  fun _ t => mem_union.mpr (or_iff_not_imp_left.mpr (h.contain m e (hood_mem.mp t)))

theorem touch (s : Surface G) (cy : RingSet G S) (lk : Linked G S) (hi : i ∈ S) :
    ∃ j ∈ A, G i j = true := by
  by_contra bad
  obtain ⟨u,r⟩ := h.some
  have out : Mesh.OutsideOn G S (fun v => v ∉ A) i :=
    fun j t _ p => bad ⟨j,p,t⟩
  have cl : ClosedOn G (support G \ S) (fun v => v ∉ A) :=
    fun a b x y z k t => k (h.closed _ _ y x (s.m.rev z) t)
  exact s.m.reach_out cy lk s.sup hi cl out u (h.part r) r

theorem shrink (s : Surface G) (cy : RingSet G S) (lk : Linked G S)
    (new : RingSet G B) (sub : B ⊆ S ∪ A) (unused : i ∈ S) (off : i ∉ B) :
    ∃ U, Side G B U ∧ U ⊆ A := by
  have notB (v : Vertex) (hv : v ∉ S) (ha : v ∉ A) : v ∉ B :=
    fun e => ha ((mem_union.mp (sub e)).resolve_left hv)
  have iB : i ∈ support G \ B := by
    obtain ⟨v,_,iv⟩ := h.touch s cy lk unused
    exact mem_sdiff.mpr ⟨s.m.vertex iv,off⟩
  obtain ⟨V,d⟩ := make_side s new
  obtain ⟨U,u,iu⟩ : ∃ U, Side G B U ∧ i ∉ U :=
    if a : i ∈ V then ⟨_,d.complement s.m,fun z => (mem_sdiff.mp z).2 a⟩
    else ⟨V,d,a⟩
  let P := fun v => v ∈ A ∨ v ∉ U
  have cl : ClosedOn G (support G \ S) P := by
    intro v t hv ht e pv
    by_cases ta : t ∈ A
    · exact .inl ta
    have va : v ∉ A := fun va => ta (h.closed _ _ hv ht e va)
    exact .inr fun tu => pv.resolve_left va
      (u.contain s.m tu (s.m.rev e) (notB _ (mem_sdiff.mp hv).2 va))
  have around : Mesh.OutsideOn G S P i :=
    fun v iv outside => .inr fun vu => iu (u.contain s.m vu (s.m.rev iv) off)
  have outside := s.m.reach_out cy lk s.sup unused cl around
  refine ⟨U,u,fun v vu => ?_⟩
  by_cases vs : v ∈ S
  · obtain ⟨t,ht,e⟩ := (h.complement s.m).touch s cy lk vs
    have ts := (mem_sdiff.mp (mem_sdiff.mp ht).1).2
    have ta := (mem_sdiff.mp ht).2
    exact ((outside t (mem_sdiff.mp ht).1).resolve_left ta
      (u.contain s.m vu e (notB _ ts ta))).elim
  exact (outside v (mem_sdiff.mpr ⟨u.active vu,vs⟩)).resolve_right (not_not.mpr vu)

end Side

/-! ### from FaceCorner -/
namespace Side

theorem near (s : Surface G) (q : Square G x y z w) (h : Side G (four x y z w) A) :
    ∃ i ∈ A, G x i = true ∧ G y i = true := by
  let C := hood G x ∩ A
  have lk := s.m.erase_linked (s.m.link x) (fun _ e => s.m.link_reg e)
    (hood_mem.mpr (s.m.rev q.d))
  have ay : y ∈ (hood G x).erase w := mem_erase.mpr ⟨q.yw,hood_mem.mpr q.a⟩
  have out {v} (vA : v ∈ A) : v ≠ w ∧ v ≠ y :=
    ⟨fun e => h.away vA (by simp [four,e]),fun e => h.away vA (by simp [four,e])⟩
  have sub : C ⊆ ((hood G x).erase w).erase y := fun v hv =>
    let ⟨a,b⟩ := out (mem_inter.mp hv).2
    mem_erase.mpr ⟨b,mem_erase.mpr ⟨a,(mem_inter.mp hv).1⟩⟩
  have nz : C.Nonempty :=
    let ⟨v,av,xv⟩ := h.touch s (q.ring s.m) (q.conn s.m) (by simp [four] : x ∈ four x y z w)
    ⟨v,mem_inter.mpr ⟨hood_mem.mpr xv,av⟩⟩
  have cl : ClosedOn G (((hood G x).erase w).erase y) (· ∈ C) := by
    intro a b _ hb ab ah
    obtain ⟨by',u⟩ := mem_erase.mp hb
    obtain ⟨bw,bx⟩ := mem_erase.mp u
    have bs : b ∉ four x y z w := fun r => by
      have p := mem_inter.mpr ⟨bx,r⟩
      rw [q.inside s.m,mem_insert,mem_singleton] at p
      exact bw (p.resolve_left by')
    exact mem_inter.mpr ⟨bx,h.contain s.m (mem_inter.mp ah).2 ab bs⟩
  obtain ⟨v,hv,yv⟩ := s.m.touch lk ay sub nz cl
  exact ⟨v,(mem_inter.mp hv).2,hood_mem.mp (mem_inter.mp hv).1,yv⟩

theorem unique (s : Surface G) (q : Square G x y z w) (h : Side G (four x y z w) A)
    (ia : i ∈ A) (ja : j ∈ A) (xi : G x i = true) (yi : G y i = true)
    (xj : G x j = true) (yj : G y j = true) : i = j := by
  obtain ⟨u,hu,xu,yu⟩ := (h.complement s.m).near s q
  have ne : i ≠ u := fun e => (mem_sdiff.mp hu).2 (e ▸ ia)
  have p := mem_inter.mpr ⟨hood_mem.mpr xj,hood_mem.mpr yj⟩
  rw [s.m.extension q.a xi yi xu yu ne,mem_insert,mem_singleton] at p
  exact (p.resolve_right (fun e => (mem_sdiff.mp hu).2 (e ▸ ja))).symm

theorem perimeter (s : Surface G) (q : Square G x y z w) :
    four x y z w ⊆ support G := by
  intro k hk
  simp only [four,mem_insert,mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · exact s.m.vertex q.a
  · exact s.m.vertex q.b
  · exact s.m.vertex q.c
  · exact s.m.vertex q.d

theorem no_hub (s : Surface G) (q : Square G x y z w)
    (xi : G x i = true) (yi : G y i = true) (zi : G z i = true) (wi : G w i = true) : False := by
  have t := s.low i (s.m.vertex (s.m.rev xi))
  rw [center_four s.m q xi yi zi wi,q.size s.m] at t
  omega

end Side

def Minimal (G : AdjTable) (S A : Finset Vertex) :=
  ∀ ⦃a⦄, a ∈ A → ∀ ⦃b c d⦄, Square G a b c d → c ∉ S ∪ A

namespace Minimal

theorem opposite (s : Surface G) (q : Square G x y z w)
    (h : Side G (four x y z w) A) (m : Minimal G (four x y z w) A)
    (ia : i ∈ A) (xi : G x i = true) (zi : G z i = true) : False := by
  have diff (j) (e : j ∈ four x y z w) : i ≠ j := fun eq => h.away ia (eq.symm ▸ e)
  have yi : G y i = true :=
    Bool.eq_true_of_not_eq_false fun n =>
      m ia (show Square G i x y z from
        ⟨s.m.rev xi,q.a,q.b,zi,(s.m.sym _ _).trans n,q.ac,diff _ (by simp [four]),q.xz⟩)
          (by simp [four])
  have wi : G w i = true :=
    Bool.eq_true_of_not_eq_false fun n =>
      m ia (show Square G i z w x from
        ⟨s.m.rev zi,q.c,q.d,xi,(s.m.sym _ _).trans n,(s.m.sym _ _).trans q.ac,
          diff _ (by simp [four]),q.xz.symm⟩) (by simp [four])
  exact Side.no_hub s q xi yi zi wi

theorem opposite' (s : Surface G) (q : Square G x y z w)
    (h : Side G (four x y z w) A) (m : Minimal G (four x y z w) A)
    (ia : i ∈ A) (yi : G y i = true) (wi : G w i = true) : False :=
  opposite s (q.rot s.m) (q.rotate_set ▸ h) (q.rotate_set ▸ m) ia yi wi

end Minimal

/-! ### from FaceDeep -/
namespace Minimal
variable (s : Surface G) (q : Square G x y z w)
  (h : Side G (four x y z w) A) (m : Minimal G (four x y z w) A)

include s q h m

theorem anchor_bound (ia : i ∈ A) : (hood G i ∩ four x y z w).card ≤ 2 := by
  have sub : four x y z w ⊆ {x,z} ∪ ({y,w} : Finset Vertex) := by
    intro v hv
    simp [four] at hv ⊢
    tauto
  have bound (u v : Vertex) (p : G u i = true → G v i = true → False) :
      (hood G i ∩ {u,v}).card ≤ 1 := by
    rcases Bool.eq_false_or_eq_true (G i u) with e|e
    · have t : G i v = false := Bool.eq_false_iff.mpr fun q => p (s.m.rev e) (s.m.rev q)
      have b : hood G i ∩ {u,v} ⊆ {u} := by intro r hr; simp at hr ⊢;grind
      exact (card_le_card b).trans_eq (card_singleton _)
    · have b : hood G i ∩ {u,v} ⊆ {v} := by intro r hr; simp at hr ⊢;grind
      exact (card_le_card b).trans_eq (card_singleton _)
  have le := card_le_card (inter_subset_inter (Subset.refl (hood G i)) sub)
  rw [inter_union_distrib_left] at le
  exact le.trans ((card_union_le _ _).trans (Nat.add_le_add
    (bound x z (opposite s q h m ia)) (bound y w (opposite' s q h m ia))))

theorem deep : ∃ u ∈ A, hood G u ⊆ A := by
  obtain ⟨v,av,xv,yv⟩ := h.near s q
  have vz : G v z = false := Bool.eq_false_iff.mpr fun t => opposite s q h m av xv (s.m.rev t)
  have vw : G v w = false := Bool.eq_false_iff.mpr fun t => opposite' s q h m av yv (s.m.rev t)
  have vo := h.away av
  simp only [four,mem_insert,mem_singleton,not_or] at vo
  by_contra no
  replace no : ∀ i, i ∈ A → ¬hood G i ⊆ A := fun i hi t => no ⟨i,hi,t⟩
  have cover : hood G v ⊆ (hood G v ∩ hood G x) ∪ (hood G v ∩ hood G y) := by
    intro i vi
    have edge := hood_mem.mp vi
    by_cases xi : G x i = true
    · exact mem_union.mpr (.inl (mem_inter.mpr ⟨vi,hood_mem.mpr xi⟩))
    by_cases yi : G y i = true
    · exact mem_union.mpr (.inr (mem_inter.mpr ⟨vi,hood_mem.mpr yi⟩))
    have ix : i ≠ x := fun e => yi (e.symm ▸ s.m.rev q.a)
    have iy : i ≠ y := fun e => xi (e.symm ▸ q.a)
    have iz : i ≠ z := fun e => Bool.false_ne_true (vz.symm.trans (e ▸ edge))
    have iw : i ≠ w := fun e => Bool.false_ne_true (vw.symm.trans (e ▸ edge))
    have ai := h.contain s.m av edge (by simp [four,ix,iy,iz,iw])
    apply False.elim
    apply no i ai
    intro j ij
    have e := hood_mem.mp ij
    by_cases js : j ∈ four x y z w
    · simp only [four,mem_insert,mem_singleton] at js
      rcases js with rfl|rfl|rfl|rfl
      · exact (xi (s.m.rev e)).elim
      · exact (yi (s.m.rev e)).elim
      · have q' : Square G v y j i :=
          ⟨s.m.rev yv,q.b,s.m.rev e,s.m.rev edge,vz,Bool.eq_false_iff.mpr yi,
            vo.2.2.1,iy.symm⟩
        exact (m av q' (by simp [four])).elim
      · have q' : Square G v x j i :=
          ⟨s.m.rev xv,s.m.rev q.d,s.m.rev e,s.m.rev edge,vw,Bool.eq_false_iff.mpr xi,
            vo.2.2.2,ix.symm⟩
        exact (m av q' (by simp [four])).elim
    exact h.contain s.m ai e js
  have c := (s.low v (h.active av)).trans ((card_le_card cover).trans (card_union_le _ _))
  rw [s.m.adj v x (s.m.rev xv),s.m.adj v y (s.m.rev yv)] at c
  omega

omit q h in
theorem common_le (ia : i ∈ A) (ja : j ∈ A) (ne : i ≠ j) (e : G i j = false) :
    (hood G i ∩ hood G j).card ≤ 2 := by
  let T := hood G i ∩ hood G j
  have clique {v u} (hv : v ∈ T) (hu : u ∈ T) (ne' : v ≠ u) : G v u = true := by
    have ⟨a,b⟩ := mem_inter.mp hv
    have ⟨c,d⟩ := mem_inter.mp hu
    exact Bool.eq_true_of_not_eq_false fun z =>
      m ia (show Square G i v j u from ⟨hood_mem.mp a,s.m.rev (hood_mem.mp b),hood_mem.mp d,
        s.m.rev (hood_mem.mp c),e,z,ne,ne'⟩) (mem_union_right _ ja)
  by_cases two : ∃ u ∈ T, ∃ v ∈ T, u ≠ v
  · obtain ⟨u,hu,v,hv,uv⟩ := two
    have sub : T ⊆ {u,v} := by
      intro r hr
      rw [mem_insert,mem_singleton]
      by_contra! no
      have t := s.m.hood_free i u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 r (mem_inter.mp hr).1
        (clique hu hv uv) (clique hv hr no.2.symm)
      exact Bool.false_ne_true (t.symm.trans (clique hr hu no.1))
    exact (card_le_card sub).trans_eq (by simp [uv])
  have t : T.card ≤ 1 := card_le_one.mpr fun u hu v hv =>
    Classical.byContradiction fun ne' => two ⟨u,hu,v,hv,ne'⟩
  exact t.trans (by decide)

theorem universal (small : A.card ≤ 7) (ia : i ∈ A) (deep : hood G i ⊆ A)
    (ja : j ∈ A) (ne : i ≠ j) : G i j = true := by
  by_contra bad
  have ij : G i j = false := Bool.eq_false_iff.mpr bad
  have ii : i ∉ hood G i := by simp [s.m.loop]
  have ji : j ∉ hood G i := by simp [ij]
  have sub : insert i (insert j (hood G i)) ⊆ A := insert_subset ia (insert_subset ja deep)
  have eq := eq_of_subset_of_card_le sub (by
    rw [card_insert_of_notMem (by simp [ne,ii]),card_insert_of_notMem ji]
    have := s.low i (h.active ia);omega)
  have cover : hood G j ⊆ (hood G j ∩ four x y z w) ∪ (hood G i ∩ hood G j) := by
    intro v hv
    refine mem_union.mpr ((mem_union.mp (h.hood_le s.m ja hv)).imp (fun k => mem_inter.mpr ⟨hv,k⟩)
      (fun k => mem_inter.mpr ⟨?_,hv⟩))
    rw [←eq,mem_insert,mem_insert] at k
    rcases k with rfl|rfl|a
    · exact (bad (s.m.rev (hood_mem.mp hv))).elim
    · simp [s.m.loop] at hv
    exact a
  have cnt := (s.low j (h.active ja)).trans ((card_le_card cover).trans (card_union_le _ _))
  have a := anchor_bound s q h m ja
  have b := common_le s m ia ja ne ij
  omega

end Minimal

/-! ### from FaceEight -/
namespace Minimal
variable (s : Surface G) (q : Square G x y z w)
  (h : Side G (four x y z w) A) (m : Minimal G (four x y z w) A)
include s q h m

theorem meets (ia : i ∈ A) (b : 2 ≤ (hood G i ∩ four x y z w).card) :
    G x i = true ∨ G z i = true := by
  by_contra! bad
  have v : hood G i ∩ four x y z w ⊆ {y,w} := by
    intro j hj
    have t := s.m.rev (hood_mem.mp (mem_inter.mp hj).1)
    have l := (mem_inter.mp hj).2
    simp only [four,mem_insert,mem_singleton] at l ⊢
    rcases l with rfl|rfl|rfl|rfl
    · exact (bad.1 t).elim
    · exact .inl rfl
    · exact (bad.2 t).elim
    · exact .inr rfl
  have eq := eq_of_subset_of_card_le v ((by simp [q.yw] : ({y,w}:Finset Vertex).card ≤ 2).trans b)
  have t (j) (p : j ∈ ({y,w}:Finset Vertex)) : G j i = true :=
    s.m.rev (hood_mem.mp (mem_inter.mp (eq.symm ▸ p : j ∈ hood G i ∩ four x y z w)).1)
  exact opposite' s q h m ia (t y (by simp)) (t w (by simp))

theorem boundary_markers : ∃ v u b c : Vertex, ∀ i ∈ A, 2 ≤ (hood G i ∩ four x y z w).card →
    i ∈ ({v,u,b,c} : Finset Vertex) := by
  have q₁ := q.rot s.m
  have q₂ := q₁.rot s.m
  have q₃ := q₂.rot s.m
  have h₁ : Side G (four y z w x) A := q.rotate_set ▸ h
  have h₂ : Side G (four z w x y) A := q₁.rotate_set ▸ h₁
  have h₃ : Side G (four w x y z) A := q₂.rotate_set ▸ h₂
  obtain ⟨v,av,xv,yv⟩ := h.near s q
  obtain ⟨u,au,yu,zu⟩ := h₁.near s q₁
  obtain ⟨b,ab,zb,wb⟩ := h₂.near s q₂
  obtain ⟨c,ac,wc,xc⟩ := h₃.near s q₃
  refine ⟨v,u,b,c,fun i ai d => ?_⟩
  have v₁ := meets s q h m ai d
  have v₂ := meets s q₁ h₁ (q.rotate_set ▸ m) ai (q.rotate_set ▸ d)
  simp only [mem_insert,mem_singleton]
  rcases v₁ with a|a <;> rcases v₂ with d|d
  · exact .inl (h.unique s q ai av a d xv yv)
  · exact .inr (.inr (.inr (h₃.unique s q₃ ai ac d a wc xc)))
  · exact .inr (.inl (h₁.unique s q₁ ai au d a yu zu))
  · exact .inr (.inr (.inl (h₂.unique s q₂ ai ab a d zb wb)))

theorem eight : 8 ≤ A.card := by
  by_contra! small
  obtain ⟨v,av,hv⟩ := deep s q h m
  obtain ⟨u,b,c,d,cover⟩ := boundary_markers s q h m
  have low (i) (hi : i ∈ hood G v) : 2 ≤ (hood G i ∩ four x y z w).card := by
    have sub : hood G i ⊆ (hood G i ∩ four x y z w) ∪ insert v (hood G i ∩ hood G v) := by
      intro j ij
      rcases mem_union.mp (h.hood_le s.m (hv hi) ij) with e|e
      · exact mem_union_left _ (mem_inter.mpr ⟨ij,e⟩)
      by_cases jv : j = v
      · exact mem_union_right _ (mem_insert.mpr (.inl jv))
      exact mem_union_right _ (mem_insert.mpr (.inr (mem_inter.mpr ⟨ij,
        hood_mem.mpr (universal s q h m (by omega) av hv e (Ne.symm jv))⟩)))
    have cnt := (s.low i (h.active (hv hi))).trans ((card_le_card sub).trans (card_union_le _ _))
    have t := card_insert_le v (hood G i ∩ hood G v)
    rw [s.m.link_reg hi] at t
    omega
  have sub : hood G v ⊆ {u,b,c,d} := fun i hi => cover i (hv hi) (low _ hi)
  have t := (s.low v (h.active av)).trans (card_le_card sub)
  have s₁ := card_insert_le u ({b,c,d}:Finset Vertex)
  have s₂ := card_insert_le b ({c,d}:Finset Vertex)
  have s₃ := card_insert_le c ({d}:Finset Vertex)
  rw [card_singleton] at s₃
  omega

end Minimal

theorem Side.eight (s : Surface G) (q : Square G x y z w) (h : Side G (four x y z w) A) :
    8 ≤ A.card := by
  induction A using Finset.strongInductionOn generalizing x y z w with
  | _ A ih =>
    by_cases m : Minimal G (four x y z w) A
    · exact Minimal.eight s q h m
    unfold Minimal at m
    push Not at m
    obtain ⟨a,aa,b,c,d,r,bc⟩ := m
    have sub : four a b c d ⊆ four x y z w ∪ A := by
      intro v hv
      simp only [four,mem_insert,mem_singleton] at hv
      rcases hv with rfl|rfl|rfl|rfl
      · exact mem_union_right _ aa
      · exact h.hood_le s.m aa (hood_mem.mpr r.a)
      · exact bc
      · exact h.hood_le s.m aa (hood_mem.mpr (s.m.rev r.d))
    have non : ¬ four x y z w ⊆ four a b c d := by
      intro le
      have e := eq_of_subset_of_card_le le ((r.size s.m).trans (q.size s.m).symm).le
      exact h.away aa (e.symm ▸ (by simp [four] : a ∈ four a b c d))
    obtain ⟨v,vi,vo⟩ := not_subset.mp non
    obtain ⟨U,hu,ua⟩ := h.shrink s (q.ring s.m) (q.conn s.m) (r.ring s.m) sub vi vo
    have lt : U ⊂ A :=
      ⟨ua,fun ba => hu.away (ba aa) (by simp [four])⟩
    exact (ih U lt r hu).trans (card_le_card ua)


/-! ### from FacePeel -/
namespace Side
variable (s : Surface G) (q : Square G x y z w) (h : Side G (four x y z w) A)
include s q h

theorem count_x : (hood G x ∩ A).card +
    (hood G x ∩ ((support G \ four x y z w) \ A)).card + 2 = (hood G x).card := by
  let C := hood G x \ four x y z w
  let D := hood G x ∩ A
  have sub : D ⊆ C := fun i hi => mem_sdiff.mpr ⟨(mem_inter.mp hi).1,h.away (mem_inter.mp hi).2⟩
  have eq : hood G x ∩ ((support G \ four x y z w) \ A) = C \ D := by
    ext i
    have act : i ∈ hood G x → i ∈ support G :=
      fun hi => s.m.vertex (s.m.rev (hood_mem.mp hi))
    simp only [C,D,mem_inter,mem_sdiff]
    tauto
  rw [eq,add_comm (hood G x ∩ A).card,card_sdiff_add_card_eq_card sub]
  have e := card_sdiff_add_card_inter (hood G x) (four x y z w)
  rw [q.neighbors s.m] at e
  exact e

theorem count_y : (hood G y ∩ A).card +
    (hood G y ∩ ((support G \ four x y z w) \ A)).card + 2 = (hood G y).card := by
  rw [q.rotate_set]
  exact count_x s (q.rot s.m) (q.rotate_set ▸ h)

omit s q in
theorem swap_side : Side G (four y x w z) A := by
  have e : four x y z w = four y x w z := by ext;simp [four,or_left_comm,or_comm]
  rw [← e]
  exact h

theorem opposite_side (ia : i ∈ A) (xi : G x i = true)
    (small : (hood G x ∩ A).card ≤ 1) : G w i = true := by
  let r := ((q.rot s.m).rot s.m).rot s.m
  have t : Side G (four w x y z) A :=
    by rw [show four w x y z = four x y z w by ext;simp [four,or_left_comm,or_comm]];exact h
  obtain ⟨u,au,wu,xu⟩ := t.near s r
  have eq := card_le_one.mp small _ (mem_inter.mpr ⟨hood_mem.mpr xu,au⟩)
    _ (mem_inter.mpr ⟨hood_mem.mpr xi,ia⟩)
  exact eq ▸ wu

theorem not_both :
    (hood G x ∩ A).card ≤ 1 → (hood G y ∩ A).card ≤ 1 → False := by
  intro a b
  obtain ⟨i,ai,xi,yi⟩ := h.near s q
  obtain ⟨j,aj,yj,zj⟩ := near s (q.rot s.m) (q.rotate_set ▸ h)
  have eq := card_le_one.mp b _ (mem_inter.mpr ⟨hood_mem.mpr yj,aj⟩)
    _ (mem_inter.mpr ⟨hood_mem.mpr yi,ai⟩)
  exact no_hub s q xi yi (eq ▸ zj) (h.opposite_side s q ai xi a)

theorem pair_shift (small : (hood G x ∩ A).card ≤ 1) (dy : (hood G y).card = 5) :
    ∃ a b, a ∈ A ∧ b ∈ A ∧ Square G a b z w := by
  have c := count_y s q h
  obtain ⟨v,vB,yv⟩ := (h.complement s.m).touch s (q.ring s.m) (q.conn s.m)
      (by simp [four] : y ∈ four x y z w)
  have lp := card_pos.mpr ⟨v,mem_inter.mpr ⟨hood_mem.mpr yv,vB⟩⟩
  have cap : (hood G y ∩ A).card ≤ 2 := by omega
  obtain ⟨a,aa,xa,ya⟩ := h.near s q
  obtain ⟨b,ab,yb,zb⟩ := near s (q.rot s.m) (q.rotate_set ▸ h)
  have wa := h.opposite_side s q aa xa small
  have az : G a z = false := Bool.eq_false_iff.mpr fun p => no_hub s q xa ya (s.m.rev p) wa
  have ne : a ≠ b := fun e => Bool.false_ne_true (az.symm.trans (e.symm ▸ s.m.rev zb))
  have eq : hood G y ∩ A = {a,b} := by
    refine (eq_of_subset_of_card_le ?_ (cap.trans_eq (by simp [ne]))).symm
    exact insert_subset (mem_inter.mpr ⟨hood_mem.mpr ya,aa⟩)
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hood_mem.mpr yb,ab⟩))
  have yes : G a b = true := by
    by_contra no
    have sub : hood G y ∩ hood G a ⊆ {x} := by
      intro t ht
      obtain ⟨yt,at'⟩ := mem_inter.mp ht
      rw [mem_singleton]
      by_cases ts : t ∈ four x y z w
      · have a₁ := mem_inter.mpr ⟨yt,ts⟩
        rw [q.rotate_set,(q.rot s.m).inside s.m,mem_insert,mem_singleton] at a₁
        exact a₁.resolve_left (fun e => Bool.false_ne_true (az.symm.trans (e ▸ hood_mem.mp at')))
      have a₁ := mem_inter.mpr ⟨yt,h.contain s.m aa (hood_mem.mp at') ts⟩
      rw [eq,mem_insert,mem_singleton] at a₁
      exact (no ((a₁.resolve_left (s.m.distinct (hood_mem.mp at')).symm) ▸ hood_mem.mp at')).elim
    have a₁ := card_le_card sub
    rw [s.m.adj _ _ ya,card_singleton] at a₁
    omega
  have na : a ≠ z := fun e => h.away aa (by simp [four,e])
  have nb : b ≠ w := fun e => h.away ab (by simp [four,e])
  have r : Square G a y z w := ⟨s.m.rev ya,q.b,q.c,wa,az,q.bd,na,q.yw⟩
  have bw : G b w = false :=
    Bool.eq_false_iff.mpr fun e => no_hub s r yes yb zb (s.m.rev e)
  exact ⟨a,b,aa,ab,yes,s.m.rev zb,q.c,wa,az,bw,na,nb⟩

theorem ten_aux (small : (hood G x ∩ A).card ≤ 1) (dy : (hood G y).card = 5) :
    10 ≤ A.card := by
  obtain ⟨a,b,aa,ab,t⟩ := h.pair_shift s q small dy
  have sub : four a b z w ⊆ four x y z w ∪ A := by
    intro u hu
    simp only [four,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl <;> simp [four,aa,ab]
  have no : x ∉ four a b z w := by
    have xa : x ≠ a := fun e => h.away aa (by simp [four,e.symm])
    have xb : x ≠ b := fun e => h.away ab (by simp [four,e.symm])
    simp [four,xa,xb,q.xz,(s.m.distinct q.d).symm]
  obtain ⟨U,hu,ua⟩ := h.shrink s (q.ring s.m) (q.conn s.m) (t.ring s.m) sub
    (by simp [four]) no
  have cnt := hu.eight s t
  have sub' : insert a (insert b U) ⊆ A := insert_subset aa (insert_subset ab ua)
  have na : a ∉ U := fun ha => hu.away ha (by simp [four])
  have nb : b ∉ U := fun hb => hu.away hb (by simp [four])
  have n := card_le_card sub'
  rw [card_insert_of_notMem (by simp [na,s.m.distinct t.a]),card_insert_of_notMem nb] at n
  omega

theorem ten (dx : (hood G x).card = 5) (dy : (hood G y).card = 5) :
    10 ≤ A.card := by
  by_cases a : (hood G x ∩ A).card ≤ 1
  · exact h.ten_aux s q a dy
  by_cases b : (hood G y ∩ A).card ≤ 1
  · have rev : Square G y x w z :=
      ⟨s.m.rev q.a,s.m.rev q.d,s.m.rev q.c,s.m.rev q.b,q.bd,q.ac,q.yw,q.xz⟩
    exact ten_aux s rev (h.swap_side) b dx
  have t := h.count_x s q
  have u := h.count_y s q
  exact ((h.complement s.m).not_both s q (by omega) (by omega)).elim

end Side
end P24.Walk.Layers
