import P24.AngFields

/-! # A37: the tree of cuts reduces a case to its certificates -/

namespace P24.Ang
open P24 CaseGeometry Finset
open T24.Ang (Box Root Tree)
noncomputable section

/-- soundness of one certificate -/
def LeafSound : Prop := ∀ (R : Root) (E LO HI P B : ℕ) (rs : List ℕ), T24.Ang.leafOK R LO HI P B rs = true → fitB B = true → fixOK R = true → T24.Ang.edgesOK E = true →
  T24.Ang.facesOK R.F E R.A = true → edgOK R.A E = true → ∀ Y, Low Y → ∀ A : Faceted Y, ∀ σ : Equiv.Perm Label, Num A R.A σ →
  Rge E (fun i => Y (σ i)) LO HI → (∀ p ∈ R.hi10, 0.10 ≤ pr (fun i => Y (σ i)) p) → (∀ p ∈ R.lo10, pr (fun i => Y (σ i)) p ≤ 0.10) →
  ((marks R.F = [] ∧ R.fix = 0) ∨ ((marks R.F).map (ang fun i => Y (σ i))).sum ≤ 2 * Real.pi - 2.68) → False

theorem last_spec (LO e : ℕ) : ∀ (l : List ℕ) (b : Bool), (List.rec (motive := fun _ => Bool → Bool) (fun b => b)
    (fun x _ ih b => T24.Ang.ifz (Nat.add (Nat.sub x e) (Nat.sub e x)) (ih true) (T24.Ang.both (Nat.ble 9 (T24.Ang.rng LO x)) (ih b))) l : Bool → Bool) b = true →
    ∀ x ∈ l, x = e ∨ 9 ≤ rg LO x := by
  intro l
  induction l with
  | nil => intro b _ x hx; exact absurd hx (by simp)
  | cons y l ih =>
    intro b h
    have h : T24.Ang.ifz (Nat.add (Nat.sub y e) (Nat.sub e y)) ((List.rec (motive := fun _ => Bool → Bool) (fun b => b)
      (fun x _ ih b => T24.Ang.ifz (Nat.add (Nat.sub x e) (Nat.sub e x)) (ih true) (T24.Ang.both (Nat.ble 9 (T24.Ang.rng LO x)) (ih b))) l : Bool → Bool) true)
      (T24.Ang.both (Nat.ble 9 (T24.Ang.rng LO y)) ((List.rec (motive := fun _ => Bool → Bool) (fun b => b)
      (fun x _ ih b => T24.Ang.ifz (Nat.add (Nat.sub x e) (Nat.sub e x)) (ih true) (T24.Ang.both (Nat.ble 9 (T24.Ang.rng LO x)) (ih b))) l : Bool → Bool) b)) = true := h
    rw [ifz_eq] at h
    intro x hx
    split_ifs at h with hy
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact .inl hy
      · exact ih true h x hx
    · rw [both_iff, rng_rg] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr (ble_iff.mp h.1)
      · exact ih b h.2 x hx

/-- one step of `raiseExt` -/
def rStep (F e f : ℕ) (ih : ℕ → ℕ) (L : ℕ) : ℕ :=
  T24.Ang.ifz (Nat.add (Nat.sub (fe F f 0) e) (Nat.sub e (fe F f 0))) (ih (T24.Ang.raise (T24.Ang.raise L (fe F f 1) 8) (fe F f 2) 8))
    (T24.Ang.ifz (Nat.add (Nat.sub (fe F f 1) e) (Nat.sub e (fe F f 1))) (ih (T24.Ang.raise (T24.Ang.raise L (fe F f 0) 8) (fe F f 2) 8))
      (T24.Ang.ifz (Nat.add (Nat.sub (fe F f 2) e) (Nat.sub e (fe F f 2))) (ih (T24.Ang.raise (T24.Ang.raise L (fe F f 0) 8) (fe F f 1) 8)) (ih L)))
def rExt (F e n : ℕ) : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (fun L => L) (rStep F e) n
theorem rStep_eq (F e : ℕ) : (fun (f : ℕ) (ih : ℕ → ℕ) (L : ℕ) => (fun g => (fun a b c =>
      T24.Ang.ifz (Nat.add (Nat.sub a e) (Nat.sub e a)) (ih (T24.Ang.raise (T24.Ang.raise L b 8) c 8))
      (T24.Ang.ifz (Nat.add (Nat.sub b e) (Nat.sub e b)) (ih (T24.Ang.raise (T24.Ang.raise L a 8) c 8))
      (T24.Ang.ifz (Nat.add (Nat.sub c e) (Nat.sub e c)) (ih (T24.Ang.raise (T24.Ang.raise L a 8) b 8)) (ih L))))
    (T24.Ang.bits g 15 7) (T24.Ang.bits g 22 7) (T24.Ang.bits g 29 7)) (T24.Ang.bits F (Nat.mul 40 f) 40)) = rStep F e := by
  funext f ih L
  have a0 : T24.Ang.bits (T24.Ang.bits F (Nat.mul 40 f) 40) 15 7 = fe F f 0 := rfl
  have a1 : T24.Ang.bits (T24.Ang.bits F (Nat.mul 40 f) 40) 22 7 = fe F f 1 := rfl
  have a2 : T24.Ang.bits (T24.Ang.bits F (Nat.mul 40 f) 40) 29 7 = fe F f 2 := rfl
  beta_reduce
  rw [a0, a1, a2]
  unfold rStep
  with_reducible rfl
theorem rExt_eq (F e LO : ℕ) : T24.Ang.raiseExt F e LO = rExt F e 44 LO := by
  unfold T24.Ang.raiseExt rExt
  rw [rStep_eq]
/-- the four other sides of the two faces of a weak edge -/
theorem raiseExt_rge {F E LO HI e : ℕ} {Z : Config} (r : Rge E Z LO HI)
    (hf : ∀ f < 44, ∀ i < 3, ∀ j < 3, i ≠ j → fe F f i = e → 0.54 ≤ ed E Z (fe F f j)) :
    Rge E Z (T24.Ang.raiseExt F e LO) HI := by
  have r1 {L k : ℕ} (h : Rge E Z L HI) (hk : 0.54 ≤ ed E Z k) : Rge E Z (T24.Ang.raise L k 8) HI :=
    h.raise (by norm_num) (by rw [node_8]; exact fun _ => hk)
  have key : ∀ n ≤ 44, ∀ L, Rge E Z L HI → Rge E Z (rExt F e n L) HI := by
    intro n
    induction n with
    | zero => intro _ L h; exact h
    | succ n ih =>
      intro hn L h
      have ih := ih (by omega)
      have g := hf n (by omega)
      show Rge E Z (rStep F e n (rExt F e n) L) HI
      unfold rStep
      rw [ifz_eq, ifz_eq, ifz_eq]
      split_ifs with a b c
      · exact ih _ (r1 (r1 h (g 0 (by omega) 1 (by omega) (by omega) a)) (g 0 (by omega) 2 (by omega) (by omega) a))
      · exact ih _ (r1 (r1 h (g 1 (by omega) 0 (by omega) (by omega) b)) (g 1 (by omega) 2 (by omega) (by omega) b))
      · exact ih _ (r1 (r1 h (g 2 (by omega) 0 (by omega) (by omega) c)) (g 2 (by omega) 1 (by omega) (by omega) c))
      · exact ih _ h
  rw [rExt_eq]
  exact key 44 le_rfl LO r

/-- the vertices and edges of a face -/
theorem FaceOK.ends {F E f : ℕ} (h : FaceOK F E f) : (ea E (fe F f 0) = fv F f 1 ∧ eb E (fe F f 0) = fv F f 2) ∧
    (ea E (fe F f 1) = fv F f 0 ∧ eb E (fe F f 1) = fv F f 2) ∧ (ea E (fe F f 2) = fv F f 0 ∧ eb E (fe F f 2) = fv F f 1) := by
  have a := h.e0; have b := h.e1; have c := h.e2
  rw [ebits] at a b c
  have l (i : ℕ) : fv F f i < 32 := bits_lt _ _ 5
  have := l 0; have := l 1; have := l 2
  have := eb_lt E (fe F f 0); have := eb_lt E (fe F f 1); have := eb_lt E (fe F f 2)
  omega
theorem FaceOK.lt {F E f : ℕ} (h : FaceOK F E f) (hE : E < 2 ^ 660) {i : ℕ} (hi : i < 3) : fe F f i < 66 := by
  by_contra hcon
  have t := bits_top hE (not_lt.mp hcon)
  have h1 := h.v01; have h2 := h.v12
  interval_cases i
  · have := h.e0; omega
  · have := h.e1; omega
  · have := h.e2; omega

section
variable {Y : Config} {A : Faceted Y} {M E F : ℕ} {σ : Equiv.Perm Label}
/-- the three pairs of a face are adjacent -/
theorem face_adj (hE : edgOK M E = true) (top : E < 2 ^ 660) {f : ℕ} (h : FaceOK F E f) : fv F f 2 < 24 ∧
    tabOf M (vx (fv F f 0)) (vx (fv F f 1)) = true ∧ tabOf M (vx (fv F f 0)) (vx (fv F f 2)) = true ∧ tabOf M (vx (fv F f 1)) (vx (fv F f 2)) = true := by
  obtain ⟨hlt, hM⟩ := edg_spec hE
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := h.ends
  have l0 := hlt _ (h.lt top (by omega : 0 < 3))
  have l2 := hlt _ (h.lt top (by omega : 2 < 3))
  have v (i : ℕ) (hi : i < 24) : (vx i).val = i := vx_val hi
  refine ⟨by omega, (hM _ _).mpr ⟨_, h.lt top (by omega : 2 < 3), .inl ⟨?_, ?_⟩⟩, (hM _ _).mpr ⟨_, h.lt top (by omega : 1 < 3), .inl ⟨?_, ?_⟩⟩,
    (hM _ _).mpr ⟨_, h.lt top (by omega : 0 < 3), .inl ⟨?_, ?_⟩⟩⟩ <;> rw [vx_val (by omega)] <;> assumption

/-- if one side of a face is weak, the two others are strong -/
theorem face_weak (h16 : S16) (h17 : S17) (hY : Low Y) (hE : edgOK M E = true) (top : E < 2 ^ 660) (hσ : Num A M σ) {f : ℕ} (h : FaceOK F E f)
    {i j : ℕ} (hi : i < 3) (hj : j < 3) (hij : i ≠ j) (hw : ed E (fun i => Y (σ i)) (fe F f i) < 0.54) : 0.54 ≤ ed E (fun i => Y (σ i)) (fe F f j) := by
  obtain ⟨-, t01, t02, t12⟩ := face_adj hE top h
  obtain ⟨⟨a0, b0⟩, ⟨a1, b1⟩, a2, b2⟩ := h.ends
  have sy (i j : Label) (h : tabOf M i j = true) : tabOf M j i = true := by
    rw [← hσ] at h ⊢; exact (A.mask_sym _ _).trans h
  have t10 := sy _ _ t01; have t20 := sy _ _ t02; have t21 := sy _ _ t12
  have p0 : ed E (fun i => Y (σ i)) (fe F f 0) = prod Y (σ (vx (fv F f 1))) (σ (vx (fv F f 2))) := by unfold ed; rw [a0, b0]; rfl
  have p1 : ed E (fun i => Y (σ i)) (fe F f 1) = prod Y (σ (vx (fv F f 0))) (σ (vx (fv F f 2))) := by unfold ed; rw [a1, b1]; rfl
  have p2 : ed E (fun i => Y (σ i)) (fe F f 2) = prod Y (σ (vx (fv F f 0))) (σ (vx (fv F f 1))) := by unfold ed; rw [a2, b2]; rfl
  have w {p x y : Label} := @weak_pair Y A M σ h16 h17 hY hσ p x y
  have c (i j : Label) := prod_comm Y i j
  interval_cases i <;> interval_cases j <;> first | exact absurd rfl hij | skip
  · rw [p0, c] at hw; rw [p1, c]; exact w t21 t20 t10 hw
  · rw [p0] at hw; rw [p2, c]; exact w t12 t10 t20 hw
  · rw [p1, c] at hw; rw [p0, c]; exact w t20 t21 t01 hw
  · rw [p1] at hw; rw [p2]; exact w t02 t01 t21 hw
  · rw [p2, c] at hw; rw [p0]; exact w t10 t12 t02 hw
  · rw [p2] at hw; rw [p1]; exact w t01 t02 t12 hw
end

/-- **A37** from the soundness of one certificate -/
theorem tree (leaf : LeafSound) (h16 : S16) (h17 : S17) : AngSound := by
  rintro b ⟨t, ht, hfit⟩ hfix hE Y hY A σ hσ box
  unfold T24.Ang.rootOK at ht
  obtain ⟨⟨he, hf⟩, hg⟩ := (both_iff.trans (and_congr_left' both_iff)).mp ht
  have top := edges_top he
  obtain ⟨fo, -⟩ := faces_spec hf
  have unit (i : Label) : prod Y i i = 1 := by
    show inner ℝ (Y i) (Y i) = 1
    rw [real_inner_self_eq_norm_sq, hY.1.2 i]; norm_num
  have key : ∀ (t : Tree), fit t = true → ∀ (LO HI : ℕ), T24.Ang.go b.R t LO HI = true → ¬Rge b.E (fun i => Y (σ i)) LO HI := by
    intro t
    induction t with
    | leaf P B rs => intro ft LO HI h r; exact leaf b.R b.E LO HI P B rs h ft hfix he hf hE Y hY A σ hσ r box.hi box.lo box.corner
    | cut e c l r il ir =>
      intro ft LO HI h rr
      obtain ⟨f1, f2⟩ := both_iff.mp ft
      obtain ⟨h1, h2⟩ := both_iff.mp h
      by_cases hc : e < 66 ∧ c < rg HI e ∧ (node c < ed b.E (fun i => Y (σ i)) e ∨ c = 7 ∧ node c ≤ ed b.E (fun i => Y (σ i)) e)
      · refine ir f2 _ _ h2 (rr.raise ?_ fun _ => hc.2.2.elim le_of_lt fun h => h.2)
        have := (rr.grid e hc.1).2; omega
      · refine il f1 _ _ h1 (rr.lower fun a b => ?_)
        have k1 := not_lt.mp fun d => hc ⟨a, b, .inl d⟩
        refine ⟨k1, fun c7 => ?_⟩
        rcases c7.eq_or_lt with c7|c7
        · have := not_le.mp fun d => hc ⟨a, b, .inr ⟨c7, d⟩⟩
          rwa [c7, node_7] at this
        · have k2 := node_mono (show c ≤ 6 by omega) (by norm_num)
          have k3 : node 6 < 0.54 := by unfold node grid; norm_num
          linarith
    | cutw e l r il ir =>
      intro ft LO HI h rr
      obtain ⟨f1, f2⟩ := both_iff.mp ft
      obtain ⟨h1, h2⟩ := both_iff.mp h
      by_cases hc : e < 66 ∧ 0.54 ≤ ed b.E (fun i => Y (σ i)) e
      · exact ir f2 _ _ h2 (rr.raise (by norm_num) fun _ => by rw [node_8]; exact hc.2)
      · refine il f1 _ _ h1 ((raiseExt_rge rr fun f hf i hi j hj hij hfe => ?_).lower fun a _ => ?_)
        · have l := (fo f hf).lt top hi
          refine face_weak h16 h17 hY hE top hσ (fo f hf) hi hj hij ?_
          rw [hfe] at l ⊢; exact not_le.mp fun d => hc ⟨l, d⟩
        · have := not_le.mp fun d => hc ⟨a, d⟩
          rw [node_7]; exact ⟨this.le, fun _ => this⟩
    | last e t ih =>
      intro ft LO HI h rr
      obtain ⟨h1, h2⟩ := both_iff.mp h
      have sp := last_spec LO e b.R.ex false h1
      rcases box.ex with h3 | ⟨g, h3, h4⟩
      · unfold T24.Ang.lastOK at h1; rw [h3] at h1; exact Bool.false_ne_true h1
      · rcases sp g h3 with rfl | h5
        · exact ih ft _ _ h2 (rr.lower fun _ _ => ⟨by rw [node_9]; exact h4.le, fun h => absurd h (by norm_num)⟩)
        · by_cases hg : g < 66
          · have h6 := node_mono h5 (rr.grid g hg).1
            rw [node_9] at h6
            linarith [(rr.edge g hg).1]
          · have h7 := bits_top top (not_lt.mp hg)
            rw [ebits] at h7
            have a0 : ea b.E g = 0 := by omega
            have b0 : eb b.E g = 0 := by omega
            have : ed b.E (fun i => Y (σ i)) g = 1 := by unfold ed; rw [a0, b0]; exact unit _
            rw [this] at h4; norm_num at h4
  exact key t hfit b.LO b.HI hg ⟨box.grid, box.edge, box.strict⟩
end
end P24.Ang
