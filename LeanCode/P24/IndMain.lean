import P24.IndCert
import P24.WalkReg

/-! # A35: the individual certificates exclude the listed graphs outside `angular` -/
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option exponentiation.threshold 30000
namespace P24.Ind
open Finset P24.Walk T24.Rows Hull24 CaseGeometry
open T24.Ind (NG NS sel adj common wide packA pack fin32 marks)

set_option maxHeartbeats 1000000 in
/-- **The hypotheses of `RealCert` for one graph of a block** -/
theorem cert (fin : FinCert) {P : List Piece} (T : Tab P) {V : ℕ → ℕ → List (Label → ℤ)} (hV : ∀ l < 6, ∀ D, Short (V l D))
    {G : ℕ → ℕ → ℕ} (hG : ∀ l < 6, ∀ D, G l D = L 36 576 (ent (V l D))) {As Ds skip : List ℕ} (hl : As.length ≤ 32) (h768 : ∀ A ∈ As, A < 2^768)
    (h : Test P (fun l => pack (G l) Ds) ((common (wide (packA As)) >>> 15) &&& NS) ((common (wide (packA As)) >>> 16) &&& NS) (sel (adj 32 (wide (packA As)))) skip)
    {g : ℕ} (hg : g < 32) (hD : g < Ds.length) (hs : g ∉ skip) (nd : skip.Nodup) {M : AdjTable} (hA : As.getD g 0 = word M)
    (sy : ∀ i j, M i j = M j i) (lp : ∀ i, M i i = false) (hd : ∀ i, deg M i ≤ 7) (sd : ∑ i, deg M i = 132) :
    ∃ w : Label → Label → ℤ, (∀ i j, i < j → ∀ p ∈ P, inh (1 - (d0 M i j ||| d1 M i j)) (d0 M i j) (d1 M i j) (xE M i j) p.g = 0 → ∀ h < 7,
        w i j ≤ ((nth 0 p.c h : ℕ) : ℤ) + xE M i j * fr h p.a p.b + ∑ l ∈ range 6, GS (V l (Ds.getD g 0)) i j * qr (l+1) h p.a p.b) ∧
      15716653116794966 + 16777222 * ∑ l ∈ range 6, ∑ i : Label, GS (V l (Ds.getD g 0)) i i ≤ ∑ i : Label, ∑ j : Label, (if i < j then w i j else 0) := by
  have hf : ∀ r < 768, rws As r < 2^32 := fun r _ => row_lt _ _
  rw [wide_rows hl h768] at h
  obtain ⟨m, H, F⟩ := block fin T hV hG hf h hg hs nd
  -- one slot
  have slot (t) (ht : t < 288) (mt : mk t = 1) : xe (rws As) (288*g+t) = xE M (vx (ps t % 24)) (vx (ps t / 24)) ∧
      b0e (rws As) (288*g+t) = d0 M (vx (ps t / 24)) (vx (ps t % 24)) ∧ b1e (rws As) (288*g+t) = d1 M (vx (ps t / 24)) (vx (ps t % 24)) := by
    obtain ⟨-, -, -, h2, -, -, -⟩ := slot_facts t ht
    have q1 : (288*g+t)/288 = g := by omega
    have q2 : (288*g+t)%288 = t := by omega
    have q3 : (576*g+ps t)/576 = g := by omega
    have q4 : (576*g+ps t)%576 = ps t := by omega
    have c : ce (rws As) (288*g+t) = TT (rws As) (24*g + ps t/24) (24*g + ps t%24) := by
      unfold ce; rw [q1, q2, q3, q4, mt, one_mul]
    have d := TT_d hA hd (i := ps t/24) (j := ps t%24) (by omega) (Nat.mod_lt _ (by norm_num))
    refine ⟨?_, ?_, ?_⟩
    · unfold xe; rw [q1, q2, mt, one_mul]; exact ae_xE hA hd h2
    · unfold b0e; rw [c]; exact d.1
    · unfold b1e; rw [c]; exact d.2
  let v : ℕ → ℤ := fun t => (m (288*g+t) : ℤ) - 2^56 - 6 * 2^52 - 2^50 * xe (rws As) (288*g+t) - 2^25 * ∑ l ∈ range 6, ((ye (V l) Ds (288*g+t) : ℤ) - 2^27)
  -- the slot of a pair
  have pair (i j : Label) (ij : i < j) : so i j < 288 ∧ mk (so i j) = 1 ∧ xe (rws As) (288*g+so i j) = xE M i j ∧ b0e (rws As) (288*g+so i j) = d0 M i j ∧
      b1e (rws As) (288*g+so i j) = d1 M i j ∧ ∀ l < 6, (ye (V l) Ds (288*g+so i j) : ℤ) - 2^27 = GS (V l (Ds.getD g 0)) i j := by
    obtain ⟨f1, f2, f3, -⟩ := so_facts i i.2 j j.2 ij
    obtain ⟨s1, s2, s3⟩ := slot _ f1 f2
    have s4 (l) (hl : l < 6) := ye_int (hV l hl) hD f1 f2
    refine ⟨f1, f2, ?_⟩
    have hi := i.isLt; have hj := j.isLt
    rcases f3 with e | e
    · have a : vx (ps (so i j) / 24) = i := by rw [e, show (24*(i:ℕ)+j)/24 = i by omega, vx_val]
      have b : vx (ps (so i j) % 24) = j := by rw [e, show (24*(i:ℕ)+j)%24 = j by omega, vx_val]
      rw [a, b] at s1 s2 s3
      exact ⟨s1.trans (xE_comm sy _ _), s2, s3, fun l hl => by rw [s4 l hl, a, b]⟩
    · have a : vx (ps (so i j) / 24) = j := by rw [e, show (24*(j:ℕ)+i)/24 = j by omega, vx_val]
      have b : vx (ps (so i j) % 24) = i := by rw [e, show (24*(j:ℕ)+i)%24 = i by omega, vx_val]
      rw [a, b] at s1 s2 s3
      exact ⟨s1, s2.trans (d0_comm _ _ _), s3.trans (d1_comm _ _ _), fun l hl => by rw [s4 l hl, a, b, GS_comm]⟩
  refine ⟨fun i j => v (so i j), fun i j ij p hp hi h hh => ?_, ?_⟩
  · obtain ⟨f1, f2, s1, s2, s3, s4⟩ := pair i j ij
    have := H (288*g+so i j) (by omega) p hp (by rw [s1, s2, s3]; exact hi) h hh
    refine this.trans (le_of_eq ?_)
    have z : ∑ l ∈ range 6, ((ye (V l) Ds (288*g+so i j) : ℤ) - 2^27) * qr (l+1) h p.a p.b = ∑ l ∈ range 6, GS (V l (Ds.getD g 0)) i j * qr (l+1) h p.a p.b :=
      sum_congr rfl fun l hl => by rw [s4 l (mem_range.mp hl)]
    rw [s1, z]
  · show _ ≤ ∑ i : Label, ∑ j : Label, (if i < j then v (so i j) else 0)
    rw [← slot_sum v]
    -- edges
    have E : ∑ t ∈ range 288, (mk t : ℤ) * (xe (rws As) (288*g+t) : ℤ) = 66 := by
      rw [slot_sum fun t => (xe (rws As) (288*g+t) : ℤ)]
      have e := edges sy lp sd
      have e' : ((∑ i : Label, ∑ j : Label, (if i < j then xE M i j else 0) : ℕ) : ℤ) = 66 := by rw [e]; norm_num
      refine Eq.trans ?_ e'; push_cast
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs with ij
      · rw [(pair i j ij).2.2.1]
      · rfl
    -- diagonals
    have D : ((∑ i ∈ range 24, ∑ l ∈ range 6, pe (V l) Ds (576*g + 25*i) : ℕ) : ℤ) = 144 * 2^27 + ∑ l ∈ range 6, ∑ i : Label, GS (V l (Ds.getD g 0)) i i := by
      push_cast
      rw [sum_comm]
      have (l) (hl : l ∈ range 6) : ∑ i ∈ range 24, (pe (V l) Ds (576*g+25*i) : ℤ) = 24 * 2^27 + ∑ i : Label, GS (V l (Ds.getD g 0)) i i := by
        rw [sum_congr rfl fun i hi => pe_diag (hV l (mem_range.mp hl)) hD (mem_range.mp hi), sum_add_distrib, sum_const, card_range,
          Finset.sum_range (fun i => GS (V l (Ds.getD g 0)) (vx i) (vx i))]
        simp only [vx_val]; norm_num
      rw [sum_congr rfl this, sum_add_distrib, sum_const, card_range]; norm_num
    have K : ∑ t ∈ range 288, (mk t : ℤ) = 276 := by exact_mod_cast mk_sum
    -- the slots without a pair are empty
    have yz (l t) (ht : t < 288) : (mk t : ℤ) * (ye (V l) Ds (288*g+t) : ℤ) = ye (V l) Ds (288*g+t) := by
      have : mk t * ye (V l) Ds (288*g+t) = ye (V l) Ds (288*g+t) := by
        unfold ye
        rw [show (288*g+t)%288 = t by omega]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (slot_facts t ht).2.2.1 with e | e <;> rw [e] <;> simp
      exact_mod_cast this
    have S : ∑ t ∈ range 288, (mk t : ℤ) * v t = ∑ t ∈ range 288, (mk t : ℤ) * (m (288*g+t) : ℤ) - 276 * 2^56 - 66 * 2^50 - 2^25 * ∑ t ∈ range 288, ∑ l ∈ range 6, (ye (V l) Ds (288*g+t) : ℤ) := by
      have (t) (ht : t ∈ range 288) : (mk t : ℤ) * v t = (mk t : ℤ) * (m (288*g+t) : ℤ) - (mk t : ℤ) * 2^56 - 2^50 * ((mk t : ℤ) * (xe (rws As) (288*g+t) : ℤ)) - 2^25 * ∑ l ∈ range 6, (ye (V l) Ds (288*g+t) : ℤ) := by
        have a : ∑ l ∈ range 6, (ye (V l) Ds (288*g+t) : ℤ) = (mk t : ℤ) * ∑ l ∈ range 6, (ye (V l) Ds (288*g+t) : ℤ) := by
          rw [mul_sum]; exact sum_congr rfl fun l _ => (yz l t (mem_range.mp ht)).symm
        have b : ∑ l ∈ range 6, ((ye (V l) Ds (288*g+t) : ℤ) - 2^27) = ∑ l ∈ range 6, (ye (V l) Ds (288*g+t) : ℤ) - 6 * 2^27 := by
          rw [sum_sub_distrib, sum_const, card_range]; norm_num
        show (mk t : ℤ) * ((m (288*g+t) : ℤ) - 2^56 - 6 * 2^52 - 2^50 * xe (rws As) (288*g+t) - 2^25 * ∑ l ∈ range 6, ((ye (V l) Ds (288*g+t) : ℤ) - 2^27)) = _
        rw [b]
        generalize ∑ l ∈ range 6, (ye (V l) Ds (288*g+t) : ℤ) = y at *
        rw [show (2:ℤ)^25 * y = 2^25 * ((mk t : ℤ) * y) by rw [← a]]
        ring
      rw [sum_congr rfl this, sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, K, ← mul_sum, E, ← mul_sum]; ring
    have F' : ((2^70 + 352019315328208447574 + 16777222 * ∑ i ∈ range 24, ∑ l ∈ range 6, pe (V l) Ds (576*g + 25*i) + 2^25 * ∑ t ∈ range 288, ∑ l ∈ range 6, ye (V l) Ds (288*g + t) : ℕ) : ℤ) ≤
        ((∑ t ∈ range 288, mk t * m (288*g + t) + 288 * 2^60 + 1180915880006546096128 : ℕ) : ℤ) := by exact_mod_cast F
    rw [S]
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, D] at F'
    push_cast at F'
    linarith

theorem test1 {As Ds skip : List ℕ} (h : T24.Ind.pass1 As Ds skip = true) :
    Test pieces1 (fun l => pack (G1 l) Ds) ((common (wide (packA As)) >>> 15) &&& NS) ((common (wide (packA As)) >>> 16) &&& NS) (sel (adj 32 (wide (packA As)))) skip := by
  unfold T24.Ind.pass1 at h
  have h := Nat.eq_of_beq_eq_true h
  rw [mins1_eq] at h
  exact h
theorem test2 {As Ds skip : List ℕ} (h : T24.Ind.pass2 As Ds skip = true) :
    Test pieces2 (fun l => pack (G2 l) Ds) ((common (wide (packA As)) >>> 15) &&& NS) ((common (wide (packA As)) >>> 16) &&& NS) (sel (adj 32 (wide (packA As)))) skip := by
  unfold T24.Ind.pass2 at h
  have h := Nat.eq_of_beq_eq_true h
  rw [mins2_eq] at h
  exact h

/-- **A35** from the certificates, the final comparison and the real side -/
theorem s35_of (data : DataCert) (fin : FinCert) (real : RealCert) (h22 : S22) : S35 := by
  intro Y low A i hi ha same
  obtain ⟨M, sy, lp, k1, k2⟩ := key_graph i
  obtain ⟨σ, hσ⟩ := same
  rw [k2] at hσ
  have adm := h22 Y low A
  have dr := deg_rel hσ
  have hd (x : Label) : deg M x ≤ 7 := by have := dr (σ.symm x); rw [Equiv.apply_symm_apply] at this; rw [← this]; exact adm.high _
  have sd : ∑ x, deg M x = 132 := by rw [← adm.sum, ← Equiv.sum_comp σ]; exact sum_congr rfl fun x _ => (dr x).symm
  obtain ⟨As, Ds, skip, k, hp, hk, hD, hs, nd, hl, h768, hA⟩ := data i hi ha
  rw [k1] at hA
  rcases hp with hp | hp
  · obtain ⟨w, H, F⟩ := cert fin tab1 (V := V1) (fun l hl D => short1 D l hl) (G := G1) (fun l hl D => G1_lanes D l hl) hl h768 (test1 hp) hk hD hs nd hA sy lp hd sd
    exact real pieces1 tab1 (fun l => V1 l (Ds.getD k 0)) M w H F Y low A ⟨σ, hσ⟩
  · obtain ⟨w, H, F⟩ := cert fin tab2 (V := V2) (fun l hl D => short2 D l hl) (G := G2) (fun l hl D => G2_lanes D l hl) hl h768 (test2 hp) hk hD hs nd hA sy lp hd sd
    exact real pieces2 tab2 (fun l => V2 l (Ds.getD k 0)) M w H F Y low A ⟨σ, hσ⟩
end P24.Ind
