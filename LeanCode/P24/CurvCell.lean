import P24.CurvOwn
import P24.CurvBd
import P24.CurvDer2

/-! # The bounds of the second derivatives on a cell -/
namespace P24.Curv
open Set P24.CaseGeometry
open T24.Curv.Sup (dx dy dz N2 DS SS Q3 F4 G4 H4 N5 U5 V5)
open T24.Curv (Iv)

def DLl : List (List (List ℤ)) := [[[1,0,-1],[0,0,0],[-1,0,0]],[[0,0,0],[0,2,0],[0,0,0]],[[-1,0,0],[0,0,0],[0,0,0]]]
def AXl : List (List (List ℤ)) := [[[0,0,0],[0,1,0],[0,0,0]],[[-1,0,0],[0,0,0],[0,0,0]],[[0,0,0],[0,0,0],[0,0,0]]]
theorem s_DL : (chk4 (DLl.map (T24.Curv.Sup.m2 (-100))) (-10) && chk4 (dx DLl) 0 && chk4 (dy DLl) 0 && chk4 (dz DLl) 0) = true := by decide +kernel
theorem s_AX : (chk4 (neg3 (dx AXl)) 0 && chk4 (neg3 (dy AXl)) 0 && chk4 (neg3 (dz AXl)) 0) = true := by decide +kernel
theorem eDL (x y z : ℝ) : e3 DLl x y z = Dl x y z := by
  simp only [e3, e2, e1, pe, List.map_cons, List.map_nil, DLl, Dl]; push_cast; ring
theorem eAX (x y z : ℝ) : e3 AXl x y z = y*z - x := by
  simp only [e3, e2, e1, pe, List.map_cons, List.map_nil, AXl]; push_cast; ring
theorem Dl_pos {x y z : ℝ} (d : D4 x y z) : 0 < Dl x y z := by
  have h := s_DL; simp only [Bool.and_eq_true] at h
  have := chk4_sound h.1.1.1 d
  have e : e3 (DLl.map (T24.Curv.Sup.m2 (-100))) x y z = -100 * Dl x y z := by
    rw [← eDL]; unfold e3; rw [← pe_mul, List.map_map, List.map_map]; congr 1; apply List.map_congr_left; intro r _; simp [e2_m2]
  rw [e] at this; push_cast at this; linarith
theorem D4.abs {x y z : ℝ} (d : D4 x y z) : (0 < x ∧ x < 1) ∧ (0 < y ∧ y < 1) ∧ (0 < z ∧ z < 1) := by
  rcases d with ⟨h1, h2, h3⟩|⟨h1, h2, h3⟩|⟨h1, h2, h3⟩|⟨h1, h2, h3⟩ <;>
  · have := h1.1; have := h1.2; have := h2.1; have := h2.2; have := h3.1; have := h3.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

theorem Bd.congr {F G : ℝ → ℝ → ℝ → ℝ} {a b C : Fin 3 → ℝ} (h : Bd F a b C) (e : ∀ x y z, G x y z = F x y z) : Bd G a b C := by
  have : G = F := by funext x y z; exact e x y z
  rwa [this]
theorem Bd.abs {F : ℝ → ℝ → ℝ → ℝ} {a b C : Fin 3 → ℝ} (h : Bd F a b C) (g : Bd (fun x y z => -F x y z) a b C) (k : ℝ) : Bd (fun x y z => k * F x y z) a b (fun j => |k| * C j) := by
  rcases le_total 0 k with q|q
  · rw [abs_of_nonneg q]; exact h.smul q
  · rw [abs_of_nonpos q]; exact (g.smul (neg_nonneg.mpr q)).congr fun x y z => by ring

section
variable {a b : Fin 3 → ℝ} (d : InD a b)
include d
theorem bDL : Bd Dl a b ![0,0,0] := by
  have h := s_DL; simp only [Bool.and_eq_true] at h
  exact (Bd.poly (p := DLl) d (fun x y z q => (chk4_sound h.1.1.2 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.1.2 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.2 q).trans (by norm_num))).congr
    fun x y z => (eDL x y z).symm
theorem bAX : Bd (fun x y z => -(y*z - x)) a b ![0,0,0] := by
  have h := s_AX; simp only [Bool.and_eq_true] at h
  exact (Bd.poly_neg (p := AXl) d (fun x y z q => (chk4_sound h.1.1 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.1.2 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.2 q).trans (by norm_num))).congr
    fun x y z => by rw [eAX]
theorem bN2 : Bd (fun x y z => -pN2 x y z) a b ![5,5,5] := by
  have h := s_N2; simp only [Bool.and_eq_true] at h
  exact (Bd.poly_neg (p := N2) d (fun x y z q => (chk4_sound h.1.1 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.1.2 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.2 q).trans (by norm_num))).congr
    fun x y z => by rw [eN2]
theorem bDS : Bd (fun x y z => Dl x y z * (1 - y^2)^2) a b ![0,18/5,0] := by
  have h := s_DS; simp only [Bool.and_eq_true] at h
  exact (Bd.poly (p := DS) d (fun x y z q => (chk4_sound h.1.1 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.1.2 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.2 q).trans (by norm_num))).congr
    fun x y z => (eDS x y z).symm
theorem bSS : Bd (fun _ y _ => -(1 - y^2)^2) a b ![0,2,0] := by
  have hy (y : ℝ) : HasDerivAt (fun t : ℝ => -(1 - t^2)^2) (4*y*(1 - y^2)) y := by
    have sq2 : HasDerivAt (fun s : ℝ => s^2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    exact ((sq2.const_sub 1).fun_pow 2).neg.congr_deriv (by push_cast; ring)
  have hy2 (y : ℝ) : HasDerivAt (fun y : ℝ => 4*y*(1 - y^2)) (4 - 12*y^2) y := by
    have sq2 : HasDerivAt (fun s : ℝ => s^2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    exact (((hasDerivAt_id y).const_mul 4).fun_mul (sq2.const_sub 1)).congr_deriv (by simp only [id]; ring)
  refine ⟨⟨fun _ _ _ => 0, fun _ _ _ => 0, fun x _ y _ z _ => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, le_rfl⟩⟩, ⟨fun _ y _ => 4*y*(1 - y^2), fun _ y _ => 4 - 12*y^2, fun x h1 y h2 z h3 => ⟨hy y, hy2 y, ?_⟩⟩,
    ⟨fun _ _ _ => 0, fun _ _ _ => 0, fun x _ y _ z _ => ⟨hasDerivAt_const _ _, hasDerivAt_const _ _, le_rfl⟩⟩⟩
  have : 41/100 ≤ y := by
    rcases d x h1 y h2 z h3 with ⟨_, h, _⟩|⟨_, h, _⟩|⟨_, h, _⟩|⟨_, h, _⟩ <;> have := h.1 <;> linarith
  show 4 - 12*y^2 ≤ 2
  nlinarith
theorem bQ3 : Bd pQ3 a b ![9,9,9] := by
  have h := s_Q3; simp only [Bool.and_eq_true] at h
  exact (Bd.poly (p := Q3) d (fun x y z q => (chk4_sound h.1.1 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.1.2 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.2 q).trans (by norm_num))).congr
    fun x y z => (eQ3 x y z).symm
theorem bF4 : Bd pF4 a b ![2,2,2] ∧ Bd (fun x y z => -pF4 x y z) a b ![2,2,2] := by
  have h := s_F4; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨(Bd.poly (p := F4) d (fun x y z q => (chk4_sound h1 q).trans (by norm_num)) (fun x y z q => (chk4_sound h3 q).trans (by norm_num)) (fun x y z q => (chk4_sound h5 q).trans (by norm_num))).congr
    fun x y z => (eF4 x y z).symm, (Bd.poly_neg (p := F4) d (fun x y z q => (chk4_sound h2 q).trans (by norm_num)) (fun x y z q => (chk4_sound h4 q).trans (by norm_num)) (fun x y z q => (chk4_sound h6 q).trans (by norm_num))).congr
    fun x y z => by rw [eF4]⟩
theorem bG4 : Bd pG4 a b ![14/5,14/5,14/5] ∧ Bd (fun x y z => -pG4 x y z) a b ![14/5,14/5,14/5] := by
  have h := s_G4; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨(Bd.poly (p := G4) d (fun x y z q => (chk4_sound h1 q).trans (by norm_num)) (fun x y z q => (chk4_sound h3 q).trans (by norm_num)) (fun x y z q => (chk4_sound h5 q).trans (by norm_num))).congr
    fun x y z => (eG4 x y z).symm, (Bd.poly_neg (p := G4) d (fun x y z q => (chk4_sound h2 q).trans (by norm_num)) (fun x y z q => (chk4_sound h4 q).trans (by norm_num)) (fun x y z q => (chk4_sound h6 q).trans (by norm_num))).congr
    fun x y z => by rw [eG4]⟩
theorem bH4 : Bd pH4 a b ![5,5,5] ∧ Bd (fun x y z => -pH4 x y z) a b ![5,5,5] := by
  have h := s_H4; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨(Bd.poly (p := H4) d (fun x y z q => (chk4_sound h1 q).trans (by norm_num)) (fun x y z q => (chk4_sound h3 q).trans (by norm_num)) (fun x y z q => (chk4_sound h5 q).trans (by norm_num))).congr
    fun x y z => (eH4 x y z).symm, (Bd.poly_neg (p := H4) d (fun x y z q => (chk4_sound h2 q).trans (by norm_num)) (fun x y z q => (chk4_sound h4 q).trans (by norm_num)) (fun x y z q => (chk4_sound h6 q).trans (by norm_num))).congr
    fun x y z => by rw [eH4]⟩
theorem bN5 : Bd pN5 a b ![5,5,5] := by
  have h := s_N5; simp only [Bool.and_eq_true] at h
  exact (Bd.poly (p := N5) d (fun x y z q => (chk4_sound h.1.1 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.1.2 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.2 q).trans (by norm_num))).congr
    fun x y z => (eN5 x y z).symm
theorem bU5 : Bd (fun x y z => -((1 + x)^2 * Dl x y z^2)) a b ![13/2,13/2,13/2] := by
  have h := s_U5; simp only [Bool.and_eq_true] at h
  exact (Bd.poly_neg (p := U5) d (fun x y z q => (chk4_sound h.1.1 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.1.2 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.2 q).trans (by norm_num))).congr
    fun x y z => by rw [eU5]
theorem bV5 : Bd (fun x y z => -((1 + x)^2 * Dl x y z)) a b ![15,15,15] := by
  have h := s_V5; simp only [Bool.and_eq_true] at h
  exact (Bd.poly_neg (p := V5) d (fun x y z q => (chk4_sound h.1.1 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.1.2 q).trans (by norm_num)) (fun x y z q => (chk4_sound h.2 q).trans (by norm_num))).congr
    fun x y z => by rw [eV5]
end
end P24.Curv
