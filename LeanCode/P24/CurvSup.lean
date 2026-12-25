import P24.CurvBasis
import P24.CurvDer

/-! # Second derivatives of the ten fixed polynomials on the domain of the cells -/
namespace P24.Curv
open T24.Curv.Sup (dx dy dz N2 DS SS Q3 F4 G4 H4 N5 U5 V5)

def St (t : ℝ) : Prop := 27/50 ≤ t ∧ t ≤ 41/50
def Wk (t : ℝ) : Prop := 41/100 ≤ t ∧ t ≤ 57/100
/-- the union of the four boxes -/
def D4 (x y z : ℝ) : Prop := (St x ∧ St y ∧ St z) ∨ (Wk x ∧ St y ∧ St z) ∨ (St x ∧ Wk y ∧ St z) ∨ (St x ∧ St y ∧ Wk z)

theorem basisS {n : ℕ} (hn : n ≤ 6) {t : ℝ} (h : St t) : Basis n 54 82 (lK n) t := by
  have e : t = ((1 - (100*t - 54)/28) * 54 + (100*t - 54)/28 * 82) / 100 := by ring
  have s0 : 0 ≤ (100*t - 54)/28 := by have := h.1; linarith
  have s1 : 0 ≤ 1 - (100*t - 54)/28 := by have := h.2; linarith
  rw [e]
  interval_cases n
  · exact basis0 _ _ _
  · exact basis1_54 _ s0 s1
  · exact basis2_54 _ s0 s1
  · exact basis3_54 _ s0 s1
  · exact basis4_54 _ s0 s1
  · exact basis5_54 _ s0 s1
  · exact basis6_54 _ s0 s1
theorem basisW {n : ℕ} (hn : n ≤ 6) {t : ℝ} (h : Wk t) : Basis n 41 57 (lK n) t := by
  have e : t = ((1 - (100*t - 41)/16) * 41 + (100*t - 41)/16 * 57) / 100 := by ring
  have s0 : 0 ≤ (100*t - 41)/16 := by have := h.1; linarith
  have s1 : 0 ≤ 1 - (100*t - 41)/16 := by have := h.2; linarith
  rw [e]
  interval_cases n
  · exact basis0 _ _ _
  · exact basis1_41 _ s0 s1
  · exact basis2_41 _ s0 s1
  · exact basis3_41 _ s0 s1
  · exact basis4_41 _ s0 s1
  · exact basis5_41 _ s0 s1
  · exact basis6_41 _ s0 s1
theorem lK_ne {n : ℕ} (hn : n ≤ 6) : lK n ≠ 0 := by interval_cases n <;> decide +kernel

/-- `10 p ≤ b` on the four boxes -/
def chk4 (p : List (List (List ℤ))) (b : ℤ) : Bool :=
  (fun n1 n2 n3 => Nat.ble n1 6 && Nat.ble n2 6 && Nat.ble n3 6 && bchk n1 n2 n3 p (54,82) (54,82) (54,82) b && bchk n1 n2 n3 p (41,57) (54,82) (54,82) b &&
    bchk n1 n2 n3 p (54,82) (41,57) (54,82) b && bchk n1 n2 n3 p (54,82) (54,82) (41,57) b) (p.length - 1) ((p.headD []).length - 1) (((p.headD []).headD []).length - 1)
theorem chk4_sound {p : List (List (List ℤ))} {b : ℤ} (h : chk4 p b = true) {x y z : ℝ} (d : D4 x y z) : e3 p x y z ≤ (b:ℝ)/10 := by
  unfold chk4 at h
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, a1⟩, a2⟩, a3⟩, a4⟩ := h
  rcases d with ⟨hx, hy, hz⟩|⟨hx, hy, hz⟩|⟨hx, hy, hz⟩|⟨hx, hy, hz⟩
  · exact bchk_sound a1 (basisS n1 hx) (basisS n2 hy) (basisS n3 hz) (lK_ne n1) (lK_ne n2) (lK_ne n3)
  · exact bchk_sound a2 (basisW n1 hx) (basisS n2 hy) (basisS n3 hz) (lK_ne n1) (lK_ne n2) (lK_ne n3)
  · exact bchk_sound a3 (basisS n1 hx) (basisW n2 hy) (basisS n3 hz) (lK_ne n1) (lK_ne n2) (lK_ne n3)
  · exact bchk_sound a4 (basisS n1 hx) (basisS n2 hy) (basisW n3 hz) (lK_ne n1) (lK_ne n2) (lK_ne n3)
def neg3 (p : List (List (List ℤ))) : List (List (List ℤ)) := p.map (T24.Curv.Sup.m2 (-1))
theorem e3_neg (p : List (List (List ℤ))) (x y z : ℝ) : e3 (neg3 p) x y z = - e3 p x y z := by
  have h := pe_mul (-1) (p.map fun r => e2 r y z) x
  rw [neg_one_mul] at h
  unfold e3 neg3
  rw [← h, List.map_map, List.map_map]; congr 1; apply List.map_congr_left; intro r _; simp [e2_m2]

theorem s_N2 : (chk4 (neg3 (dx N2)) 50 && chk4 (neg3 (dy N2)) 50 && chk4 (neg3 (dz N2)) 50) = true := by decide +kernel
theorem s_DS : (chk4 (dx DS) 0 && chk4 (dy DS) 36 && chk4 (dz DS) 0) = true := by decide +kernel
theorem s_SS : (chk4 (neg3 (dy SS)) 20) = true := by decide +kernel
theorem s_Q3 : (chk4 (dx Q3) 90 && chk4 (dy Q3) 90 && chk4 (dz Q3) 90) = true := by decide +kernel
theorem s_F4 : (chk4 (dx F4) 20 && chk4 (neg3 (dx F4)) 20 && chk4 (dy F4) 20 && chk4 (neg3 (dy F4)) 20 && chk4 (dz F4) 20 && chk4 (neg3 (dz F4)) 20) = true := by decide +kernel
theorem s_G4 : (chk4 (dx G4) 28 && chk4 (neg3 (dx G4)) 28 && chk4 (dy G4) 28 && chk4 (neg3 (dy G4)) 28 && chk4 (dz G4) 28 && chk4 (neg3 (dz G4)) 28) = true := by decide +kernel
theorem s_H4 : (chk4 (dx H4) 50 && chk4 (neg3 (dx H4)) 50 && chk4 (dy H4) 50 && chk4 (neg3 (dy H4)) 50 && chk4 (dz H4) 50 && chk4 (neg3 (dz H4)) 50) = true := by decide +kernel
theorem s_N5 : (chk4 (dx N5) 50 && chk4 (dy N5) 50 && chk4 (dz N5) 50) = true := by decide +kernel
theorem s_U5 : (chk4 (neg3 (dx U5)) 65 && chk4 (neg3 (dy U5)) 65 && chk4 (neg3 (dz U5)) 65) = true := by decide +kernel
theorem s_V5 : (chk4 (neg3 (dx V5)) 150 && chk4 (neg3 (dy V5)) 150 && chk4 (neg3 (dz V5)) 150) = true := by decide +kernel

/-! ### The polynomials -/
def pN2 (x y z : ℝ) : ℝ := (x*y - z)*(x*z - y)*(1 - y^2) - (2*y*(x*y - z) + x*(1 - y^2)) * Dl x y z
def pQ3 (x y z : ℝ) : ℝ := (2*(x*z - y) + nn x y z) * Dl x y z + 3 * (nn x y z * (x*z - y)^2)
def pF4 (x y z : ℝ) : ℝ := nn x y z * Dl x y z^2
def pG4 (x y z : ℝ) : ℝ := Dl x y z * (Dl x y z - nn x y z * (y*z - x))
def pH4 (x y z : ℝ) : ℝ := (nn x y z - 2*(y*z - x)) * Dl x y z + 3 * (nn x y z * (y*z - x)^2)
def pN5 (x y z : ℝ) : ℝ := (y + z) * Dl x y z - nn x y z * (y*z - x) * (1 + x)
macro "poly" : tactic => `(tactic| (simp only [e3, e2, e1, pe, List.map_cons, List.map_nil, N2, DS, SS, Q3, F4, G4, H4, N5, U5, V5, pN2, pQ3, pF4, pG4, pH4, pN5, Dl, nn]; push_cast; ring))
theorem eN2 (x y z : ℝ) : e3 N2 x y z = pN2 x y z := by poly
theorem eDS (x y z : ℝ) : e3 DS x y z = Dl x y z * (1 - y^2)^2 := by poly
theorem eSS (x y z : ℝ) : e3 SS x y z = (1 - y^2)^2 := by poly
theorem eQ3 (x y z : ℝ) : e3 Q3 x y z = pQ3 x y z := by poly
theorem eF4 (x y z : ℝ) : e3 F4 x y z = pF4 x y z := by poly
theorem eG4 (x y z : ℝ) : e3 G4 x y z = pG4 x y z := by poly
theorem eH4 (x y z : ℝ) : e3 H4 x y z = pH4 x y z := by poly
theorem eN5 (x y z : ℝ) : e3 N5 x y z = pN5 x y z := by poly
theorem eU5 (x y z : ℝ) : e3 U5 x y z = (1 + x)^2 * Dl x y z^2 := by poly
theorem eV5 (x y z : ℝ) : e3 V5 x y z = (1 + x)^2 * Dl x y z := by poly
end P24.Curv
