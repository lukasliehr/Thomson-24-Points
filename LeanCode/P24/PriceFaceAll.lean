import P24.PriceFaceTree
import P24.PriceFace0
import P24.PriceFace1
import P24.PriceFace2
import P24.PriceFace3
import P24.PriceFace4
import P24.PriceFace5
import P24.PriceFace6
import P24.PriceFace7
import P24.PriceFace8
import P24.PriceFace9
import P24.PriceFace10
import P24.PriceFace11
import P24.PriceFace12
import P24.PriceFace13
import P24.PriceFace14
import P24.PriceFace15
import P24.PriceFace16
import P24.PriceFace17
import P24.PriceFace18
/-!
# All certificates of faces together
-/
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option maxRecDepth 4000
noncomputable section
namespace P24.PriceCalc
open Finset P24.PC

/-- the lanes of `y` have less than 67 bits -/
def y67 (Y : List ℕ) : Bool := Y.all fun y => (List.range 45).all fun e => Nat.ble (Nat.succ (Nat.mod (Nat.shiftRight y (Nat.mul 72 e)) (Nat.shiftLeft 1 72))) (Nat.shiftLeft 1 67)
theorem y67_spec {Y : List ℕ} (h : y67 Y = true) (i : ℕ) {e : ℕ} (he : e < 45) : l72 (PC.nth Y i) e < 2^67 := by
  have key : ∀ y ∈ Y, l72 y e < 2^67 := fun y hy => by
    have := Nat.le_of_ble_eq_true (P24.Price.range_all (List.all_eq_true.mp h y hy) he)
    have a : Nat.shiftLeft 1 67 = 2^67 := r_pw 67
    have b : Nat.shiftLeft 1 72 = 2^72 := r_pw 72
    rw [a, b, r_mod, r_shr, r_mul, Nat.shiftRight_eq_div_pow] at this
    exact this
  have mem : ∀ (l : List ℕ) (i : ℕ), PC.nth l i = 0 ∨ PC.nth l i ∈ l := by
    intro l
    induction l with
    | nil => intro i; exact Or.inl rfl
    | cons a l ih =>
      intro i
      cases i with
      | zero => exact Or.inr (List.mem_cons_self ..)
      | succ i => exact (ih i).imp id (List.mem_cons_of_mem a)
  rcases mem Y i with g | g
  · rw [g, l72, Nat.zero_div, Nat.zero_mod]; exact Nat.pow_pos (by norm_num)
  · exact key _ g
/-- everything that the kernel has checked for the faces of `T` -/
def Crt (T : T24.Price.Tb) : Prop := ∃ C Y, ysOK T C Y = true ∧ y67 Y = true ∧ ∀ f ∈ T.fcs, ∃ l, faceOK T C Y f l = true
theorem nthL_ex {α : Type} (d : α) : ∀ (l : List α), ∀ a ∈ l, ∃ i < l.length, nthL d l i = a
  | b :: l, a, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨0, Nat.succ_pos _, rfl⟩
    · obtain ⟨i, hi, e⟩ := nthL_ex d l a h
      exact ⟨i + 1, Nat.succ_lt_succ hi, e⟩
theorem crt_mk {T : T24.Price.Tb} {C Y : List ℕ} {n : ℕ} (h : ysOK T C Y = true) (y : y67 Y = true) (g : Seg 0 n (FaceC T C Y)) (e : T.fcs.length = n) : Crt T := by
  refine ⟨C, Y, h, y, fun f hf => ?_⟩
  obtain ⟨i, hi, q⟩ := nthL_ex f0 T.fcs f hf
  obtain ⟨l, hl⟩ := g i (Nat.zero_le _) (e ▸ hi)
  exact ⟨l, q ▸ hl⟩
theorem crt0 : Crt T24.Price.tb0 := crt_mk ys0 (by decide +kernel) faces0 rfl
theorem crt1 : Crt T24.Price.tb1 := crt_mk ys1 (by decide +kernel) faces1 rfl
theorem crt2 : Crt T24.Price.tb2 := crt_mk ys2 (by decide +kernel) faces2 rfl
theorem crt3 : Crt T24.Price.tb3 := crt_mk ys3 (by decide +kernel) faces3 rfl
theorem crt4 : Crt T24.Price.tb4 := crt_mk ys4 (by decide +kernel) faces4 rfl
theorem crt5 : Crt T24.Price.tb5 := crt_mk ys5 (by decide +kernel) faces5 rfl
theorem crt6 : Crt T24.Price.tb6 := crt_mk ys6 (by decide +kernel) faces6 rfl
theorem crt7 : Crt T24.Price.tb7 := crt_mk ys7 (by decide +kernel) faces7 rfl
theorem crt8 : Crt T24.Price.tb8 := crt_mk ys8 (by decide +kernel) faces8 rfl
theorem crt9 : Crt T24.Price.tb9 := crt_mk ys9 (by decide +kernel) faces9 rfl
theorem crt10 : Crt T24.Price.tb10 := crt_mk ys10 (by decide +kernel) faces10 rfl
theorem crt11 : Crt T24.Price.tb11 := crt_mk ys11 (by decide +kernel) faces11 rfl
theorem crt12 : Crt T24.Price.tb12 := crt_mk ys12 (by decide +kernel) faces12 rfl
theorem crt13 : Crt T24.Price.tb13 := crt_mk ys13 (by decide +kernel) faces13 rfl
theorem crt14 : Crt T24.Price.tb14 := crt_mk ys14 (by decide +kernel) faces14 rfl
theorem crt15 : Crt T24.Price.tb15 := crt_mk ys15 (by decide +kernel) faces15 rfl
theorem crt16 : Crt T24.Price.tb16 := crt_mk ys16 (by decide +kernel) faces16 rfl
theorem crt17 : Crt T24.Price.tb17 := crt_mk ys17 (by decide +kernel) faces17 rfl
theorem crt18 : Crt T24.Price.tb18 := crt_mk ys18 (by decide +kernel) faces18 rfl
theorem crt19 : Crt T24.Price.tb19 := crt_mk ys19 (by decide +kernel) faces19 rfl
theorem crt20 : Crt T24.Price.tb20 := crt_mk ys20 (by decide +kernel) faces20 rfl
theorem crt21 : Crt T24.Price.tb21 := crt_mk ys21 (by decide +kernel) faces21 rfl
theorem crt22 : Crt T24.Price.tb22 := crt_mk ys22 (by decide +kernel) faces22 rfl
theorem crt23 : Crt T24.Price.tb23 := crt_mk ys23 (by decide +kernel) faces23 rfl
theorem crt24 : Crt T24.Price.tb24 := crt_mk ys24 (by decide +kernel) faces24 rfl
theorem crt25 : Crt T24.Price.tb25 := crt_mk ys25 (by decide +kernel) faces25 rfl
theorem crt26 : Crt T24.Price.tb26 := crt_mk ys26 (by decide +kernel) faces26 rfl
theorem crt27 : Crt T24.Price.tb27 := crt_mk ys27 (by decide +kernel) faces27 rfl
theorem crt28 : Crt T24.Price.tb28 := crt_mk ys28 (by decide +kernel) faces28 rfl
theorem crt29 : Crt T24.Price.tb29 := crt_mk ys29 (by decide +kernel) faces29 rfl
theorem crt30 : Crt T24.Price.tb30 := crt_mk ys30 (by decide +kernel) faces30 rfl
theorem crt31 : Crt T24.Price.tb31 := crt_mk ys31 (by decide +kernel) faces31 rfl
theorem crt32 : Crt T24.Price.tb32 := crt_mk ys32 (by decide +kernel) faces32 rfl
theorem crt_all : ∀ T ∈ T24.Price.tbs, Crt T := by
  intro T hT
  simp only [T24.Price.tbs, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact crt0
  · exact crt1
  · exact crt2
  · exact crt3
  · exact crt4
  · exact crt5
  · exact crt6
  · exact crt7
  · exact crt8
  · exact crt9
  · exact crt10
  · exact crt11
  · exact crt12
  · exact crt13
  · exact crt14
  · exact crt15
  · exact crt16
  · exact crt17
  · exact crt18
  · exact crt19
  · exact crt20
  · exact crt21
  · exact crt22
  · exact crt23
  · exact crt24
  · exact crt25
  · exact crt26
  · exact crt27
  · exact crt28
  · exact crt29
  · exact crt30
  · exact crt31
  · exact crt32
end P24.PriceCalc
