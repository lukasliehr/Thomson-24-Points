import P24.AngData
import T24.AngLink

/-! # C21: the kernel check that the stored cases cover all marked cases of the seven graphs -/

namespace P24.Ang
open T24.Ang (Box)
set_option Elab.async false
set_option maxRecDepth 100000
noncomputable section
/-- the cases of the special graph number `i` -/
def spAt (i : Nat) : List Box := match T24.specials[i]? with
  | some p => p.2
  | none => []
theorem ok0 : grOK g6718 (spAt 0) = true := by decide +kernel
theorem ok1' : grOK g8819 (spAt 1) = true := by decide +kernel
theorem ok2' : grOK g12025 (spAt 2) = true := by decide +kernel
theorem ok3 : grOK g14218 (spAt 3) = true := by decide +kernel
theorem ok4 : grOK g16390 (spAt 4) = true := by decide +kernel
theorem ok5 : grOK g25920 (spAt 5) = true := by decide +kernel
theorem ok6 : grOK g30408 (spAt 6) = true := by decide +kernel
/-- the keys belong together -/
theorem keysOK : (T24.specials.map Prod.fst = graphs.map Gr.key) ∧ ∀ g ∈ graphs, T24.keyAt g.key = g.A := by decide +kernel
/-- **C21.** Every special graph has data that pass the check. -/
theorem c21 : ∀ i ∈ T24.specials.map Prod.fst, ∃ g : Gr, ∃ bs : List Box, g.key = i ∧ T24.keyAt i = g.A ∧ grOK g bs = true ∧
    ∃ p ∈ T24.specials, p.1 = i ∧ p.2 = bs := by
  intro i hi
  rw [keysOK.1] at hi
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hi
  have hk := keysOK.2 g hg
  simp only [graphs, List.mem_cons, List.not_mem_nil, or_false] at hg
  have key (k : Nat) (hk' : k < 7) (h : grOK g (spAt k) = true) (e : (T24.specials.map Prod.fst)[k]? = some g.key) :
      ∃ g' : Gr, ∃ bs : List Box, g'.key = g.key ∧ T24.keyAt g.key = g'.A ∧ grOK g' bs = true ∧
        ∃ p ∈ T24.specials, p.1 = g.key ∧ p.2 = bs := by
    rw [List.getElem?_map, Option.map_eq_some_iff] at e
    obtain ⟨p, hp, e⟩ := e
    refine ⟨g, spAt k, rfl, hk, h, p, List.mem_of_getElem? hp, e, ?_⟩
    simp only [spAt, hp]
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 0 (by omega) ok0 rfl
  · exact key 1 (by omega) ok1' rfl
  · exact key 2 (by omega) ok2' rfl
  · exact key 3 (by omega) ok3 rfl
  · exact key 4 (by omega) ok4 rfl
  · exact key 5 (by omega) ok5 rfl
  · exact key 6 (by omega) ok6 rfl
end
end P24.Ang
