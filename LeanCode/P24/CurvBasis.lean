import P24.CurvBern

/-! # The change to the Bernstein basis for the degrees and intervals in use (written by `mkbas.py`) -/
namespace P24.Curv
open T24.Curv.Sup (mat lc ch)

theorem mat1_54 : mat 1 54 82 = [[100, 54], [100, 82]] := by decide +kernel
theorem lK1_54 : lK 1 = 100 := by decide +kernel
theorem basis1_54 (s : ℝ) (s0 : 0 ≤ s) (s1 : 0 ≤ 1 - s) : Basis 1 54 82 (lK 1) (((1-s)*54+s*82)/100) := by
  unfold Basis; rw [mat1_54, lK1_54]
  refine ⟨[1 * s^0 * (1-s)^1, 1 * s^1 * (1-s)^0], rfl, ?_, ?_, fun c hc => ?_⟩
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl <;> positivity
  · simp only [List.sum_cons, List.sum_nil]; ring
  · match c, hc with
    | [c0, c1], _ => simp only [List.map_cons, List.map_nil, avg, dotR, pe]; push_cast; ring

theorem mat2_54 : mat 2 54 82 = [[20000, 10800, 5832], [20000, 13600, 8856], [20000, 16400, 13448]] := by decide +kernel
theorem lK2_54 : lK 2 = 20000 := by decide +kernel
theorem basis2_54 (s : ℝ) (s0 : 0 ≤ s) (s1 : 0 ≤ 1 - s) : Basis 2 54 82 (lK 2) (((1-s)*54+s*82)/100) := by
  unfold Basis; rw [mat2_54, lK2_54]
  refine ⟨[1 * s^0 * (1-s)^2, 2 * s^1 * (1-s)^1, 1 * s^2 * (1-s)^0], rfl, ?_, ?_, fun c hc => ?_⟩
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl <;> positivity
  · simp only [List.sum_cons, List.sum_nil]; ring
  · match c, hc with
    | [c0, c1, c2], _ => simp only [List.map_cons, List.map_nil, avg, dotR, pe]; push_cast; ring

theorem mat3_54 : mat 3 54 82 = [[3000000, 1620000, 874800, 472392], [3000000, 1900000, 1177200, 717336], [3000000, 2180000, 1558000, 1089288], [3000000, 2460000, 2017200, 1654104]] := by decide +kernel
theorem lK3_54 : lK 3 = 3000000 := by decide +kernel
theorem basis3_54 (s : ℝ) (s0 : 0 ≤ s) (s1 : 0 ≤ 1 - s) : Basis 3 54 82 (lK 3) (((1-s)*54+s*82)/100) := by
  unfold Basis; rw [mat3_54, lK3_54]
  refine ⟨[1 * s^0 * (1-s)^3, 3 * s^1 * (1-s)^2, 3 * s^2 * (1-s)^1, 1 * s^3 * (1-s)^0], rfl, ?_, ?_, fun c hc => ?_⟩
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl|rfl <;> positivity
  · simp only [List.sum_cons, List.sum_nil]; ring
  · match c, hc with
    | [c0, c1, c2, c3], _ => simp only [List.map_cons, List.map_nil, avg, dotR, pe]; push_cast; ring

theorem mat4_54 : mat 4 54 82 = [[1200000000, 648000000, 349920000, 188956800, 102036672], [1200000000, 732000000, 440640000, 262440000, 154944576], [1200000000, 816000000, 547040000, 361324800, 235286208], [1200000000, 900000000, 669120000, 492196800, 357286464], [1200000000, 984000000, 806880000, 661641600, 542546112]] := by decide +kernel
theorem lK4_54 : lK 4 = 1200000000 := by decide +kernel
theorem basis4_54 (s : ℝ) (s0 : 0 ≤ s) (s1 : 0 ≤ 1 - s) : Basis 4 54 82 (lK 4) (((1-s)*54+s*82)/100) := by
  unfold Basis; rw [mat4_54, lK4_54]
  refine ⟨[1 * s^0 * (1-s)^4, 4 * s^1 * (1-s)^3, 6 * s^2 * (1-s)^2, 4 * s^3 * (1-s)^1, 1 * s^4 * (1-s)^0], rfl, ?_, ?_, fun c hc => ?_⟩
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl|rfl|rfl <;> positivity
  · simp only [List.sum_cons, List.sum_nil]; ring
  · match c, hc with
    | [c0, c1, c2, c3, c4], _ => simp only [List.map_cons, List.map_nil, avg, dotR, pe]; push_cast; ring

theorem mat5_54 : mat 5 54 82 = [[100000000000, 54000000000, 29160000000, 15746400000, 8503056000, 4591650240], [100000000000, 59600000000, 35208000000, 20645280000, 12030249600, 6972505920], [100000000000, 65200000000, 42040000000, 26814240000, 16929129600, 10587879360], [100000000000, 70800000000, 49656000000, 34472800000, 23673859200, 16077890880], [100000000000, 76400000000, 58056000000, 43840480000, 32861532800, 24414575040], [100000000000, 82000000000, 67240000000, 55136800000, 45212176000, 37073984320]] := by decide +kernel
theorem lK5_54 : lK 5 = 100000000000 := by decide +kernel
theorem basis5_54 (s : ℝ) (s0 : 0 ≤ s) (s1 : 0 ≤ 1 - s) : Basis 5 54 82 (lK 5) (((1-s)*54+s*82)/100) := by
  unfold Basis; rw [mat5_54, lK5_54]
  refine ⟨[1 * s^0 * (1-s)^5, 5 * s^1 * (1-s)^4, 10 * s^2 * (1-s)^3, 10 * s^3 * (1-s)^2, 5 * s^4 * (1-s)^1, 1 * s^5 * (1-s)^0], rfl, ?_, ?_, fun c hc => ?_⟩
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> positivity
  · simp only [List.sum_cons, List.sum_nil]; ring
  · match c, hc with
    | [c0, c1, c2, c3, c4, c5], _ => simp only [List.map_cons, List.map_nil, avg, dotR, pe]; push_cast; ring

theorem mat6_54 : mat 6 54 82 = [[60000000000000, 32400000000000, 17496000000000, 9447840000000, 5101833600000, 2754990144000, 1487694677760], [60000000000000, 35200000000000, 20520000000000, 11897280000000, 6865430400000, 3945417984000, 2259091918080], [60000000000000, 38000000000000, 23857600000000, 14854752000000, 9177701760000, 5629652928000, 3430472912640], [60000000000000, 40800000000000, 27508800000000, 18386112000000, 12180896640000, 7999731072000, 5209236645120], [60000000000000, 43600000000000, 31473600000000, 22557216000000, 16041850240000, 11314071360000, 7910322312960], [60000000000000, 46400000000000, 35752000000000, 27433920000000, 20951984000000, 15914685952000, 12011970919680], [60000000000000, 49200000000000, 40344000000000, 33082080000000, 27127305600000, 22244390592000, 18240400285440]] := by decide +kernel
theorem lK6_54 : lK 6 = 60000000000000 := by decide +kernel
theorem basis6_54 (s : ℝ) (s0 : 0 ≤ s) (s1 : 0 ≤ 1 - s) : Basis 6 54 82 (lK 6) (((1-s)*54+s*82)/100) := by
  unfold Basis; rw [mat6_54, lK6_54]
  refine ⟨[1 * s^0 * (1-s)^6, 6 * s^1 * (1-s)^5, 15 * s^2 * (1-s)^4, 20 * s^3 * (1-s)^3, 15 * s^4 * (1-s)^2, 6 * s^5 * (1-s)^1, 1 * s^6 * (1-s)^0], rfl, ?_, ?_, fun c hc => ?_⟩
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> positivity
  · simp only [List.sum_cons, List.sum_nil]; ring
  · match c, hc with
    | [c0, c1, c2, c3, c4, c5, c6], _ => simp only [List.map_cons, List.map_nil, avg, dotR, pe]; push_cast; ring

theorem mat1_41 : mat 1 41 57 = [[100, 41], [100, 57]] := by decide +kernel
theorem lK1_41 : lK 1 = 100 := by decide +kernel
theorem basis1_41 (s : ℝ) (s0 : 0 ≤ s) (s1 : 0 ≤ 1 - s) : Basis 1 41 57 (lK 1) (((1-s)*41+s*57)/100) := by
  unfold Basis; rw [mat1_41, lK1_41]
  refine ⟨[1 * s^0 * (1-s)^1, 1 * s^1 * (1-s)^0], rfl, ?_, ?_, fun c hc => ?_⟩
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl <;> positivity
  · simp only [List.sum_cons, List.sum_nil]; ring
  · match c, hc with
    | [c0, c1], _ => simp only [List.map_cons, List.map_nil, avg, dotR, pe]; push_cast; ring

theorem mat2_41 : mat 2 41 57 = [[20000, 8200, 3362], [20000, 9800, 4674], [20000, 11400, 6498]] := by decide +kernel
theorem lK2_41 : lK 2 = 20000 := by decide +kernel
theorem basis2_41 (s : ℝ) (s0 : 0 ≤ s) (s1 : 0 ≤ 1 - s) : Basis 2 41 57 (lK 2) (((1-s)*41+s*57)/100) := by
  unfold Basis; rw [mat2_41, lK2_41]
  refine ⟨[1 * s^0 * (1-s)^2, 2 * s^1 * (1-s)^1, 1 * s^2 * (1-s)^0], rfl, ?_, ?_, fun c hc => ?_⟩
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl <;> positivity
  · simp only [List.sum_cons, List.sum_nil]; ring
  · match c, hc with
    | [c0, c1, c2], _ => simp only [List.map_cons, List.map_nil, avg, dotR, pe]; push_cast; ring

theorem mat3_41 : mat 3 41 57 = [[3000000, 1230000, 504300, 206763], [3000000, 1390000, 635500, 287451], [3000000, 1550000, 792300, 399627], [3000000, 1710000, 974700, 555579]] := by decide +kernel
theorem lK3_41 : lK 3 = 3000000 := by decide +kernel
theorem basis3_41 (s : ℝ) (s0 : 0 ≤ s) (s1 : 0 ≤ 1 - s) : Basis 3 41 57 (lK 3) (((1-s)*41+s*57)/100) := by
  unfold Basis; rw [mat3_41, lK3_41]
  refine ⟨[1 * s^0 * (1-s)^3, 3 * s^1 * (1-s)^2, 3 * s^2 * (1-s)^1, 1 * s^3 * (1-s)^0], rfl, ?_, ?_, fun c hc => ?_⟩
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl|rfl <;> positivity
  · simp only [List.sum_cons, List.sum_nil]; ring
  · match c, hc with
    | [c0, c1, c2, c3], _ => simp only [List.map_cons, List.map_nil, avg, dotR, pe]; push_cast; ring

theorem mat4_41 : mat 4 41 57 = [[1200000000, 492000000, 201720000, 82705200, 33909132], [1200000000, 540000000, 241080000, 106911600, 47141964], [1200000000, 588000000, 285560000, 137415600, 65538828], [1200000000, 636000000, 335160000, 175446000, 91114956], [1200000000, 684000000, 389880000, 222231600, 126672012]] := by decide +kernel
theorem lK4_41 : lK 4 = 1200000000 := by decide +kernel
theorem basis4_41 (s : ℝ) (s0 : 0 ≤ s) (s1 : 0 ≤ 1 - s) : Basis 4 41 57 (lK 4) (((1-s)*41+s*57)/100) := by
  unfold Basis; rw [mat4_41, lK4_41]
  refine ⟨[1 * s^0 * (1-s)^4, 4 * s^1 * (1-s)^3, 6 * s^2 * (1-s)^2, 4 * s^3 * (1-s)^1, 1 * s^4 * (1-s)^0], rfl, ?_, ?_, fun c hc => ?_⟩
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl|rfl|rfl <;> positivity
  · simp only [List.sum_cons, List.sum_nil]; ring
  · match c, hc with
    | [c0, c1, c2, c3, c4], _ => simp only [List.map_cons, List.map_nil, avg, dotR, pe]; push_cast; ring

theorem mat5_41 : mat 5 41 57 = [[100000000000, 41000000000, 16810000000, 6892100000, 2825761000, 1158562010], [100000000000, 44200000000, 19434000000, 8505860000, 3707949800, 1610683770], [100000000000, 47400000000, 22314000000, 10434500000, 4848340200, 2239243290], [100000000000, 50600000000, 25450000000, 12718980000, 6314106600, 3113094330], [100000000000, 53800000000, 28842000000, 15400260000, 8185530600, 4327960410], [100000000000, 57000000000, 32490000000, 18519300000, 10556001000, 6016920570]] := by decide +kernel
theorem lK5_41 : lK 5 = 100000000000 := by decide +kernel
theorem basis5_41 (s : ℝ) (s0 : 0 ≤ s) (s1 : 0 ≤ 1 - s) : Basis 5 41 57 (lK 5) (((1-s)*41+s*57)/100) := by
  unfold Basis; rw [mat5_41, lK5_41]
  refine ⟨[1 * s^0 * (1-s)^5, 5 * s^1 * (1-s)^4, 10 * s^2 * (1-s)^3, 10 * s^3 * (1-s)^2, 5 * s^4 * (1-s)^1, 1 * s^5 * (1-s)^0], rfl, ?_, ?_, fun c hc => ?_⟩
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> positivity
  · simp only [List.sum_cons, List.sum_nil]; ring
  · match c, hc with
    | [c0, c1, c2, c3, c4, c5], _ => simp only [List.map_cons, List.map_nil, avg, dotR, pe]; push_cast; ring

theorem mat6_41 : mat 6 41 57 = [[60000000000000, 24600000000000, 10086000000000, 4135260000000, 1695456600000, 695137206000, 285006254460], [60000000000000, 26200000000000, 11398000000000, 4942140000000, 2136551000000, 921198086000, 396228207420], [60000000000000, 27800000000000, 12812400000000, 5874972000000, 2680926040000, 1217834070000, 550853849340], [60000000000000, 29400000000000, 14329200000000, 6946044000000, 3348734040000, 1605701286000, 765821205180], [60000000000000, 31000000000000, 15948400000000, 8167644000000, 4162748760000, 2110829814000, 1064678260860], [60000000000000, 32600000000000, 17670000000000, 9552060000000, 5148365400000, 2765672262000, 1480162460220], [60000000000000, 34200000000000, 19494000000000, 11111580000000, 6333600600000, 3610152342000, 2057786834940]] := by decide +kernel
theorem lK6_41 : lK 6 = 60000000000000 := by decide +kernel
theorem basis6_41 (s : ℝ) (s0 : 0 ≤ s) (s1 : 0 ≤ 1 - s) : Basis 6 41 57 (lK 6) (((1-s)*41+s*57)/100) := by
  unfold Basis; rw [mat6_41, lK6_41]
  refine ⟨[1 * s^0 * (1-s)^6, 6 * s^1 * (1-s)^5, 15 * s^2 * (1-s)^4, 20 * s^3 * (1-s)^3, 15 * s^4 * (1-s)^2, 6 * s^5 * (1-s)^1, 1 * s^6 * (1-s)^0], rfl, ?_, ?_, fun c hc => ?_⟩
  · intro b hb; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> positivity
  · simp only [List.sum_cons, List.sum_nil]; ring
  · match c, hc with
    | [c0, c1, c2, c3, c4, c5, c6], _ => simp only [List.map_cons, List.map_nil, avg, dotR, pe]; push_cast; ring

end P24.Curv
