import P24.SepHole

/-! Bounds with the kernels of two classes of points. -/
noncomputable section
namespace P24.Sep
open Finset
open Plan (Poly ev hp cf)

def bare (l w : ℤ) : Half := ⟨l, w, List.replicate (1+1) [], [], [], 0, 0⟩
def lowOk (l w : ℤ) (fl H : Poly) (C d : ℤ) (c1 c2 c3 : List ℤ) : Bool :=
  shapeOk 1 0 (bare l w) && pairOk 1 (bare l w) (bare l w) fl [C] H d c1 c2 c3

theorem low_ok {l w : ℤ} {fl H : Poly} {C d : ℤ} {c1 c2 c3 : List ℤ} (h : lowOk l w fl H C d c1 c2 c3 = true) {t : ℝ} (t1 : t < 1)
    (h1 : (l:ℝ) ≤ 1000 * t) (h2 : 1000 * t ≤ l + w) : (C:ℝ) / 2^60 ≤ cf t - ev H t / 2^60 := by
  rw [lowOk, Bool.and_eq_true] at h
  have k := pair_real h.1 h.1 rfl rfl h.2 t1 (show InBand (bare l w) t from ⟨h1, h2⟩)
  have f : Fv (bare l w) t = 0 := by simp [Fv, bare]
  have g : diagR 1 0 (bare l w) t = 0 := by simp [diagR]
  rw [f, g] at k
  simp only [Plan.ev_cons, Plan.ev_nil, mul_zero, add_zero] at k
  linarith

theorem class_low {Y : Config} (ha : admissible Y) (cl : Fin 24 → ℕ) (rows : List (List (List ℤ))) (C : ℕ → ℤ)
    (k : ∀ i j, i ≠ j → (C (cl i + cl j) : ℝ) / 2^60 ≤ cf (tt Y i j) - ev (hp rows (cl i) (cl j)) (tt Y i j) / 2^60) :
    S2 (fun i j => (C (cl i + cl j) : ℝ)) / 2^60 - (∑ i, ((hp rows (cl i) (cl i)).sum : ℝ)) / 2^60 ≤ 2 * energy Y := by
  let Z : Fin 24 → Fin 24 → ℝ := fun i j => ev (hp rows (cl i) (cl j)) (tt Y i j) / 2^60
  have s := S2_mono (g := fun i j => (C (cl i + cl j) : ℝ) / 2^60) (h := fun i j => ff Y i j + (-1) * Z i j) fun i j h => by
    have := k i j h
    rw [ff_cf ha]; simp only [Z]; linarith
  rw [S2_add, S2_mul, ← energy_S2] at s
  have z : 0 ≤ ∑ i, ∑ j, Z i j := by
    have := Plan.lin_psd ha.2 cl rows Plan.leg 1 Plan.leg_eq
    simp only [Z, ← sum_div]
    exact div_nonneg this (by positivity)
  rw [S2_all] at z
  have d : ∀ i, Z i i = ((hp rows (cl i) (cl i)).sum : ℝ) / 2^60 := fun i => by
    have o : tt Y i i = 1 := by simp [tt, ha.2]
    simp only [Z, o, sum_ev_one]
  rw [sum_congr rfl fun i _ => d i, ← sum_div] at z
  have s' : S2 (fun i j => (C (cl i + cl j) : ℝ) / 2^60) = S2 (fun i j => (C (cl i + cl j) : ℝ)) / 2^60 := by
    have := S2_mul (1 / 2^60) (fun i j => (C (cl i + cl j) : ℝ))
    simp only [one_div_mul_eq_div] at this
    exact this
  rw [s'] at s
  linarith

end P24.Sep
