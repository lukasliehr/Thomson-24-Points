import P24.CountProg
import P24.CountArea

/-! The checks of the data give the certificate for S17. -/
noncomputable section
namespace P24.Count
open Finset CaseGeometry Hull24 PriceCalc P24.Sep
open Plan (Poly ev hp cf)

variable {T : Table} {J : Hin} {rows : List (List (List ℤ))}

theorem half_of {h : Half} {K R : ℕ} {d : ℤ} {c1 c2 c3 c4 c5 : List ℤ} (ck : (shapeOk K R h && halfOk h d c1 c2 c3 c4 c5) = true) : HalfGood K R h := by
  rw [Bool.and_eq_true] at ck
  exact half_good ck.1 ck.2

theorem pair_of {s : ℕ} {fl : Poly} {d : ℤ} {c1 c2 c3 : List ℤ} (h : HalfGood T.K T.R (T.hf s 0))
    (ck : pairOk T.K (T.hf s 0) (T.hf s 0) fl (Plan.add (mix (mulE s) (T.al s) 2) []) (hp rows 0 0) d c1 c2 c3 = true) : PairG T rows s := fun t t1 ht => by
  have k := pair_real h.shape h.shape rfl rfl ck t1 ht
  rw [Plan.ev_add, Plan.ev_nil, add_zero] at k
  exact k

/-- The bands of the four states. -/
def bandB (T : Table) (q : ℤ) : Bool :=
  decide ((T.hf 0 0).l = 540 ∧ (T.hf 0 0).w = 271) && decide ((T.hf 1 0).l = 411 ∧ (T.hf 1 0).w = 129) &&
  decide ((T.hf 2 0).l = -1000 ∧ (T.hf 2 0).w = 1000 + q) && decide ((T.hf 3 0).l = q ∧ (T.hf 3 0).w = 540 - q)

/-- The final comparisons. -/
def totB (rows : List (List (List ℤ))) (CF : ℕ → ℤ) (CO : ℤ) (la : ℕ) : Bool :=
  let l : ℤ := 6 * 223347074052 * 10^11 * 2^60 + 24 * 314159265358979323847 * la
  let r : ℤ := 6 * CF 2 + 11880 * CO - 72 * (hp rows 0 0).sum
  decide (l ≤ 10^20 * (258 * CF 0 + r)) && decide (l ≤ 10^20 * (258 * CF 1 + r)) && decide (l ≤ 10^20 * (258 * CF 2 + r))

theorem tot_of {CF : ℕ → ℤ} {CO : ℤ} {la : ℕ} (h : totB rows CF CO la = true) :
    (6 * 223347074052 * 10^11 * 2^60 ≤ 10^20 * (258 * CF 0 + 6 * CF 2 + 11880 * CO - 72 * (hp rows 0 0).sum) - 24 * 314159265358979323847 * la) ∧
    (6 * 223347074052 * 10^11 * 2^60 ≤ 10^20 * (258 * CF 1 + 6 * CF 2 + 11880 * CO - 72 * (hp rows 0 0).sum) - 24 * 314159265358979323847 * la) ∧
    (6 * 223347074052 * 10^11 * 2^60 ≤ 10^20 * (264 * CF 2 + 11880 * CO - 72 * (hp rows 0 0).sum) - 24 * 314159265358979323847 * la) := by
  unfold totB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  generalize (hp rows 0 0).sum = D at *
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The certificate from the checks. The areas are given for halves with the same bands. -/
theorem cert_of {q : ℤ} {L : ℕ → List (List (List ℤ))} {CF : ℕ → ℤ} {CO : ℤ} {la : ℕ} (band : bandB T q = true)
    (h0 : HalfGood T.K T.R (T.hf 0 0)) (h1 : HalfGood T.K T.R (T.hf 1 0)) (h2 : HalfGood T.K T.R (T.hf 2 0)) (h3 : HalfGood T.K T.R (T.hf 3 0))
    (p0 : PairG T rows 0) (p1 : PairG T rows 1) (p2 : PairG T rows 2) (p3 : PairG T rows 3)
    (cell : ∀ s1 s2 s3, s1 ≤ s2 → s2 ≤ s3 → 2 ≤ s3 → s3 < 4 → KeyOk T 1 0 0 0 s1 s2 s3 CO)
    (f0 : FaceOk T J 0 0 0 (L 0) (CF 0)) (f1 : FaceOk T J 0 0 1 (L 1) (CF 1)) (f2 : FaceOk T J 0 1 1 (L 2) (CF 2))
    {hS hW : Half} (eS : hS.l = 540 ∧ hS.w = 271) (eW : hW.l = 411 ∧ hW.w = 129)
    (a0 : AreaLe hS hS hS True True la (L 0)) (a1 : AreaLe hS hS hW True False la (L 1)) (a2 : AreaLe hS hW hW False True la (L 2))
    (tot : totB rows CF CO la = true) : Cert T J rows q L CF CO la := by
  unfold bandB at band
  simp only [Bool.and_eq_true, decide_eq_true_eq] at band
  obtain ⟨⟨⟨b0, b1⟩, b2⟩, b3⟩ := band
  have S : (T.hf 0 0).l = hS.l ∧ (T.hf 0 0).w = hS.w := ⟨b0.1.trans eS.1.symm, b0.2.trans eS.2.symm⟩
  have W : (T.hf 1 0).l = hW.l ∧ (T.hf 1 0).w = hW.w := ⟨b1.1.trans eW.1.symm, b1.2.trans eW.2.symm⟩
  obtain ⟨t0, t1, t2⟩ := tot_of tot
  refine ⟨b0, b1, b2, b3, fun s hs => ?_, fun s hs => ?_, cell, f0, f1, f2, area_congr a0 S S S, area_congr a1 S S W, area_congr a2 S W W, t0, t1, t2⟩
  · interval_cases s
    exacts [h0, h1, h2, h3]
  · interval_cases s
    exacts [p0, p1, p2, p3]

end P24.Count
