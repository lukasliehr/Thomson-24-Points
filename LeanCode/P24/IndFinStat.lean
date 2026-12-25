import P24.IndFold

/-! # The final comparison of a block, as a statement on lanes -/
set_option linter.style.longLine false
set_option exponentiation.threshold 30000
namespace P24.Ind
open Finset

/-- **Final comparison.**  `m`: minima of the slots, `ys`: sum of the six entries of the slot, `z`: sum of the six matrices in lanes, `u`: whatever lies above the 32 graphs.
If the test of the block succeeds, the graph `k` outside `skip` passes. -/
def FinCert : Prop := ∀ (m ys z : ℕ → ℕ) (u : ℕ) (skip : List ℕ) (k : ℕ),
  (∀ t < 9216, m t ≤ 2^62) → (∀ t < 9216, ys t < 6 * 2^28) → (∀ t < 18432, z t ≤ 6 * 352321536) → k < 32 → k ∉ skip → skip.Nodup →
  Nat.lor (T24.Ind.fin32 (sl fun t => 2^71 + m t) (sl ys) (L 36 18432 z + 2^(36*18432) * u)) (T24.Ind.marks skip) = T24.Ind.NG →
  2^70 + 352019315328208447574 + 16777222 * ∑ i ∈ range 24, z (576*k + 25*i) + 2^25 * ∑ t ∈ range 288, ys (288*k + t) ≤
    ∑ t ∈ range 288, mk t * m (288*k + t) + 288 * 2^60 + 1180915880006546096128
end P24.Ind
