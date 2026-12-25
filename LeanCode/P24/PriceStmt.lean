import P24.Interface
import T24.Price
/-! # What the price tables claim (statements only, no proofs here)

`T` is one of the 33 tables `T24.Price.tb0 .. tb32`.  Integer entries of the rows have the unit `2^-27`, so products of two of them divided by 24 have the
denominator `DEN = 24 * 2^54`; angle and hinge weights have the unit `2^-40`; prices have the unit `10^-9`, face prices are stored plus `16 * 10^9`,
vertex prices are stored with the sign changed. -/
namespace P24.Price
open T24.Price CaseGeometry
noncomputable section
/-- signed entry number `i` of a row -/
def ent (r i : ℕ) : ℤ := ((r >>> (32 * i)) % 2^32 : ℕ) - 2^31
/-- `s_a = p_a + d_a q_a` of a row -/
def rs (T : Tb) (r a : ℕ) : ℤ := ent r a + dg T a * ent r (T.n + a)
/-- edge: `24 * 2^54 * Z^e(a,b)` of one factor -/
def Ze (T : Tb) (a b : ℕ) (x : Fa) : ℤ :=
  24 * ((x.z.map fun r => ent r a * ent r b).sum +
    (x.pq.map fun r => ent r a * ent r (T.n + b) + ent r (T.n + a) * ent r b + 2 * (ent r (T.n + a) * ent r (T.n + b))).sum) -
  (x.pq.map fun r => rs T r a * rs T r b).sum
/-- nonadjacent pair with `m` common neighbours -/
def Zm (T : Tb) (m a b : ℕ) (x : Fa) : ℤ :=
  24 * ((x.z.map fun r => ent r a * ent r b).sum + m * (x.pq.map fun r => ent r (T.n + a) * ent r (T.n + b)).sum) - (x.pq.map fun r => rs T r a * rs T r b).sum
/-- vertex -/
def Zd (T : Tb) (a : ℕ) (x : Fa) : ℤ :=
  24 * ((x.z.map fun r => ent r a * ent r a).sum + (x.pq.map fun r => ent r a * ent r a + dg T a * (ent r (T.n + a) * ent r (T.n + a))).sum) -
  (x.pq.map fun r => rs T r a * rs T r a).sum
def DEN : ℝ := 24 * 2^54
/-- `Σ_k Z_k P_k(t) / DEN`; the factor number `i` (from 0) belongs to the Legendre polynomial of degree `i + 1` -/
def leg (T : Tb) (Z : Fa → ℤ) (t : ℝ) : ℝ := (∑ i ∈ Finset.range T.fac.length, (Z (T.fac.getD i ⟨[], []⟩) : ℝ) * Zonal.P (i + 1) t) / DEN
def lam (T : Tb) (a : ℕ) : ℝ := (nth T.lam a : ℝ) / 2^40
def hin (T : Tb) (a b : ℕ) : ℝ := (hw T a b : ℝ) / 2^40
/-- potential -/
def pot (t : ℝ) : ℝ := 1 / √(2 - 2 * t)
/-- one side of a face with the labels `a, b`, product `t` -/
def side (T : Tb) (a b : ℕ) (t : ℝ) : ℝ := pot t / 2 - leg T (Ze T a b) t
/-- the face function; `u, v, w` are the products of the sides opposite to the vertices with the labels `a, b, c` -/
def faceF (T : Tb) (a b c : ℕ) (u v w : ℝ) : ℝ :=
  side T b c u + side T c a v + side T a b w +
    (lam T a * angle u v w + lam T b * angle v w u + lam T c * angle w u v) -
    (hin T b c * (polyH u * hinge u v w) + hin T c a * (polyH v * hinge v w u) + hin T a b * (polyH w * hinge w u v))
/-- **price of a face** (no support condition is needed; `0 < gram3 u v w` is part of the result) -/
def FaceP (T : Tb) : Prop := ∀ f ∈ T.fcs, ∀ u v w, FaceDom u v w →
  0 < gram3 u v w ∧ ((f.w : ℝ) - 16 * 10^9) / 10^9 ≤ faceF T f.a f.b f.c u v w
/-- **prices of a nonadjacent pair** with 0, 1, 2, 3 common neighbours -/
def PairP (T : Tb) : Prop := ∀ e ∈ T.non,
  (∀ t, -1 ≤ t → t ≤ 0.251 → (e.p0 : ℝ) / 10^9 ≤ pot t - 2 * leg T (Zm T 0 e.a e.b) t) ∧
  (∀ t, -0.662 ≤ t → t ≤ 0.486 → (e.p1 : ℝ) / 10^9 ≤ pot t - 2 * leg T (Zm T 1 e.a e.b) t) ∧
  (∀ t, -0.501 ≤ t → t ≤ 0.54 → (e.p2 : ℝ) / 10^9 ≤ pot t - 2 * leg T (Zm T 2 e.a e.b) t) ∧
  (∀ t, -0.501 ≤ t → t ≤ 0.4866 → (e.p3 : ℝ) / 10^9 ≤ pot t - 2 * leg T (Zm T 3 e.a e.b) t)
/-- **price of a vertex** -/
def VertP (T : Tb) : Prop := ∀ a < T.n, -(nth T.v a : ℝ) / 10^9 ≤ -leg T (Zd T a) 1 - 2 * Real.pi * lam T a
/-- the face function of the area certificate C14; needs the support condition -/
def AreaP : Prop := ∀ u v w, FaceDom u v w → Supported u v w →
  12 * Real.pi / 11 < angle u v w + angle v w u + angle w u v - (polyF u + polyF v + polyF w) -
    (polyH u * hinge u v w + polyH v * hinge v w u + polyH w * hinge w u v)
end
end P24.Price
