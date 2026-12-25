import T24.Ang
import T24.NodeData
/-!
# The node tables of the face checks

`T24/Ang.lean` contains tables of the angle sum, the angles and the hinge terms at the nodes, lowered by interpolation corrections (`slab0`, ..., `slab25`).
Here they are derived from values at the nodes and from the corner test of `T24/Curv.lean`:

* `values p` : the values in the rows `th p`, `en p` are lower bounds of `θ` and `1/4 - E` (units `2^-39`),
* `cells i`  : on every cell, the bounds of the second derivatives hold, and at all eight corners the correction is at least
  `Σ_j w_j²/8 · max(0, sup ∂_j²)`; for `-E` in its own variable the share `eta/2^6` is subtracted first,
* `slabs_eq` : the tables of `Ang.lean` are the values minus the corrections (the angle sum: the sum of the three values).

Cells and nodes are taken up to permutations of the three sides, which only permute the functions.  The tables in one variable are in `T24/NodeOne.lean`.
-/
set_option linter.unusedVariables false
set_option Elab.async false
set_option maxRecDepth 100000
namespace T24.Nodes
noncomputable section
open T24.Curv
local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:68 " &' " => Nat.land
local infixl:75 " >>' " => Nat.shiftRight
def M44 : Nat := nat_lit 0xfffffffffff
def M36 : Nat := nat_lit 0xfffffffff
def M80 : Nat := nat_lit 0xffffffffffffffffffff
/-- first bit of the lane of the pair of nodes `q, r` -/
def pos (q r : Nat) : Nat := 80 *' (ifz (q -' r) ((18 *' q) +' r) ((18 *' r) +' q) -' 8)

/-! ### Cells -/
def bud (row p need : Nat) : Bool := Nat.ble need (((row >>' (p +' 44)) &' M36) *' 100000000)
def bud8 (t t' p0 p1 p2 p3 need : Nat) : Bool :=
  both (both (both (bud t p0 need) (bud t p1 need)) (both (bud t p2 need) (bud t p3 need)))
    (both (both (bud t' p0 need) (bud t' p1 need)) (both (bud t' p2 need) (bud t' p3 need)))
/-- the corrections of the two functions with own interval `I` at the eight corners -/
def buds (I J L : Nd) (h : Nat) : Bool :=
  (fun p0 p1 p2 p3 => both (bud8 (Nd.t I) (Nd.t' I) p0 p1 p2 p3 (1073741824 *' sumT (Nd.iv I) (Nd.iv J) (Nd.iv L) h))
      (bud8 (Nd.e I) (Nd.e' I) p0 p1 p2 p3 (1073741824 *' sumE (Nd.iv I) (Nd.iv J) (Nd.iv L) (Nd.eta I) h)))
   (pos (Nd.m J) (Nd.m L)) (pos (Nd.m J) (Nat.succ (Nd.m L))) (pos (Nat.succ (Nd.m J)) (Nd.m L)) (pos (Nat.succ (Nd.m J)) (Nat.succ (Nd.m L)))
def cellN (I J L : Nd) (h : Nat) : Bool :=
  both (cell K4 (Nd.iv I) (Nd.iv J) (Nd.iv L) h) (both (buds I J L (h >>' 12)) (both (buds J L I (h >>' 90)) (buds L I J (h >>' 168))))
def allL (I J : Nd) (l : List Nd) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun hs => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) hs)
    (fun L _ ih hs => List.rec (motive := fun _ => Bool) false (fun h t _ => both (cellN I J L h) (ih t)) hs) l
/-- all cells `I × J × L` with `J ≤ L` in the list `l` -/
def allJ (I : Nd) (l : List Nd) : List (List Nat) → Bool :=
  List.rec (motive := fun _ => List (List Nat) → Bool) (fun hs => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) hs)
    (fun J l' ih hs => List.rec (motive := fun _ => Bool) false (fun h t _ => both (allL I J (J :: l') h) (ih t)) hs) l

/-! ### Values at the nodes -/
def ev (y2 : Nat) : Nat := nat_lit 0xf3ba930acf836000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 +' (y2 *' (nat_lit 0xa27c62073502400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 +' (y2 *' (nat_lit 0x18c27f170a840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 +' (y2 *' (nat_lit 0x88964e128000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 +' (y2 *' (nat_lit 0xccee4400000000000000000000000000000000000000000000000000000000000 +' (y2 *' (nat_lit 0x7380000000000000000000))))))))))
def od (y y2 : Nat) : Nat := y *' (nat_lit 0x1e77526159f06c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 +' (y2 *' (nat_lit 0x15aa2f3429338000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 +' (y2 *' (nat_lit 0x119b601062800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 +' (y2 *' (nat_lit 0x3007d7f00000000000000000000000000000000000000000000000000000000000000000000000000000000 +' (y2 *' (nat_lit 0x2adc8000000000000000000000000000000000000000 +' (y2 *' (nat_lit 0x1)))))))))))
/-- `w = U x - y z` is `v0 - v1`; `a/b` with `a = E - O` is a lower bound of the cosine of the value -/
def angT (E O v0 v1 s : Nat) : Bool :=
  ifz (v1 -' v0) (both (Nat.ble O E) ((fun u => Nat.ble (u *' u) (((E -' O) *' (E -' O)) *' s)) ((v0 -' v1) *' nat_lit 0xf3ba930acf836000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    ((fun u => Nat.ble (((O -' E) *' (O -' E)) *' s) (u *' u)) ((v1 -' v0) *' nat_lit 0xf3ba930acf836000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))
/-- `V/2^39 ≤ θ`, where `cos θ = (U x - y z)/√(s_y s_z)` -/
def angOK (V v0 v1 s : Nat) : Bool :=
  both (Nat.ble V 1649267441664) ((fun y => (fun y2 => angT (ev y2) (od y y2) v0 v1 s) (y *' y)) (V *' V))
/-- `V/2^39 ≤ 1/4 - H n/√Δ`, with `n = n0 - n1` and `l ≤ H ≤ h` -/
def enOK (V l h n0 n1 d : Nat) : Bool :=
  ifz (n1 -' n0) (both (Nat.ble V 137438953472) ((fun u v => Nat.ble ((u *' u) *' 10000) (((v *' v) *' d) *' 4398046511104)) (h *' (n0 -' n1)) (137438953472 -' V)))
    ((fun u v => Nat.ble (((v *' v) *' d) *' 4398046511104) ((u *' u) *' 10000)) (l *' (n1 -' n0)) (V -' 137438953472))
def node (P Q R : Nv) : Bool :=
  (fun p yz => both (angOK ((Nv.t P >>' p) &' M44) (10000 *' Nv.x P) yz (Nv.s Q *' Nv.s R))
     (enOK ((Nv.e P >>' p) &' M44) (Nv.l P) (Nv.h P) (10000 +' Nv.x P) (Nv.x Q +' Nv.x R)
       ((1000000000000 +' (2 *' (Nv.x P *' yz))) -' (10000 *' (((Nv.x P *' Nv.x P) +' (Nv.x Q *' Nv.x Q)) +' (Nv.x R *' Nv.x R))))))
   (pos (Nv.m Q) (Nv.m R)) (Nv.x Q *' Nv.x R)
def nodeR (P Q : Nv) (l : List Nv) : Bool := List.rec (motive := fun _ => Bool) true (fun R _ ih => both (node P Q R) ih) l
/-- both other nodes in `l` -/
def nodeS (P : Nv) (l : List Nv) : Bool := List.rec (motive := fun _ => Bool) true (fun Q l' ih => both (nodeR P Q (Q :: l')) ih) l
/-- one of the other nodes in `w`, the other one in `l` -/
def nodeW (P : Nv) (l w : List Nv) : Bool := List.rec (motive := fun _ => Bool) true (fun Q _ ih => both (nodeR P Q l) ih) w

/-! ### The tables -/
def low (r p : Nat) : Nat := (fun f => (f &' M44) -' (f >>' 44)) ((r >>' p) &' M80)
def val (r p : Nat) : Nat := (r >>' p) &' M44
/-- `f J L` in the lane `18 j + l`; the list runs downwards -/
def pk (f : Nv → Nv → Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun a => a) (fun J _ ih a => ih
    (List.rec (motive := fun _ => Nat → Nat) (fun a => a) (fun L _ jh a => jh ((a *' 18446744073709551616) +' f J L)) strongR a)) strongR 0
def slabEq (N : Nv) (s : Ang.Slab) : Bool :=
  both (Nat.beq (pk fun J L => (val (Nv.t N) (pos (Nv.m J) (Nv.m L)) +' val (Nv.t J) (pos (Nv.m N) (Nv.m L))) +' val (Nv.t L) (pos (Nv.m N) (Nv.m J))) (Ang.Slab.a s))
  (both (both (Nat.beq (pk fun J L => low (Nv.t N) (pos (Nv.m J) (Nv.m L))) (Ang.Slab.t0 s))
    (both (Nat.beq (pk fun J L => low (Nv.t J) (pos (Nv.m N) (Nv.m L))) (Ang.Slab.t1 s)) (Nat.beq (pk fun J L => low (Nv.t L) (pos (Nv.m N) (Nv.m J))) (Ang.Slab.t2 s))))
   (both (Nat.beq (pk fun J L => low (Nv.e N) (pos (Nv.m J) (Nv.m L))) (Ang.Slab.e0 s))
    (both (Nat.beq (pk fun J L => low (Nv.e J) (pos (Nv.m N) (Nv.m L))) (Ang.Slab.e1 s)) (Nat.beq (pk fun J L => low (Nv.e L) (pos (Nv.m N) (Nv.m J))) (Ang.Slab.e2 s)))))
theorem cells0 : allJ nd0 (List.drop 0 strong) hc0 = true := by decide +kernel
theorem cells1 : allJ nd1 (List.drop 0 strong) hc1 = true := by decide +kernel
theorem cells2 : allJ nd2 (List.drop 0 strong) hc2 = true := by decide +kernel
theorem cells3 : allJ nd3 (List.drop 0 strong) hc3 = true := by decide +kernel
theorem cells4 : allJ nd4 (List.drop 0 strong) hc4 = true := by decide +kernel
theorem cells5 : allJ nd5 (List.drop 0 strong) hc5 = true := by decide +kernel
theorem cells6 : allJ nd6 (List.drop 0 strong) hc6 = true := by decide +kernel
theorem cells8 : allJ nd8 (List.drop 0 strong) hc8 = true := by decide +kernel
theorem cells9 : allJ nd9 (List.drop 1 strong) hc9 = true := by decide +kernel
theorem cells10 : allJ nd10 (List.drop 2 strong) hc10 = true := by decide +kernel
theorem cells11 : allJ nd11 (List.drop 3 strong) hc11 = true := by decide +kernel
theorem cells12 : allJ nd12 (List.drop 4 strong) hc12 = true := by decide +kernel
theorem cells13 : allJ nd13 (List.drop 5 strong) hc13 = true := by decide +kernel
theorem cells14 : allJ nd14 (List.drop 6 strong) hc14 = true := by decide +kernel
theorem cells15 : allJ nd15 (List.drop 7 strong) hc15 = true := by decide +kernel
theorem cells16 : allJ nd16 (List.drop 8 strong) hc16 = true := by decide +kernel
theorem cells17 : allJ nd17 (List.drop 9 strong) hc17 = true := by decide +kernel
theorem cells18 : allJ nd18 (List.drop 10 strong) hc18 = true := by decide +kernel
theorem cells19 : allJ nd19 (List.drop 11 strong) hc19 = true := by decide +kernel
theorem cells20 : allJ nd20 (List.drop 12 strong) hc20 = true := by decide +kernel
theorem cells21 : allJ nd21 (List.drop 13 strong) hc21 = true := by decide +kernel
theorem cells22 : allJ nd22 (List.drop 14 strong) hc22 = true := by decide +kernel
theorem cells23 : allJ nd23 (List.drop 15 strong) hc23 = true := by decide +kernel
theorem cells24 : allJ nd24 (List.drop 16 strong) hc24 = true := by decide +kernel
theorem values0 : both (nodeS nv0 strongV) (true) = true := by decide +kernel
theorem values1 : both (nodeS nv1 strongV) (true) = true := by decide +kernel
theorem values2 : both (nodeS nv2 strongV) (true) = true := by decide +kernel
theorem values3 : both (nodeS nv3 strongV) (true) = true := by decide +kernel
theorem values4 : both (nodeS nv4 strongV) (true) = true := by decide +kernel
theorem values5 : both (nodeS nv5 strongV) (true) = true := by decide +kernel
theorem values6 : both (nodeS nv6 strongV) (true) = true := by decide +kernel
theorem values7 : both (nodeS nv7 strongV) (true) = true := by decide +kernel
theorem values8 : both (nodeS nv8 strongV) (nodeW nv8 strongV weakV) = true := by decide +kernel
theorem values9 : both (nodeS nv9 strongV) (nodeW nv9 strongV weakV) = true := by decide +kernel
theorem values10 : both (nodeS nv10 strongV) (nodeW nv10 strongV weakV) = true := by decide +kernel
theorem values11 : both (nodeS nv11 strongV) (nodeW nv11 strongV weakV) = true := by decide +kernel
theorem values12 : both (nodeS nv12 strongV) (nodeW nv12 strongV weakV) = true := by decide +kernel
theorem values13 : both (nodeS nv13 strongV) (nodeW nv13 strongV weakV) = true := by decide +kernel
theorem values14 : both (nodeS nv14 strongV) (nodeW nv14 strongV weakV) = true := by decide +kernel
theorem values15 : both (nodeS nv15 strongV) (nodeW nv15 strongV weakV) = true := by decide +kernel
theorem values16 : both (nodeS nv16 strongV) (nodeW nv16 strongV weakV) = true := by decide +kernel
theorem values17 : both (nodeS nv17 strongV) (nodeW nv17 strongV weakV) = true := by decide +kernel
theorem values18 : both (nodeS nv18 strongV) (nodeW nv18 strongV weakV) = true := by decide +kernel
theorem values19 : both (nodeS nv19 strongV) (nodeW nv19 strongV weakV) = true := by decide +kernel
theorem values20 : both (nodeS nv20 strongV) (nodeW nv20 strongV weakV) = true := by decide +kernel
theorem values21 : both (nodeS nv21 strongV) (nodeW nv21 strongV weakV) = true := by decide +kernel
theorem values22 : both (nodeS nv22 strongV) (nodeW nv22 strongV weakV) = true := by decide +kernel
theorem values23 : both (nodeS nv23 strongV) (nodeW nv23 strongV weakV) = true := by decide +kernel
theorem values24 : both (nodeS nv24 strongV) (nodeW nv24 strongV weakV) = true := by decide +kernel
theorem values25 : both (nodeS nv25 strongV) (nodeW nv25 strongV weakV) = true := by decide +kernel
theorem slab0_eq : slabEq nv0 Ang.slab0 = true := by decide +kernel
theorem slab1_eq : slabEq nv1 Ang.slab1 = true := by decide +kernel
theorem slab2_eq : slabEq nv2 Ang.slab2 = true := by decide +kernel
theorem slab3_eq : slabEq nv3 Ang.slab3 = true := by decide +kernel
theorem slab4_eq : slabEq nv4 Ang.slab4 = true := by decide +kernel
theorem slab5_eq : slabEq nv5 Ang.slab5 = true := by decide +kernel
theorem slab6_eq : slabEq nv6 Ang.slab6 = true := by decide +kernel
theorem slab7_eq : slabEq nv7 Ang.slab7 = true := by decide +kernel
theorem slab8_eq : slabEq nv8 Ang.slab8 = true := by decide +kernel
theorem slab9_eq : slabEq nv9 Ang.slab9 = true := by decide +kernel
theorem slab10_eq : slabEq nv10 Ang.slab10 = true := by decide +kernel
theorem slab11_eq : slabEq nv11 Ang.slab11 = true := by decide +kernel
theorem slab12_eq : slabEq nv12 Ang.slab12 = true := by decide +kernel
theorem slab13_eq : slabEq nv13 Ang.slab13 = true := by decide +kernel
theorem slab14_eq : slabEq nv14 Ang.slab14 = true := by decide +kernel
theorem slab15_eq : slabEq nv15 Ang.slab15 = true := by decide +kernel
theorem slab16_eq : slabEq nv16 Ang.slab16 = true := by decide +kernel
theorem slab17_eq : slabEq nv17 Ang.slab17 = true := by decide +kernel
theorem slab18_eq : slabEq nv18 Ang.slab18 = true := by decide +kernel
theorem slab19_eq : slabEq nv19 Ang.slab19 = true := by decide +kernel
theorem slab20_eq : slabEq nv20 Ang.slab20 = true := by decide +kernel
theorem slab21_eq : slabEq nv21 Ang.slab21 = true := by decide +kernel
theorem slab22_eq : slabEq nv22 Ang.slab22 = true := by decide +kernel
theorem slab23_eq : slabEq nv23 Ang.slab23 = true := by decide +kernel
theorem slab24_eq : slabEq nv24 Ang.slab24 = true := by decide +kernel
theorem slab25_eq : slabEq nv25 Ang.slab25 = true := by decide +kernel
/-- everything about the tables in three variables -/
theorem tables_ok :
    (∀ p ∈ [(nd0, hc0), (nd1, hc1), (nd2, hc2), (nd3, hc3), (nd4, hc4), (nd5, hc5), (nd6, hc6), (nd8, hc8), (nd9, hc9), (nd10, hc10), (nd11, hc11), (nd12, hc12), (nd13, hc13), (nd14, hc14), (nd15, hc15), (nd16, hc16), (nd17, hc17), (nd18, hc18), (nd19, hc19), (nd20, hc20), (nd21, hc21), (nd22, hc22), (nd23, hc23), (nd24, hc24)], allJ p.1 (List.drop (p.1.m - 8) strong) p.2 = true) ∧
    (∀ P ∈ weakV, nodeS P strongV = true) ∧ (∀ P ∈ strongV, nodeS P strongV = true ∧ nodeW P strongV weakV = true) ∧
    (∀ p ∈ List.zip (weakV ++ strongV) Ang.slabs, slabEq p.1 p.2 = true) := by
  have sp : ∀ a b : Bool, both a b = true → a = true ∧ b = true := by intro a b h; cases a <;> cases b <;> simp_all [both]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cells0
    · exact cells1
    · exact cells2
    · exact cells3
    · exact cells4
    · exact cells5
    · exact cells6
    · exact cells8
    · exact cells9
    · exact cells10
    · exact cells11
    · exact cells12
    · exact cells13
    · exact cells14
    · exact cells15
    · exact cells16
    · exact cells17
    · exact cells18
    · exact cells19
    · exact cells20
    · exact cells21
    · exact cells22
    · exact cells23
    · exact cells24
  · intro P hP
    simp only [weakV, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (sp _ _ values0).1
    · exact (sp _ _ values1).1
    · exact (sp _ _ values2).1
    · exact (sp _ _ values3).1
    · exact (sp _ _ values4).1
    · exact (sp _ _ values5).1
    · exact (sp _ _ values6).1
    · exact (sp _ _ values7).1
  · intro P hP
    simp only [strongV, List.mem_cons, List.not_mem_nil, or_false] at hP
    rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact sp _ _ values8
    · exact sp _ _ values9
    · exact sp _ _ values10
    · exact sp _ _ values11
    · exact sp _ _ values12
    · exact sp _ _ values13
    · exact sp _ _ values14
    · exact sp _ _ values15
    · exact sp _ _ values16
    · exact sp _ _ values17
    · exact sp _ _ values18
    · exact sp _ _ values19
    · exact sp _ _ values20
    · exact sp _ _ values21
    · exact sp _ _ values22
    · exact sp _ _ values23
    · exact sp _ _ values24
    · exact sp _ _ values25
  · intro p hp
    simp only [weakV, strongV, Ang.slabs, List.cons_append, List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact slab0_eq
    · exact slab1_eq
    · exact slab2_eq
    · exact slab3_eq
    · exact slab4_eq
    · exact slab5_eq
    · exact slab6_eq
    · exact slab7_eq
    · exact slab8_eq
    · exact slab9_eq
    · exact slab10_eq
    · exact slab11_eq
    · exact slab12_eq
    · exact slab13_eq
    · exact slab14_eq
    · exact slab15_eq
    · exact slab16_eq
    · exact slab17_eq
    · exact slab18_eq
    · exact slab19_eq
    · exact slab20_eq
    · exact slab21_eq
    · exact slab22_eq
    · exact slab23_eq
    · exact slab24_eq
    · exact slab25_eq
end
end T24.Nodes
/-- info: 'T24.Nodes.tables_ok' depends on axioms: [propext] -/
#guard_msgs in #print axioms T24.Nodes.tables_ok
