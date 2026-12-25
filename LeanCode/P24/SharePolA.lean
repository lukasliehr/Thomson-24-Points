import T24.Price.Link
import T24.Price.Grid
set_option Elab.async false
set_option maxRecDepth 100000
/-! # Legendre polynomials times `2^14` as integer lists, and a common bound for the entries of the rows -/
namespace P24.Price
open T24.Price (Tb Fa tbs dg)
noncomputable section
/-- `2^14 P_k`, `k = 1..14` -/
def LG : List (List Int) := [
  [0, 16384],
  [-8192, 0, 24576],
  [0, -24576, 0, 40960],
  [6144, 0, -61440, 0, 71680],
  [0, 30720, 0, -143360, 0, 129024],
  [-5120, 0, 107520, 0, -322560, 0, 236544],
  [0, -35840, 0, 322560, 0, -709632, 0, 439296],
  [4480, 0, -161280, 0, 887040, 0, -1537536, 0, 823680],
  [0, 40320, 0, -591360, 0, 2306304, 0, -3294720, 0, 1555840],
  [-4032, 0, 221760, 0, -1921920, 0, 5765760, 0, -7001280, 0, 2956096],
  [0, -44352, 0, 960960, 0, -5765760, 0, 14002560, 0, -14780480, 0, 5643456],
  [3696, 0, -288288, 0, 3603600, 0, -16336320, 0, 33256080, 0, -31039008, 0, 10816624],
  [0, 48048, 0, -1441440, 0, 12252240, 0, -44341440, 0, 77597520, 0, -64899744, 0, 20801200],
  [-3432, 0, 360360, 0, -6126120, 0, 38798760, 0, -116396280, 0, 178474296, 0, -135207800, 0, 40116600]]
/-- value of a list at `2^104` -/
def hz (l : List Int) : Int := l.foldr (fun c s => c + 2^104 * s) 0
theorem PBN_eq : T24.Price.PBN = LG.map fun l => ((-hz l) % (2^2048 : Int)).toNat := by decide +kernel
theorem LG_ok : (LG.all fun l => Nat.ble l.length 15 && l.all fun c => Nat.ble c.natAbs 178474296) = true := by decide +kernel
/-- entry number `i` of the row `r` is at most `8·10^7` in absolute value -/
def entB (r i : Nat) : Bool := (fun d => Nat.ble (2^31 - 80000000) d && Nat.ble d (2^31 + 80000000)) ((r >>> (32 * i)) % 2^32)
def facB (T : Tb) : Bool := Nat.ble T.fac.length 14 && (((List.range T.n).all fun a => Nat.ble (dg T a) 8) && T.fac.all fun x =>
  Nat.ble x.z.length 5 && (Nat.ble x.pq.length 5 && ((x.z.all fun r => (List.range T.n).all fun i => entB r i) && x.pq.all fun r => (List.range (2 * T.n)).all fun i => entB r i)))
theorem facs_ok : (tbs.all facB) = true := by decide +kernel
end
end P24.Price
