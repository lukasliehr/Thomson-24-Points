import T24.Walk.W000
import T24.Walk.W001
import T24.Walk.W002
import T24.Walk.W003
import T24.Walk.W004
import T24.Walk.W005
import T24.Walk.W006
import T24.Walk.W007
import T24.Walk.W008
import T24.Walk.W009
import T24.Walk.W010
import T24.Walk.W011
import T24.Walk.W012
import T24.Walk.W013
import T24.Walk.W014
import T24.Walk.W015
import T24.Walk.W016
import T24.Walk.W017
import T24.Walk.W018
import T24.Walk.W019
import T24.Walk.W020
import T24.Walk.W021
import T24.Walk.W022
import T24.Walk.W023
import T24.Walk.W024
import T24.Walk.W025
import T24.Walk.W026
import T24.Walk.W027
import T24.Walk.W028
import T24.Walk.W029
import T24.Walk.W030
import T24.Walk.W031
import T24.Walk.W032
import T24.Walk.W033
import T24.Walk.W034
import T24.Walk.W035
import T24.Walk.W036
import T24.Walk.W037
import T24.Walk.W038
import T24.Walk.W039
import T24.Walk.W040
import T24.Walk.W041
import T24.Walk.W042
import T24.Walk.W043
import T24.Walk.W044
import T24.Walk.W045
import T24.Walk.W046
import T24.Ind.A000
import T24.Ind.A001
import T24.Ind.A002
import T24.Ind.A003
import T24.Ind.A004
import T24.Ind.A005
import T24.Ind.A006
import T24.Ind.A007
import T24.Ind.A008
import T24.Ind.A009
import T24.Ind.A010
import T24.Ind.A011
import T24.Ind.A012
import T24.Ind.A013
import T24.Ind.A014
import T24.Ind.A015
import T24.Ind.A016
import T24.Ind.A017
import T24.Ind.A018
import T24.Ind.A019
import T24.Ind.A020
import T24.Ind.A021
import T24.Ind.A022
import T24.Ind.A023
import T24.Ind.A024
import T24.Ind.A025
import T24.Ind.A026
import T24.Ind.A027
import T24.Ind.A028
import T24.Ind.A029
import T24.Ind.A030
import T24.Ind.A031
import T24.Ind.A032
import T24.Ind.A033
import T24.Ind.A034
import T24.Ind.A035
import T24.Ind.A036
import T24.Ind.A037
import T24.Ind.A038
import T24.Ind.A039
import T24.Ind.A040
import T24.Ind.A041
import T24.Ind.A042
import T24.Ind.A043
import T24.Ind.A044
import T24.Ind.A045
import T24.Ind.A046
import T24.Ind.A047
import T24.Ind.A048
import T24.Ind.A049
import T24.Ind.A050
import T24.Ind.A051
import T24.Ind.A052
import T24.Ind.A053
import T24.Ind.A054
import T24.Ind.A055
import T24.Ind.A056
import T24.Ind.A057
import T24.Ind.A058
import T24.Ind.A059
import T24.Ind.A060
import T24.Ind.A061
import T24.Ind.A062
import T24.Ind.A063
import T24.Ind.A064
import T24.Ind.A065
import T24.Ind.A066
import T24.Ind.A067
import T24.Ind.A068
import T24.Ind.A069
import T24.Ind.A070
import T24.Ind.A071
import T24.Ind.A072
import T24.Ind.A073
import T24.Ind.A074
import T24.Ind.A075
import T24.Ind.A076
import T24.Ind.A077
import T24.Ind.A078
import T24.Ind.A079
import T24.Ind.A080
import T24.Ind.A081
import T24.Ind.A082
import T24.Ind.A083
import T24.Ind.A084
import T24.Ind.A085
import T24.Ind.A086
import T24.Ind.A087
import T24.Ind.A088
import T24.Ind.A089
import T24.Ind.A090
import T24.Ind.A091
import T24.Ind.A092
import T24.Ind.A093
import T24.Ind.A094
import T24.Ind.A095
import T24.Ind.A096
import T24.Ind.A097
import T24.Ind.A098
import T24.Ind.A099
import T24.Ind.A100
import T24.Ind.A101
import T24.Ind.A102
import T24.Ind.A103
import T24.Ind.A104
import T24.Ind.A105
import T24.Ind.A106
import T24.Ind.A107
import T24.Ind.A108
import T24.Ind.A109
import T24.Ind.A110
import T24.Ind.A111
import T24.Ind.A112
import T24.Ind.A113
import T24.Ind.A114
import T24.Ind.A115
import T24.Ind.A116
import T24.Ind.A117
import T24.Ind.A118
import T24.Ind.A119
import T24.Ind.A120
import T24.Ind.A121
import T24.Ind.A122
import T24.Ind.A123
import T24.Ind.A124
import T24.Ind.A125
import T24.Ind.A126
import T24.Ind.A127
import T24.Ind.A128
import T24.Ind.A129
import T24.Ind.A130
import T24.Ind.B000
import T24.Ind.B001
import T24.Ind.B002
import T24.Ind.B003
import T24.Ind.B004
import T24.Ind.B005
import T24.Ind.B006
import T24.Ind.B007
import T24.Ind.B008
import T24.Ind.B009
import T24.Ind.B010
import T24.Classes
import T24.Tables
set_option Elab.async false
set_option maxRecDepth 100000
/-!
Collection of the finite checks: the traversal, the individual certificates and the class bounds.
Every statement is proved by evaluation in the kernel; `#guard_msgs` makes the build fail if any other axiom is used.
-/
namespace T24

/-! ### The traversal -/

/-- **Traversal.**  For each of the 6689 registered graphs the traversal below it succeeds with some hint stream. -/
theorem roots_traversed : ∀ i, i < 6689 → ∃ h : List Nat, rootGood (rootAt i) h = 1 := fun i hi =>
  ((w0).trans
 ((w1).trans
 ((w2).trans
 ((w3).trans
 ((w4).trans
 ((w5).trans
 ((w6).trans
 ((w7).trans
 ((w8).trans
 ((w9).trans
 ((w10).trans
 ((w11).trans
 ((w12).trans
 ((w13).trans
 ((w14).trans
 ((w15).trans
 ((w16).trans
 ((w17).trans
 ((w18).trans
 ((w19).trans
 ((w20).trans
 ((w21).trans
 ((w22).trans
 ((w23).trans
 ((w24).trans
 ((w25).trans
 ((w26).trans
 ((w27).trans
 ((w28).trans
 ((w29).trans
 ((w30).trans
 ((w31).trans
 ((w32).trans
 ((w33).trans
 ((w34).trans
 ((w35).trans
 ((w36).trans
 ((w37).trans
 ((w38).trans
 ((w39).trans
 ((w40).trans
 ((w41).trans
 ((w42).trans
 ((w43).trans
 ((w44).trans
 ((w45).trans
 (w46))))))))))))))))))))))))))))))))))))))))))))))
   : Goods 0 6689) i (Nat.zero_le i) hi
/-- The traversal starts from the octahedron: `i` and `j` are adjacent unless `{i, j}` is one of `{0,1}, {2,3}, {4,5}`. -/
theorem root_zero : rootAt 0 = 0xf0000000f00000033000000330000003c0000003c := by decide +kernel

/-! ### Individual certificates -/

/-- The places without a certificate of format 1 are the 1022 graphs of `fine`, the 156 graphs of `angular`, and the unused places at the end. -/
theorem skips_exact : flat skips 0 = merge2 2000 fine.flatten angular ++ [33530, 33531, 33532, 33533, 33534, 33535] := by decide +kernel
theorem fine_length : fine.length = 32 := by decide +kernel
theorem fine_flatten_length : fine.flatten.length = 1022 := by decide +kernel
theorem angular_length : angular.length = 156 := by decide +kernel
theorem fine_le (c : Nat) : (fineAt c).length ≤ 32 := by
  have h : ∀ l ∈ fine, l.length ≤ 32 := by decide +kernel
  have g : ∀ (l : List (List Nat)) (c : Nat), (∀ x ∈ l, x.length ≤ 32) → (nthL l c).length ≤ 32 := by
    intro l; induction l with
    | nil => intro c _; exact Nat.zero_le _
    | cons a l ih => intro c h; cases c with
      | zero => exact h a (List.mem_cons_self ..)
      | succ c => exact ih c (fun x hx => h x (List.mem_cons_of_mem _ hx))
  exact g fine c h
/-- **Individual certificates.**  Each of the 33530 listed graphs of order 24 passes a certificate, except the 156 graphs in `angular`. -/
theorem keys_certified : ∀ i, i < 33530 → Certified (keyAt i) ∨ i ∈ angular :=
  certified_of 33530 1048 32 [33530, 33531, 33532, 33533, 33534, 33535]
   ((a0).trans
 ((a1).trans
 ((a2).trans
 ((a3).trans
 ((a4).trans
 ((a5).trans
 ((a6).trans
 ((a7).trans
 ((a8).trans
 ((a9).trans
 ((a10).trans
 ((a11).trans
 ((a12).trans
 ((a13).trans
 ((a14).trans
 ((a15).trans
 ((a16).trans
 ((a17).trans
 ((a18).trans
 ((a19).trans
 ((a20).trans
 ((a21).trans
 ((a22).trans
 ((a23).trans
 ((a24).trans
 ((a25).trans
 ((a26).trans
 ((a27).trans
 ((a28).trans
 ((a29).trans
 ((a30).trans
 ((a31).trans
 ((a32).trans
 ((a33).trans
 ((a34).trans
 ((a35).trans
 ((a36).trans
 ((a37).trans
 ((a38).trans
 ((a39).trans
 ((a40).trans
 ((a41).trans
 ((a42).trans
 ((a43).trans
 ((a44).trans
 ((a45).trans
 ((a46).trans
 ((a47).trans
 ((a48).trans
 ((a49).trans
 ((a50).trans
 ((a51).trans
 ((a52).trans
 ((a53).trans
 ((a54).trans
 ((a55).trans
 ((a56).trans
 ((a57).trans
 ((a58).trans
 ((a59).trans
 ((a60).trans
 ((a61).trans
 ((a62).trans
 ((a63).trans
 ((a64).trans
 ((a65).trans
 ((a66).trans
 ((a67).trans
 ((a68).trans
 ((a69).trans
 ((a70).trans
 ((a71).trans
 ((a72).trans
 ((a73).trans
 ((a74).trans
 ((a75).trans
 ((a76).trans
 ((a77).trans
 ((a78).trans
 ((a79).trans
 ((a80).trans
 ((a81).trans
 ((a82).trans
 ((a83).trans
 ((a84).trans
 ((a85).trans
 ((a86).trans
 ((a87).trans
 ((a88).trans
 ((a89).trans
 ((a90).trans
 ((a91).trans
 ((a92).trans
 ((a93).trans
 ((a94).trans
 ((a95).trans
 ((a96).trans
 ((a97).trans
 ((a98).trans
 ((a99).trans
 ((a100).trans
 ((a101).trans
 ((a102).trans
 ((a103).trans
 ((a104).trans
 ((a105).trans
 ((a106).trans
 ((a107).trans
 ((a108).trans
 ((a109).trans
 ((a110).trans
 ((a111).trans
 ((a112).trans
 ((a113).trans
 ((a114).trans
 ((a115).trans
 ((a116).trans
 ((a117).trans
 ((a118).trans
 ((a119).trans
 ((a120).trans
 ((a121).trans
 ((a122).trans
 ((a123).trans
 ((a124).trans
 ((a125).trans
 ((a126).trans
 ((a127).trans
 ((a128).trans
 ((a129).trans
 (a130)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
   ((b0).trans
 ((b1).trans
 ((b2).trans
 ((b3).trans
 ((b4).trans
 ((b5).trans
 ((b6).trans
 ((b7).trans
 ((b8).trans
 ((b9).trans
 (b10)))))))))))
   (by decide) fine_length fine_le skips_exact (by decide)

/-! ### Class bounds -/

/-- **Class bounds.**  For all numbers `n4`, `n7` of vertices of degree 4 and 7 that can occur with `n7 ≥ 2` (the numbers `12 - 2 n4 + n7`
and `12 + n4 - 2 n7` of vertices of degree 5 and 6 are nonnegative), and all numbers `e` of adjacent pairs of degree 7, there is a
certificate that passes `clsOK`: for the class `(n4, n7, e)` if the class is open, and independent of `e` if it is closed. -/
theorem classes_certified (n4 n7 e : Nat) (h7 : 2 ≤ n7) (h5 : 2 * n4 ≤ 12 + n7) (h6 : 2 * n7 ≤ 12 + n4) (he : 2 * e ≤ n7 * (n7 - 1)) :
    ∃ c, c ∈ classes ∧ clsOK c ≠ 0 ∧ c.n4 = n4 ∧ c.n7 = n7 ∧ (isOpen n4 n7 = 0 → c.ep = 0 ∧ c.em = 0) ∧ (isOpen n4 n7 ≠ 0 → c.e = e) :=
  classes_of classes_ok classes_complete n4 n7 e h7 h5 h6 he

/-! ### Everything in one statement -/

/-- All finite checks of the three parts. -/
theorem finite_checks :
    (rootAt 0 = 0xf0000000f00000033000000330000003c0000003c ∧ ∀ i, i < 6689 → ∃ h : List Nat, rootGood (rootAt i) h = 1) ∧
    (∀ i, i < 33530 → Certified (keyAt i) ∨ i ∈ angular) ∧ angular.length = 156 ∧
    (∀ n4 n7 e : Nat, 2 ≤ n7 → 2 * n4 ≤ 12 + n7 → 2 * n7 ≤ 12 + n4 → 2 * e ≤ n7 * (n7 - 1) →
      ∃ c, c ∈ classes ∧ clsOK c ≠ 0 ∧ c.n4 = n4 ∧ c.n7 = n7 ∧ (isOpen n4 n7 = 0 → c.ep = 0 ∧ c.em = 0) ∧ (isOpen n4 n7 ≠ 0 → c.e = e)) ∧
    (∀ i, (rootAt i = 0 ↔ 6689 ≤ i) ∧ isGraph (rootAt i) ≠ 0) ∧ (∀ i, (keyAt i = 0 ↔ 33530 ≤ i) ∧ isGraph (keyAt i) ≠ 0) ∧
    (∀ c, c ∈ classes → fits c ≠ 0) ∧
    (∀ n4 n7 e q : Nat, n4 < 16 → 2 ≤ n7 → n7 < 4 → e < 4 → q < 48 → has (cls n4 n7 e) q ≠ 0 → rule n7 e q) :=
  ⟨⟨root_zero, roots_traversed⟩, keys_certified, angular_length, classes_certified, roots_table, keys_table, classes_table, patterns_table⟩

/-- info: 'T24.finite_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms finite_checks
end T24
