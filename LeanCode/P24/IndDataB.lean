import P24.IndDataDef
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
set_option Elab.async false
set_option maxRecDepth 100000
namespace P24.Ind
open T24
theorem fin2_0 : Fin2 0 1 := fin2 0 _ ind2_0 (by decide +kernel)
theorem fin2_1 : Fin2 1 2 := fin2 1 _ ind2_1 (by decide +kernel)
theorem fin2_2 : Fin2 2 3 := fin2 2 _ ind2_2 (by decide +kernel)
theorem fin2_3 : Fin2 3 4 := fin2 3 _ ind2_3 (by decide +kernel)
theorem fin2_4 : Fin2 4 5 := fin2 4 _ ind2_4 (by decide +kernel)
theorem fin2_5 : Fin2 5 6 := fin2 5 _ ind2_5 (by decide +kernel)
theorem fin2_6 : Fin2 6 7 := fin2 6 _ ind2_6 (by decide +kernel)
theorem fin2_7 : Fin2 7 8 := fin2 7 _ ind2_7 (by decide +kernel)
theorem fin2_8 : Fin2 8 9 := fin2 8 _ ind2_8 (by decide +kernel)
theorem fin2_9 : Fin2 9 10 := fin2 9 _ ind2_9 (by decide +kernel)
theorem fin2_10 : Fin2 10 11 := fin2 10 _ ind2_10 (by decide +kernel)
theorem fin2_11 : Fin2 11 12 := fin2 11 _ ind2_11 (by decide +kernel)
theorem fin2_12 : Fin2 12 13 := fin2 12 _ ind2_12 (by decide +kernel)
theorem fin2_13 : Fin2 13 14 := fin2 13 _ ind2_13 (by decide +kernel)
theorem fin2_14 : Fin2 14 15 := fin2 14 _ ind2_14 (by decide +kernel)
theorem fin2_15 : Fin2 15 16 := fin2 15 _ ind2_15 (by decide +kernel)
theorem fin2_16 : Fin2 16 17 := fin2 16 _ ind2_16 (by decide +kernel)
theorem fin2_17 : Fin2 17 18 := fin2 17 _ ind2_17 (by decide +kernel)
theorem fin2_18 : Fin2 18 19 := fin2 18 _ ind2_18 (by decide +kernel)
theorem fin2_19 : Fin2 19 20 := fin2 19 _ ind2_19 (by decide +kernel)
theorem fin2_20 : Fin2 20 21 := fin2 20 _ ind2_20 (by decide +kernel)
theorem fin2_21 : Fin2 21 22 := fin2 21 _ ind2_21 (by decide +kernel)
theorem fin2_22 : Fin2 22 23 := fin2 22 _ ind2_22 (by decide +kernel)
theorem fin2_23 : Fin2 23 24 := fin2 23 _ ind2_23 (by decide +kernel)
theorem fin2_24 : Fin2 24 25 := fin2 24 _ ind2_24 (by decide +kernel)
theorem fin2_25 : Fin2 25 26 := fin2 25 _ ind2_25 (by decide +kernel)
theorem fin2_26 : Fin2 26 27 := fin2 26 _ ind2_26 (by decide +kernel)
theorem fin2_27 : Fin2 27 28 := fin2 27 _ ind2_27 (by decide +kernel)
theorem fin2_28 : Fin2 28 29 := fin2 28 _ ind2_28 (by decide +kernel)
theorem fin2_29 : Fin2 29 30 := fin2 29 _ ind2_29 (by decide +kernel)
theorem fin2_30 : Fin2 30 31 := fin2 30 _ ind2_30 (by decide +kernel)
theorem fin2_31 : Fin2 31 32 := fin2 31 _ ind2_31 (by decide +kernel)
theorem datab : Fin2 0 32 :=
 (fin2_0).trans <|
 (fin2_1).trans <|
 (fin2_2).trans <|
 (fin2_3).trans <|
 (fin2_4).trans <|
 (fin2_5).trans <|
 (fin2_6).trans <|
 (fin2_7).trans <|
 (fin2_8).trans <|
 (fin2_9).trans <|
 (fin2_10).trans <|
 (fin2_11).trans <|
 (fin2_12).trans <|
 (fin2_13).trans <|
 (fin2_14).trans <|
 (fin2_15).trans <|
 (fin2_16).trans <|
 (fin2_17).trans <|
 (fin2_18).trans <|
 (fin2_19).trans <|
 (fin2_20).trans <|
 (fin2_21).trans <|
 (fin2_22).trans <|
 (fin2_23).trans <|
 (fin2_24).trans <|
 (fin2_25).trans <|
 (fin2_26).trans <|
 (fin2_27).trans <|
 (fin2_28).trans <|
 (fin2_29).trans <|
 (fin2_30).trans <|
 fin2_31
end P24.Ind
