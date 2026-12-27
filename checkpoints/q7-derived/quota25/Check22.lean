import C22_0
import C22_1
import C22_2
import C22_3
import C22_4
import C22_5
import C22_6
import C22_7
import C22_8
import C22_9
import C22_10
import C22_11
import C22_12
import C22_13
import C22_14
import C22_15
import C22_16
import C22_17
import C22_18
import C22_19
import C22_20
import C22_21
import C22_22
import C22_23
import C22_24
import C22_25
import C22_26
import C22_27
import C22_28
import C22_29
import C22_30
import C22_31
import C22_32
import C22_33
import C22_34
import C22_35
import C22_36
import C22_37
import C22_38
import C22_39
import C22_40
import C22_41
import C22_42
import C22_43
import C22_44
import C22_45
import C22_46
import C22_47
import C22_48
import C22_49
import C22_50
import C22_51
import C22_52
import C22_53
import C22_54
import C22_55
import C22_56
import C22_57
import C22_58
import C22_59
import C22_60
import C22_61
import C22_62
import C22_63
import C22_64
import C22_65
import C22_66
import C22_67
import C22_68
import C22_69
import C22_70
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
private theorem joinRows22 {l r : List Item}
    (a : l.all (routeTest 22)) (b : r.all (routeTest 22)) :
    (l ++ r).all (routeTest 22) := by
  rw [List.all_append, a, b]
  rfl

theorem pass22 : rows22.all (routeTest 22) :=
  (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 (joinRows22 ok22_0 ok22_1) ok22_2) ok22_3) ok22_4) ok22_5) ok22_6) ok22_7) ok22_8) ok22_9) ok22_10) ok22_11) ok22_12) ok22_13) ok22_14) ok22_15) ok22_16) ok22_17) ok22_18) ok22_19) ok22_20) ok22_21) ok22_22) ok22_23) ok22_24) ok22_25) ok22_26) ok22_27) ok22_28) ok22_29) ok22_30) ok22_31) ok22_32) ok22_33) ok22_34) ok22_35) ok22_36) ok22_37) ok22_38) ok22_39) ok22_40) ok22_41) ok22_42) ok22_43) ok22_44) ok22_45) ok22_46) ok22_47) ok22_48) ok22_49) ok22_50) ok22_51) ok22_52) ok22_53) ok22_54) ok22_55) ok22_56) ok22_57) ok22_58) ok22_59) ok22_60) ok22_61) ok22_62) ok22_63) ok22_64) ok22_65) ok22_66) ok22_67) ok22_68) ok22_69) ok22_70)
#print axioms pass22
end Q6TwoAxis.Mid25
