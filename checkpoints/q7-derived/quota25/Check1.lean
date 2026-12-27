import C1_0
import C1_1
import C1_2
import C1_3
import C1_4
import C1_5
import C1_6
import C1_7
import C1_8
import C1_9
import C1_10
import C1_11
import C1_12
import C1_13
import C1_14
import C1_15
import C1_16
import C1_17
import C1_18
import C1_19
import C1_20
import C1_21
import C1_22
import C1_23
import C1_24
import C1_25
import C1_26
import C1_27
import C1_28
import C1_29
import C1_30
import C1_31
import C1_32
import C1_33
import C1_34
import C1_35
import C1_36
import C1_37
import C1_38
import C1_39
import C1_40
import C1_41
import C1_42
import C1_43
import C1_44
import C1_45
import C1_46
import C1_47
import C1_48
import C1_49
import C1_50
import C1_51
import C1_52
import C1_53
import C1_54
import C1_55
import C1_56
import C1_57
import C1_58
import C1_59
import C1_60
import C1_61
import C1_62
import C1_63
import C1_64
import C1_65
import C1_66
import C1_67
import C1_68
import C1_69
import C1_70
import C1_71
import C1_72
import C1_73
import C1_74
import C1_75
import C1_76
import C1_77
import C1_78
import C1_79
import C1_80
import C1_81
import C1_82
import C1_83
import C1_84
import C1_85
import C1_86
import C1_87
import C1_88
import C1_89
import C1_90
import C1_91
import C1_92
namespace Q6TwoAxis.Mid25
open Cert26.L.Pair25
set_option maxRecDepth 30000
set_option maxHeartbeats 120000000
private theorem joinRows1 {l r : List Item}
    (a : l.all (routeTest 1)) (b : r.all (routeTest 1)) :
    (l ++ r).all (routeTest 1) := by
  rw [List.all_append, a, b]
  rfl

theorem pass1 : rows1.all (routeTest 1) :=
  (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 (joinRows1 ok1_0 ok1_1) ok1_2) ok1_3) ok1_4) ok1_5) ok1_6) ok1_7) ok1_8) ok1_9) ok1_10) ok1_11) ok1_12) ok1_13) ok1_14) ok1_15) ok1_16) ok1_17) ok1_18) ok1_19) ok1_20) ok1_21) ok1_22) ok1_23) ok1_24) ok1_25) ok1_26) ok1_27) ok1_28) ok1_29) ok1_30) ok1_31) ok1_32) ok1_33) ok1_34) ok1_35) ok1_36) ok1_37) ok1_38) ok1_39) ok1_40) ok1_41) ok1_42) ok1_43) ok1_44) ok1_45) ok1_46) ok1_47) ok1_48) ok1_49) ok1_50) ok1_51) ok1_52) ok1_53) ok1_54) ok1_55) ok1_56) ok1_57) ok1_58) ok1_59) ok1_60) ok1_61) ok1_62) ok1_63) ok1_64) ok1_65) ok1_66) ok1_67) ok1_68) ok1_69) ok1_70) ok1_71) ok1_72) ok1_73) ok1_74) ok1_75) ok1_76) ok1_77) ok1_78) ok1_79) ok1_80) ok1_81) ok1_82) ok1_83) ok1_84) ok1_85) ok1_86) ok1_87) ok1_88) ok1_89) ok1_90) ok1_91) ok1_92)
#print axioms pass1
end Q6TwoAxis.Mid25
