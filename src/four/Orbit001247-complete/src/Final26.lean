import Top26
import Proof26_000
import Proof26_001
import Proof26_002
import Proof26_003
import Proof26_004
import Proof26_005
import Proof26_006
import Proof26_007
import Proof26_008
import Proof26_009
import Proof26_010
import Proof26_011
import Proof26_012
import Proof26_013
import Proof26_014
import Proof26_015
import Proof26_016
import Proof26_017
import Proof26_018
import Proof26_019
import Proof26_020
import Proof26_021
import Proof26_022
import Proof26_023
import Proof26_024
import Proof26_025
import Proof26_026
import Proof26_027
import Proof26_028
import Proof26_029
import Proof26_030
import Proof26_031
import Proof26_032
import Proof26_033
import Proof26_034
import Proof26_035
import Proof26_036
import Proof26_037
import Proof26_038
import Proof26_039
import Proof26_040
import Proof26_041
import Proof26_042
import Proof26_043
import Proof26_044
import Proof26_045
import Proof26_046
import Proof26_047
import Proof26_048
import Proof26_049
import Proof26_050
import Proof26_051
import Proof26_052
import Proof26_053
import Proof26_054
import Proof26_055
import Proof26_056
import Proof26_057
import Proof26_058
import Proof26_059
import Proof26_060
import Proof26_061
import Proof26_062
import Proof26_063
import Proof26_064
import Proof26_065
import Proof26_066
import Proof26_067
import Proof26_068
import Proof26_069
import Proof26_070
import Proof26_071
import Proof26_072
import Proof26_073
import Proof26_074
import Proof26_075
import Proof26_076
import Proof26_077
import Proof26_078
import Proof26_079
import Proof26_080
import Proof26_081
import Proof26_082
import Proof26_083
import Proof26_084
import Proof26_085
import Proof26_086
import Proof26_087
import Proof26_088
import Proof26_089
import Proof26_090
import Proof26_091
import Proof26_092
import Proof26_093
import Proof26_094
import Proof26_095
import Proof26_096
import Proof26_097
import Proof26_098
import Proof26_099
import Proof26_100
import Proof26_101
import Proof26_102
import Proof26_103
import Proof26_104
import Proof26_105
import Proof26_106
import Proof26_107
import Proof26_108
import Proof26_109
import Proof26_110
import Proof26_111
import Proof26_112
import Proof26_113
import Proof26_114
import Proof26_115

open SnakePairProgram SnakePairLiteral SnakePairLink SnakePairUnfolded
set_option maxRecDepth 7000
set_option maxHeartbeats 15000000
theorem noUnfoldedPair26 : ¬ SnakeOneCrossing.RootedPair 6 26 24 := by
  apply rooted_pair_of_unfolded
  apply unfolded UnfoldedTop26.covered
  intro t h
  simp only [UnfoldedTop26.top, UnfoldedTop26.subgroup0, UnfoldedTop26.subgroup1,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Unfolded26_0.checked
  · exact Unfolded26_1.checked
  · exact Unfolded26_2.checked
  · exact Unfolded26_3.checked
  · exact Unfolded26_4.checked
  · exact Unfolded26_5.checked
  · exact Unfolded26_6.checked
  · exact Unfolded26_7.checked
  · exact Unfolded26_8.checked
  · exact Unfolded26_9.checked
  · exact Unfolded26_10.checked
  · exact Unfolded26_11.checked
  · exact Unfolded26_12.checked
  · exact Unfolded26_13.checked
  · exact Unfolded26_14.checked
  · exact Unfolded26_15.checked
  · exact Unfolded26_16.checked
  · exact Unfolded26_17.checked
  · exact Unfolded26_18.checked
  · exact Unfolded26_19.checked
  · exact Unfolded26_20.checked
  · exact Unfolded26_21.checked
  · exact Unfolded26_22.checked
  · exact Unfolded26_23.checked
  · exact Unfolded26_24.checked
  · exact Unfolded26_25.checked
  · exact Unfolded26_26.checked
  · exact Unfolded26_27.checked
  · exact Unfolded26_28.checked
  · exact Unfolded26_29.checked
  · exact Unfolded26_30.checked
  · exact Unfolded26_31.checked
  · exact Unfolded26_32.checked
  · exact Unfolded26_33.checked
  · exact Unfolded26_34.checked
  · exact Unfolded26_35.checked
  · exact Unfolded26_36.checked
  · exact Unfolded26_37.checked
  · exact Unfolded26_38.checked
  · exact Unfolded26_39.checked
  · exact Unfolded26_40.checked
  · exact Unfolded26_41.checked
  · exact Unfolded26_42.checked
  · exact Unfolded26_43.checked
  · exact Unfolded26_44.checked
  · exact Unfolded26_45.checked
  · exact Unfolded26_46.checked
  · exact Unfolded26_47.checked
  · exact Unfolded26_48.checked
  · exact Unfolded26_49.checked
  · exact Unfolded26_50.checked
  · exact Unfolded26_51.checked
  · exact Unfolded26_52.checked
  · exact Unfolded26_53.checked
  · exact Unfolded26_54.checked
  · exact Unfolded26_55.checked
  · exact Unfolded26_56.checked
  · exact Unfolded26_57.checked
  · exact Unfolded26_58.checked
  · exact Unfolded26_59.checked
  · exact Unfolded26_60.checked
  · exact Unfolded26_61.checked
  · exact Unfolded26_62.checked
  · exact Unfolded26_63.checked
  · exact Unfolded26_64.checked
  · exact Unfolded26_65.checked
  · exact Unfolded26_66.checked
  · exact Unfolded26_67.checked
  · exact Unfolded26_68.checked
  · exact Unfolded26_69.checked
  · exact Unfolded26_70.checked
  · exact Unfolded26_71.checked
  · exact Unfolded26_72.checked
  · exact Unfolded26_73.checked
  · exact Unfolded26_74.checked
  · exact Unfolded26_75.checked
  · exact Unfolded26_76.checked
  · exact Unfolded26_77.checked
  · exact Unfolded26_78.checked
  · exact Unfolded26_79.checked
  · exact Unfolded26_80.checked
  · exact Unfolded26_81.checked
  · exact Unfolded26_82.checked
  · exact Unfolded26_83.checked
  · exact Unfolded26_84.checked
  · exact Unfolded26_85.checked
  · exact Unfolded26_86.checked
  · exact Unfolded26_87.checked
  · exact Unfolded26_88.checked
  · exact Unfolded26_89.checked
  · exact Unfolded26_90.checked
  · exact Unfolded26_91.checked
  · exact Unfolded26_92.checked
  · exact Unfolded26_93.checked
  · exact Unfolded26_94.checked
  · exact Unfolded26_95.checked
  · exact Unfolded26_96.checked
  · exact Unfolded26_97.checked
  · exact Unfolded26_98.checked
  · exact Unfolded26_99.checked
  · exact Unfolded26_100.checked
  · exact Unfolded26_101.checked
  · exact Unfolded26_102.checked
  · exact Unfolded26_103.checked
  · exact Unfolded26_104.checked
  · exact Unfolded26_105.checked
  · exact Unfolded26_106.checked
  · exact Unfolded26_107.checked
  · exact Unfolded26_108.checked
  · exact Unfolded26_109.checked
  · exact Unfolded26_110.checked
  · exact Unfolded26_111.checked
  · exact Unfolded26_112.checked
  · exact Unfolded26_113.checked
  · exact Unfolded26_114.checked
  · exact Unfolded26_115.checked
#print axioms noUnfoldedPair26
