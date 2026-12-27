import Top25
import Proof25_000
import Proof25_001
import Proof25_002
import Proof25_003
import Proof25_004
import Proof25_005
import Proof25_006
import Proof25_007
import Proof25_008
import Proof25_009
import Proof25_010
import Proof25_011
import Proof25_012
import Proof25_013
import Proof25_014
import Proof25_015
import Proof25_016
import Proof25_017
import Proof25_018
import Proof25_019
import Proof25_020
import Proof25_021
import Proof25_022
import Proof25_023
import Proof25_024
import Proof25_025
import Proof25_026
import Proof25_027
import Proof25_028
import Proof25_029
import Proof25_030
import Proof25_031
import Proof25_032
import Proof25_033
import Proof25_034
import Proof25_035
import Proof25_036
import Proof25_037
import Proof25_038
import Proof25_039
import Proof25_040
import Proof25_041
import Proof25_042
import Proof25_043
import Proof25_044
import Proof25_045
import Proof25_046
import Proof25_047
import Proof25_048
import Proof25_049
import Proof25_050
import Proof25_051
import Proof25_052
import Proof25_053
import Proof25_054
import Proof25_055
import Proof25_056
import Proof25_057
import Proof25_058
import Proof25_059
import Proof25_060
import Proof25_061
import Proof25_062
import Proof25_063
import Proof25_064
import Proof25_065
import Proof25_066
import Proof25_067
import Proof25_068
import Proof25_069
import Proof25_070
import Proof25_071
import Proof25_072
import Proof25_073
import Proof25_074
import Proof25_075
import Proof25_076
import Proof25_077
import Proof25_078
import Proof25_079
import Proof25_080
import Proof25_081
import Proof25_082
import Proof25_083
import Proof25_084
import Proof25_085
import Proof25_086
import Proof25_087
import Proof25_088
import Proof25_089
import Proof25_090
import Proof25_091
import Proof25_092
import Proof25_093
import Proof25_094
import Proof25_095
import Proof25_096
import Proof25_097
import Proof25_098
import Proof25_099
import Proof25_100
import Proof25_101
import Proof25_102
import Proof25_103
import Proof25_104
import Proof25_105
import Proof25_106
import Proof25_107
import Proof25_108
import Proof25_109
import Proof25_110
import Proof25_111
import Proof25_112
import Proof25_113
import Proof25_114
import Proof25_115

open SnakePairProgram SnakePairLiteral SnakePairLink SnakePairUnfolded
set_option maxRecDepth 7000
set_option maxHeartbeats 15000000
theorem noUnfoldedPair25 : ¬ SnakeOneCrossing.RootedPair 6 25 25 := by
  apply rooted_pair_of_unfolded
  apply unfolded UnfoldedTop25.covered
  intro t h
  simp only [UnfoldedTop25.top, UnfoldedTop25.subgroup0, UnfoldedTop25.subgroup1,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Unfolded25_0.checked
  · exact Unfolded25_1.checked
  · exact Unfolded25_2.checked
  · exact Unfolded25_3.checked
  · exact Unfolded25_4.checked
  · exact Unfolded25_5.checked
  · exact Unfolded25_6.checked
  · exact Unfolded25_7.checked
  · exact Unfolded25_8.checked
  · exact Unfolded25_9.checked
  · exact Unfolded25_10.checked
  · exact Unfolded25_11.checked
  · exact Unfolded25_12.checked
  · exact Unfolded25_13.checked
  · exact Unfolded25_14.checked
  · exact Unfolded25_15.checked
  · exact Unfolded25_16.checked
  · exact Unfolded25_17.checked
  · exact Unfolded25_18.checked
  · exact Unfolded25_19.checked
  · exact Unfolded25_20.checked
  · exact Unfolded25_21.checked
  · exact Unfolded25_22.checked
  · exact Unfolded25_23.checked
  · exact Unfolded25_24.checked
  · exact Unfolded25_25.checked
  · exact Unfolded25_26.checked
  · exact Unfolded25_27.checked
  · exact Unfolded25_28.checked
  · exact Unfolded25_29.checked
  · exact Unfolded25_30.checked
  · exact Unfolded25_31.checked
  · exact Unfolded25_32.checked
  · exact Unfolded25_33.checked
  · exact Unfolded25_34.checked
  · exact Unfolded25_35.checked
  · exact Unfolded25_36.checked
  · exact Unfolded25_37.checked
  · exact Unfolded25_38.checked
  · exact Unfolded25_39.checked
  · exact Unfolded25_40.checked
  · exact Unfolded25_41.checked
  · exact Unfolded25_42.checked
  · exact Unfolded25_43.checked
  · exact Unfolded25_44.checked
  · exact Unfolded25_45.checked
  · exact Unfolded25_46.checked
  · exact Unfolded25_47.checked
  · exact Unfolded25_48.checked
  · exact Unfolded25_49.checked
  · exact Unfolded25_50.checked
  · exact Unfolded25_51.checked
  · exact Unfolded25_52.checked
  · exact Unfolded25_53.checked
  · exact Unfolded25_54.checked
  · exact Unfolded25_55.checked
  · exact Unfolded25_56.checked
  · exact Unfolded25_57.checked
  · exact Unfolded25_58.checked
  · exact Unfolded25_59.checked
  · exact Unfolded25_60.checked
  · exact Unfolded25_61.checked
  · exact Unfolded25_62.checked
  · exact Unfolded25_63.checked
  · exact Unfolded25_64.checked
  · exact Unfolded25_65.checked
  · exact Unfolded25_66.checked
  · exact Unfolded25_67.checked
  · exact Unfolded25_68.checked
  · exact Unfolded25_69.checked
  · exact Unfolded25_70.checked
  · exact Unfolded25_71.checked
  · exact Unfolded25_72.checked
  · exact Unfolded25_73.checked
  · exact Unfolded25_74.checked
  · exact Unfolded25_75.checked
  · exact Unfolded25_76.checked
  · exact Unfolded25_77.checked
  · exact Unfolded25_78.checked
  · exact Unfolded25_79.checked
  · exact Unfolded25_80.checked
  · exact Unfolded25_81.checked
  · exact Unfolded25_82.checked
  · exact Unfolded25_83.checked
  · exact Unfolded25_84.checked
  · exact Unfolded25_85.checked
  · exact Unfolded25_86.checked
  · exact Unfolded25_87.checked
  · exact Unfolded25_88.checked
  · exact Unfolded25_89.checked
  · exact Unfolded25_90.checked
  · exact Unfolded25_91.checked
  · exact Unfolded25_92.checked
  · exact Unfolded25_93.checked
  · exact Unfolded25_94.checked
  · exact Unfolded25_95.checked
  · exact Unfolded25_96.checked
  · exact Unfolded25_97.checked
  · exact Unfolded25_98.checked
  · exact Unfolded25_99.checked
  · exact Unfolded25_100.checked
  · exact Unfolded25_101.checked
  · exact Unfolded25_102.checked
  · exact Unfolded25_103.checked
  · exact Unfolded25_104.checked
  · exact Unfolded25_105.checked
  · exact Unfolded25_106.checked
  · exact Unfolded25_107.checked
  · exact Unfolded25_108.checked
  · exact Unfolded25_109.checked
  · exact Unfolded25_110.checked
  · exact Unfolded25_111.checked
  · exact Unfolded25_112.checked
  · exact Unfolded25_113.checked
  · exact Unfolded25_114.checked
  · exact Unfolded25_115.checked
#print axioms noUnfoldedPair25
