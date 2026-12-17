import Top27
import Proof27_000
import Proof27_001
import Proof27_002
import Proof27_003
import Proof27_004
import Proof27_005
import Proof27_006
import Proof27_007
import Proof27_008
import Proof27_009
import Proof27_010
import Proof27_011
import Proof27_012
import Proof27_013
import Proof27_014
import Proof27_015
import Proof27_016
import Proof27_017
import Proof27_018
import Proof27_019
import Proof27_020
import Proof27_021
import Proof27_022
import Proof27_023
import Proof27_024
import Proof27_025
import Proof27_026
import Proof27_027
import Proof27_028
import Proof27_029
import Proof27_030
import Proof27_031
import Proof27_032
import Proof27_033
import Proof27_034
import Proof27_035
import Proof27_036
import Proof27_037
import Proof27_038
import Proof27_039
import Proof27_040
import Proof27_041
import Proof27_042
import Proof27_043
import Proof27_044
import Proof27_045
import Proof27_046
import Proof27_047
import Proof27_048
import Proof27_049
import Proof27_050
import Proof27_051
import Proof27_052
import Proof27_053
import Proof27_054
import Proof27_055
import Proof27_056
import Proof27_057
import Proof27_058
import Proof27_059
import Proof27_060
import Proof27_061
import Proof27_062
import Proof27_063
import Proof27_064
import Proof27_065
import Proof27_066
import Proof27_067
import Proof27_068
import Proof27_069
import Proof27_070
import Proof27_071
import Proof27_072
import Proof27_073
import Proof27_074
import Proof27_075
import Proof27_076
import Proof27_077
import Proof27_078
import Proof27_079
import Proof27_080
import Proof27_081
import Proof27_082
import Proof27_083
import Proof27_084
import Proof27_085
import Proof27_086
import Proof27_087
import Proof27_088
import Proof27_089
import Proof27_090
import Proof27_091
import Proof27_092
import Proof27_093
import Proof27_094
import Proof27_095
import Proof27_096
import Proof27_097
import Proof27_098
import Proof27_099
import Proof27_100
import Proof27_101
import Proof27_102
import Proof27_103
import Proof27_104
import Proof27_105
import Proof27_106
import Proof27_107
import Proof27_108
import Proof27_109
import Proof27_110
import Proof27_111
import Proof27_112
import Proof27_113
import Proof27_114
import Proof27_115

open SnakePairProgram SnakePairLiteral SnakePairLink SnakePairUnfolded
set_option maxRecDepth 7000
set_option maxHeartbeats 15000000
theorem noUnfoldedPair27 : ¬ SnakeOneCrossing.RootedPair 6 27 0 := by
  apply rooted_pair_of_unfolded
  apply unfolded UnfoldedTop27.covered
  intro t h
  simp only [UnfoldedTop27.top, UnfoldedTop27.subgroup0, UnfoldedTop27.subgroup1,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Unfolded27_0.checked
  · exact Unfolded27_1.checked
  · exact Unfolded27_2.checked
  · exact Unfolded27_3.checked
  · exact Unfolded27_4.checked
  · exact Unfolded27_5.checked
  · exact Unfolded27_6.checked
  · exact Unfolded27_7.checked
  · exact Unfolded27_8.checked
  · exact Unfolded27_9.checked
  · exact Unfolded27_10.checked
  · exact Unfolded27_11.checked
  · exact Unfolded27_12.checked
  · exact Unfolded27_13.checked
  · exact Unfolded27_14.checked
  · exact Unfolded27_15.checked
  · exact Unfolded27_16.checked
  · exact Unfolded27_17.checked
  · exact Unfolded27_18.checked
  · exact Unfolded27_19.checked
  · exact Unfolded27_20.checked
  · exact Unfolded27_21.checked
  · exact Unfolded27_22.checked
  · exact Unfolded27_23.checked
  · exact Unfolded27_24.checked
  · exact Unfolded27_25.checked
  · exact Unfolded27_26.checked
  · exact Unfolded27_27.checked
  · exact Unfolded27_28.checked
  · exact Unfolded27_29.checked
  · exact Unfolded27_30.checked
  · exact Unfolded27_31.checked
  · exact Unfolded27_32.checked
  · exact Unfolded27_33.checked
  · exact Unfolded27_34.checked
  · exact Unfolded27_35.checked
  · exact Unfolded27_36.checked
  · exact Unfolded27_37.checked
  · exact Unfolded27_38.checked
  · exact Unfolded27_39.checked
  · exact Unfolded27_40.checked
  · exact Unfolded27_41.checked
  · exact Unfolded27_42.checked
  · exact Unfolded27_43.checked
  · exact Unfolded27_44.checked
  · exact Unfolded27_45.checked
  · exact Unfolded27_46.checked
  · exact Unfolded27_47.checked
  · exact Unfolded27_48.checked
  · exact Unfolded27_49.checked
  · exact Unfolded27_50.checked
  · exact Unfolded27_51.checked
  · exact Unfolded27_52.checked
  · exact Unfolded27_53.checked
  · exact Unfolded27_54.checked
  · exact Unfolded27_55.checked
  · exact Unfolded27_56.checked
  · exact Unfolded27_57.checked
  · exact Unfolded27_58.checked
  · exact Unfolded27_59.checked
  · exact Unfolded27_60.checked
  · exact Unfolded27_61.checked
  · exact Unfolded27_62.checked
  · exact Unfolded27_63.checked
  · exact Unfolded27_64.checked
  · exact Unfolded27_65.checked
  · exact Unfolded27_66.checked
  · exact Unfolded27_67.checked
  · exact Unfolded27_68.checked
  · exact Unfolded27_69.checked
  · exact Unfolded27_70.checked
  · exact Unfolded27_71.checked
  · exact Unfolded27_72.checked
  · exact Unfolded27_73.checked
  · exact Unfolded27_74.checked
  · exact Unfolded27_75.checked
  · exact Unfolded27_76.checked
  · exact Unfolded27_77.checked
  · exact Unfolded27_78.checked
  · exact Unfolded27_79.checked
  · exact Unfolded27_80.checked
  · exact Unfolded27_81.checked
  · exact Unfolded27_82.checked
  · exact Unfolded27_83.checked
  · exact Unfolded27_84.checked
  · exact Unfolded27_85.checked
  · exact Unfolded27_86.checked
  · exact Unfolded27_87.checked
  · exact Unfolded27_88.checked
  · exact Unfolded27_89.checked
  · exact Unfolded27_90.checked
  · exact Unfolded27_91.checked
  · exact Unfolded27_92.checked
  · exact Unfolded27_93.checked
  · exact Unfolded27_94.checked
  · exact Unfolded27_95.checked
  · exact Unfolded27_96.checked
  · exact Unfolded27_97.checked
  · exact Unfolded27_98.checked
  · exact Unfolded27_99.checked
  · exact Unfolded27_100.checked
  · exact Unfolded27_101.checked
  · exact Unfolded27_102.checked
  · exact Unfolded27_103.checked
  · exact Unfolded27_104.checked
  · exact Unfolded27_105.checked
  · exact Unfolded27_106.checked
  · exact Unfolded27_107.checked
  · exact Unfolded27_108.checked
  · exact Unfolded27_109.checked
  · exact Unfolded27_110.checked
  · exact Unfolded27_111.checked
  · exact Unfolded27_112.checked
  · exact Unfolded27_113.checked
  · exact Unfolded27_114.checked
  · exact Unfolded27_115.checked
#print axioms noUnfoldedPair27
