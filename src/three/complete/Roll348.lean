import PacketF000
import PacketF001
import PacketF002
import PacketF005
import PacketF008
import PacketF009
import PacketF010
import PacketF011
import PacketF012
import PacketF013
import PacketF015
import PacketF016
import PacketF017
import PacketF018
import PacketF020
import PacketF022
import PacketF023
import PacketF024
import PacketF025
import PacketF026
import PacketF027
import PacketF028
import PacketF029
import PacketF031
import PacketF033
import PacketF035
import PacketF036
import PacketF037
import PacketF038
import PacketF042
import PacketF043
import PacketF044
import PacketF045
import PacketF050
import PacketF051
import PacketF052
import PacketF053
import PacketF054
import PacketF060
import PacketF061
import PacketF062
import PacketF072
import PacketF073
import PacketF074
import PacketF075
import PacketF076
import PacketF077
import PacketF078
import PacketF079
import PacketF080
import PacketF081
import PacketF082
import PacketF084
import PacketF085
import PacketF086
import PacketF087
import PacketF088
import PacketF089
import PacketF090
import PacketF091
import PacketF092
import PacketF093
import PacketF094
import PacketF095
import PacketF100
import PacketF102
import PacketF103
import PacketF109
import PacketF111
import PacketF112
import PacketF118
import PacketF119
import PacketF120
import PacketF121
import PacketF123
import PacketF124
import PacketF125
import PacketF126
import PacketF127
import PacketF140
import PacketF141
import PacketF143
import PacketF144
import PacketF145
import PacketF146
import PacketF147
import PacketF148
import PacketF149
import PacketF150
import PacketF151
import PacketF156
import PacketF157
import PacketF158
import PacketF159
import PacketF164
import PacketF165
import PacketF166
import PacketF167
import PacketF169
import PacketF170
import PacketF172
import PacketF173
import PacketF175
import PacketF176
import PacketF177
import PacketF178
import PacketF184
import PacketF204
import PacketF212
import PacketF232
import PacketF233
import PacketF234
import PacketF235
import PacketF236
import PacketF241
import PacketF243
import PacketF245
import PacketF246
import PacketF247
import PacketF248
import PacketF249
import PacketF251
import PacketF252
import PacketF268
import PacketF269
import PacketF270
import PacketF271
import PacketF272
import PacketF273
import PacketF274
import PacketF276
import PacketF278
import PacketF279
import PacketF280
import PacketF281
import PacketF292
import PacketF295
import PacketF305
import PacketF306
import PacketF307
import PacketF308
import PacketF309
import PacketF310
import PacketF332
import PacketF333
import PacketF334
import PacketF335
import PacketF337
import PacketF339
import PacketF344
import PacketF345
namespace C24Bank
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
def later348 : List (Fin 348) := [0, 1, 2, 5, 8, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 23, 24, 25, 26, 27, 28, 29, 31, 33, 35, 36, 37, 38, 42, 43, 44, 45, 50, 51, 52, 53, 54, 60, 61, 62, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 100, 102, 103, 109, 111, 112, 118, 119, 120, 121, 123, 124, 125, 126, 127, 140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 151, 156, 157, 158, 159, 164, 165, 166, 167, 169, 170, 172, 173, 175, 176, 177, 178, 184, 204, 212, 232, 233, 234, 235, 236, 241, 243, 245, 246, 247, 248, 249, 251, 252, 268, 269, 270, 271, 272, 273, 274, 276, 278, 279, 280, 281, 292, 295, 305, 306, 307, 308, 309, 310, 332, 333, 334, 335, 337, 339, 344, 345]
theorem later348ok : ∀ i ∈ later348, PacketClosed (snapshotNode i) 0 := by
  intro i h
  simp only [later348,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact F000.done
  · exact F001.done
  · exact F002.done
  · exact F005.done
  · exact F008.done
  · exact F009.done
  · exact F010.done
  · exact F011.done
  · exact F012.done
  · exact F013.done
  · exact F015.done
  · exact F016.done
  · exact F017.done
  · exact F018.done
  · exact F020.done
  · exact F022.done
  · exact F023.done
  · exact F024.done
  · exact F025.done
  · exact F026.done
  · exact F027.done
  · exact F028.done
  · exact F029.done
  · exact F031.done
  · exact F033.done
  · exact F035.done
  · exact F036.done
  · exact F037.done
  · exact F038.done
  · exact F042.done
  · exact F043.done
  · exact F044.done
  · exact F045.done
  · exact F050.done
  · exact F051.done
  · exact F052.done
  · exact F053.done
  · exact F054.done
  · exact F060.done
  · exact F061.done
  · exact F062.done
  · exact F072.done
  · exact F073.done
  · exact F074.done
  · exact F075.done
  · exact F076.done
  · exact F077.done
  · exact F078.done
  · exact F079.done
  · exact F080.done
  · exact F081.done
  · exact F082.done
  · exact F084.done
  · exact F085.done
  · exact F086.done
  · exact F087.done
  · exact F088.done
  · exact F089.done
  · exact F090.done
  · exact F091.done
  · exact F092.done
  · exact F093.done
  · exact F094.done
  · exact F095.done
  · exact F100.done
  · exact F102.done
  · exact F103.done
  · exact F109.done
  · exact F111.done
  · exact F112.done
  · exact F118.done
  · exact F119.done
  · exact F120.done
  · exact F121.done
  · exact F123.done
  · exact F124.done
  · exact F125.done
  · exact F126.done
  · exact F127.done
  · exact F140.done
  · exact F141.done
  · exact F143.done
  · exact F144.done
  · exact F145.done
  · exact F146.done
  · exact F147.done
  · exact F148.done
  · exact F149.done
  · exact F150.done
  · exact F151.done
  · exact F156.done
  · exact F157.done
  · exact F158.done
  · exact F159.done
  · exact F164.done
  · exact F165.done
  · exact F166.done
  · exact F167.done
  · exact F169.done
  · exact F170.done
  · exact F172.done
  · exact F173.done
  · exact F175.done
  · exact F176.done
  · exact F177.done
  · exact F178.done
  · exact F184.done
  · exact F204.done
  · exact F212.done
  · exact F232.done
  · exact F233.done
  · exact F234.done
  · exact F235.done
  · exact F236.done
  · exact F241.done
  · exact F243.done
  · exact F245.done
  · exact F246.done
  · exact F247.done
  · exact F248.done
  · exact F249.done
  · exact F251.done
  · exact F252.done
  · exact F268.done
  · exact F269.done
  · exact F270.done
  · exact F271.done
  · exact F272.done
  · exact F273.done
  · exact F274.done
  · exact F276.done
  · exact F278.done
  · exact F279.done
  · exact F280.done
  · exact F281.done
  · exact F292.done
  · exact F295.done
  · exact F305.done
  · exact F306.done
  · exact F307.done
  · exact F308.done
  · exact F309.done
  · exact F310.done
  · exact F332.done
  · exact F333.done
  · exact F334.done
  · exact F335.done
  · exact F337.done
  · exact F339.done
  · exact F344.done
  · exact F345.done
def merged348 := later348 ++ merged197
theorem covered348 (i : Fin 348) (h : i ∈ merged348) : PacketClosed (snapshotNode i) 0 :=
  (List.mem_append.mp h).elim (later348ok i) (covered197 i)
def pending0 := (List.finRange 348).filter fun i => !merged348.contains i
theorem lengths348 : merged348.length = 348 ∧ pending0.length = 0 := by decide +kernel
theorem of_pending0 (rest : ∀ i ∈ pending0, PacketClosed (snapshotNode i) 0) :
    SnakeCross3Completion.LowerTotalBlocked 24 := by
  apply lower24_of_indexed_packets
  intro i
  by_cases h : i ∈ merged348
  · exact covered348 i h
  · exact rest i (List.mem_filter.mpr ⟨by simp, by simp [h]⟩)
#print axioms covered348
#print axioms lengths348
#print axioms of_pending0
end C24Bank
