import PacketF000
import PacketF001
import PacketF005
import PacketF008
import PacketF009
import PacketF011
import PacketF013
import PacketF016
import PacketF020
import PacketF022
import PacketF023
import PacketF024
import PacketF026
import PacketF027
import PacketF028
import PacketF029
import PacketF036
import PacketF037
import PacketF038
import PacketF042
import PacketF044
import PacketF045
import PacketF052
import PacketF054
import PacketF060
import PacketF061
import PacketF062
import PacketF072
import PacketF073
import PacketF075
import PacketF077
import PacketF078
import PacketF080
import PacketF082
import PacketF085
import PacketF086
import PacketF090
import PacketF091
import PacketF093
import PacketF094
import PacketF103
import PacketF120
import PacketF121
import PacketF123
import PacketF124
import PacketF125
import PacketF126
import PacketF127
import PacketF141
import PacketF143
import PacketF144
import PacketF149
import PacketF159
import PacketF167
import PacketF170
import PacketF176
import PacketF177
import PacketF204
import PacketF232
import PacketF241
import PacketF245
import PacketF246
import PacketF251
import PacketF252
import PacketF268
import PacketF271
import PacketF276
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
import PacketF339
import PacketF344
import PacketF345
namespace C24Bank
open C24
set_option maxRecDepth 50000
set_option maxHeartbeats 800000000
def later281 : List (Fin 348) := [0, 1, 5, 8, 9, 11, 13, 16, 20, 22, 23, 24, 26, 27, 28, 29, 36, 37, 38, 42, 44, 45, 52, 54, 60, 61, 62, 72, 73, 75, 77, 78, 80, 82, 85, 86, 90, 91, 93, 94, 103, 120, 121, 123, 124, 125, 126, 127, 141, 143, 144, 149, 159, 167, 170, 176, 177, 204, 232, 241, 245, 246, 251, 252, 268, 271, 276, 280, 281, 292, 295, 305, 306, 307, 308, 309, 310, 332, 333, 334, 335, 339, 344, 345]
theorem later281ok : ∀ i ∈ later281, PacketClosed (snapshotNode i) 0 := by
  intro i h
  simp only [later281,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact F000.done
  · exact F001.done
  · exact F005.done
  · exact F008.done
  · exact F009.done
  · exact F011.done
  · exact F013.done
  · exact F016.done
  · exact F020.done
  · exact F022.done
  · exact F023.done
  · exact F024.done
  · exact F026.done
  · exact F027.done
  · exact F028.done
  · exact F029.done
  · exact F036.done
  · exact F037.done
  · exact F038.done
  · exact F042.done
  · exact F044.done
  · exact F045.done
  · exact F052.done
  · exact F054.done
  · exact F060.done
  · exact F061.done
  · exact F062.done
  · exact F072.done
  · exact F073.done
  · exact F075.done
  · exact F077.done
  · exact F078.done
  · exact F080.done
  · exact F082.done
  · exact F085.done
  · exact F086.done
  · exact F090.done
  · exact F091.done
  · exact F093.done
  · exact F094.done
  · exact F103.done
  · exact F120.done
  · exact F121.done
  · exact F123.done
  · exact F124.done
  · exact F125.done
  · exact F126.done
  · exact F127.done
  · exact F141.done
  · exact F143.done
  · exact F144.done
  · exact F149.done
  · exact F159.done
  · exact F167.done
  · exact F170.done
  · exact F176.done
  · exact F177.done
  · exact F204.done
  · exact F232.done
  · exact F241.done
  · exact F245.done
  · exact F246.done
  · exact F251.done
  · exact F252.done
  · exact F268.done
  · exact F271.done
  · exact F276.done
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
  · exact F339.done
  · exact F344.done
  · exact F345.done
def merged281 := later281 ++ merged197
theorem covered281 (i : Fin 348) (h : i ∈ merged281) : PacketClosed (snapshotNode i) 0 :=
  (List.mem_append.mp h).elim (later281ok i) (covered197 i)
def pending67 := (List.finRange 348).filter fun i => !merged281.contains i
theorem lengths281 : merged281.length = 281 ∧ pending67.length = 67 := by decide +kernel
theorem of_pending67 (rest : ∀ i ∈ pending67, PacketClosed (snapshotNode i) 0) :
    SnakeCross3Completion.LowerTotalBlocked 24 := by
  apply lower24_of_indexed_packets
  intro i
  by_cases h : i ∈ merged281
  · exact covered281 i h
  · exact rest i (List.mem_filter.mpr ⟨by simp, by simp [h]⟩)
#print axioms covered281
#print axioms lengths281
#print axioms of_pending67
end C24Bank
