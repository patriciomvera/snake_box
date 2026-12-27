import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest14Proof0_014
private theorem child0 : forestFailed literal6 13 4 ⟨53,12668554507043741696,9007200600080587,6⟩ 10326119613418708992 = true := by decide +kernel
private theorem child1 : forestFailed literal6 13 4 ⟨53,12650258564838072320,13510800225353931,6⟩ 10307823671213039616 = true := by decide +kernel
private theorem child2 : forestFailed literal6 13 4 ⟨54,12650258564838072320,22517999480094923,6⟩ 12613103867912265728 = true := by decide +kernel
private theorem child3 : forestFailed literal6 13 4 ⟨48,12650258564838072320,4785075947323595,6⟩ 12576512120939880448 = true := by decide +kernel
private theorem child4 : forestFailed literal6 13 4 ⟨36,12650258564838072320,4503669690089675,6⟩ 12650240835213074432 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 13 4 2 (⟨20,12682065305927950336,1343242443,5⟩,12677561706298482688) = [(⟨53,12668554507043741696,9007200600080587,6⟩,10326119613418708992), (⟨53,12650258564838072320,13510800225353931,6⟩,10307823671213039616), (⟨54,12650258564838072320,22517999480094923,6⟩,12613103867912265728), (⟨48,12650258564838072320,4785075947323595,6⟩,12576512120939880448), (⟨36,12650258564838072320,4503669690089675,6⟩,12650240835213074432)] := by decide +kernel
theorem checked : forestFailed literal6 13 6 ⟨20,12682065305927950336,1343242443,5⟩ 12677561706298482688 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
  · exact child4
#print axioms checked
end Forest14Proof0_014
