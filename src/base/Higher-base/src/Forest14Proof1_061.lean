import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest14Proof1_061
private theorem child0 : forestFailed literal6 13 4 ⟨18,6885862491549602816,2691989643,5⟩ 6884736591575651328 = true := by decide +kernel
private theorem child1 : forestFailed literal6 13 4 ⟨54,6885862491549602816,18014401201209483,6⟩ 2237021501318501376 = true := by decide +kernel
private theorem child2 : forestFailed literal6 13 4 ⟨54,5732659443246830592,22518000824385675,6⟩ 1083818453015729152 = true := by decide +kernel
private theorem child3 : forestFailed literal6 13 4 ⟨48,5732659443246830592,4785077291614347,6⟩ 5658912999348638720 = true := by decide +kernel
private theorem child4 : forestFailed literal6 13 4 ⟨60,5732659443246830592,1157425106921750667,6⟩ 1048898238595470336 = true := by decide +kernel
private theorem child5 : forestFailed literal6 13 4 ⟨36,5732659443246830592,4503671034380427,6⟩ 5732641438743925760 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 13 4 2 (⟨20,6908380489690911744,2687533195,5⟩,6903876890059346944) = [(⟨18,6885862491549602816,2691989643,5⟩,6884736591575651328), (⟨54,6885862491549602816,18014401201209483,6⟩,2237021501318501376), (⟨54,5732659443246830592,22518000824385675,6⟩,1083818453015729152), (⟨48,5732659443246830592,4785077291614347,6⟩,5658912999348638720), (⟨60,5732659443246830592,1157425106921750667,6⟩,1048898238595470336), (⟨36,5732659443246830592,4503671034380427,6⟩,5732641438743925760)] := by decide +kernel
theorem checked : forestFailed literal6 13 6 ⟨20,6908380489690911744,2687533195,5⟩ 6903876890059346944 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
  · exact child4
  · exact child5
#print axioms checked
end Forest14Proof1_061
