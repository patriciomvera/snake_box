import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest25Proof1_014
private theorem child0 : forestFailed literal6 2 15 ⟨51,13524942381789478912,3377700861689995,6⟩ 12911889882513670144 = true := by decide +kernel
private theorem child1 : forestFailed literal6 2 15 ⟨48,13524942381789478912,1407376024715403,6⟩ 13447818238170759168 = true := by decide +kernel
private theorem child2 : forestFailed literal6 2 15 ⟨54,13524942381789478912,19140299557486731,6⟩ 13484409710265237504 = true := by decide +kernel
private theorem child3 : forestFailed literal6 2 15 ⟨34,13524942381789478912,1125918227873931,6⟩ 13524937708865060864 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 2 15 2 (⟨18,13546615972176068608,1141162123,5⟩,13545490072269225984) = [(⟨51,13524942381789478912,3377700861689995,6⟩,12911889882513670144), (⟨48,13524942381789478912,1407376024715403,6⟩,13447818238170759168), (⟨54,13524942381789478912,19140299557486731,6⟩,13484409710265237504), (⟨34,13524942381789478912,1125918227873931,6⟩,13524937708865060864)] := by decide +kernel
theorem checked : forestFailed literal6 2 17 ⟨18,13546615972176068608,1141162123,5⟩ 13545490072269225984 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
#print axioms checked
end Forest25Proof1_014
