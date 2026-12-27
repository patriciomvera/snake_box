import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest15Proof1_046
private theorem child0 : forestFailed literal6 12 5 ⟨43,4323229623953395712,13197427901579,6⟩ 3746766672626716672 = true := by decide +kernel
private theorem child1 : forestFailed literal6 12 5 ⟨40,4323229623953395712,5500846507147,6⟩ 4251152238706167808 = true := by decide +kernel
private theorem child2 : forestFailed literal6 12 5 ⟨46,4323229623953395712,74770079057035,6⟩ 4323211756889444352 = true := by decide +kernel
private theorem child3 : forestFailed literal6 12 5 ⟨34,4323229623953395712,4418514748555,6⟩ 4322103449168646144 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 12 5 2 (⟨10,4323314303528603648,3288368267,5⟩,4323309905482092544) = [(⟨43,4323229623953395712,13197427901579,6⟩,3746766672626716672), (⟨40,4323229623953395712,5500846507147,6⟩,4251152238706167808), (⟨46,4323229623953395712,74770079057035,6⟩,4323211756889444352), (⟨34,4323229623953395712,4418514748555,6⟩,4322103449168646144)] := by decide +kernel
theorem checked : forestFailed literal6 12 7 ⟨10,4323314303528603648,3288368267,5⟩ 4323309905482092544 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
#print axioms checked
end Forest15Proof1_046
