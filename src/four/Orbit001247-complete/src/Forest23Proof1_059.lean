import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest23Proof1_059
private theorem child0 : forestFailed literal6 4 13 ⟨18,6412984530597056512,2802090123,5⟩ 6411858630686019584 = true := by decide +kernel
private theorem child1 : forestFailed literal6 4 13 ⟨10,6412984530597056512,2801829003,5⟩ 6412980132550545408 = true := by decide +kernel
private theorem child2 : forestFailed literal6 4 13 ⟨58,6412984530597056512,288230378953539723,6⟩ 1223707461912891392 = true := by decide +kernel
private theorem child3 : forestFailed literal6 4 13 ⟨58,5259780451502134272,360287972924358795,6⟩ 70503382817969152 = true := by decide +kernel
private theorem child4 : forestFailed literal6 4 13 ⟨60,5259780451502134272,1224979101379494027,6⟩ 643573241261331456 = true := by decide +kernel
private theorem child5 : forestFailed literal6 4 13 ⟨48,5259780451502134272,72339071749357707,6⟩ 5253588002014499840 = true := by decide +kernel
private theorem child6 : forestFailed literal6 4 13 ⟨40,5259780451502134272,72058696284274827,6⟩ 5259756262246323200 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 4 13 2 (⟨24,6773272500854068224,2734719115,5⟩,6701214906749031424) = [(⟨18,6412984530597056512,2802090123,5⟩,6411858630686019584), (⟨10,6412984530597056512,2801829003,5⟩,6412980132550545408), (⟨58,6412984530597056512,288230378953539723,6⟩,1223707461912891392), (⟨58,5259780451502134272,360287972924358795,6⟩,70503382817969152), (⟨60,5259780451502134272,1224979101379494027,6⟩,643573241261331456), (⟨48,5259780451502134272,72339071749357707,6⟩,5253588002014499840), (⟨40,5259780451502134272,72058696284274827,6⟩,5259756262246323200)] := by decide +kernel
theorem checked : forestFailed literal6 4 15 ⟨24,6773272500854068224,2734719115,5⟩ 6701214906749031424 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
  · exact child4
  · exact child5
  · exact child6
#print axioms checked
end Forest23Proof1_059
