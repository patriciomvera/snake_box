import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest15Proof1_013
private theorem child0 : forestFailed literal6 12 5 ⟨29,13330443189491859456,1728102539,5⟩ 11024600180276068352 = true := by decide +kernel
private theorem child1 : forestFailed literal6 12 5 ⟨57,13330443189491859456,144115189267087499,6⟩ 10447574278998065152 = true := by decide +kernel
private theorem child2 : forestFailed literal6 12 5 ⟨57,12177239110933544960,216172783271461003,6⟩ 9294370200439750656 = true := by decide +kernel
private theorem child3 : forestFailed literal6 12 5 ⟨60,12177239110933544960,1224979099802452107,6⟩ 9866874909906436096 = true := by decide +kernel
private theorem child4 : forestFailed literal6 12 5 ⟨48,12177239110933544960,72339070172315787,6⟩ 12171046661445910528 = true := by decide +kernel
private theorem child5 : forestFailed literal6 12 5 ⟨40,12177239110933544960,72058694707232907,6⟩ 12177214921677733888 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 12 5 2 (⟨24,13546615972176068608,1157677195,5⟩,13474558378104586240) = [(⟨29,13330443189491859456,1728102539,5⟩,11024600180276068352), (⟨57,13330443189491859456,144115189267087499,6⟩,10447574278998065152), (⟨57,12177239110933544960,216172783271461003,6⟩,9294370200439750656), (⟨60,12177239110933544960,1224979099802452107,6⟩,9866874909906436096), (⟨48,12177239110933544960,72339070172315787,6⟩,12171046661445910528), (⟨40,12177239110933544960,72058694707232907,6⟩,12177214921677733888)] := by decide +kernel
theorem checked : forestFailed literal6 12 7 ⟨24,13546615972176068608,1157677195,5⟩ 13474558378104586240 = true := by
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
end Forest15Proof1_013
