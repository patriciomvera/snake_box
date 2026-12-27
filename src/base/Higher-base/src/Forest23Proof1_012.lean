import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest23Proof1_012
private theorem child0 : forestFailed literal6 4 13 ⟨29,12826040031226363904,1845543051,5⟩ 10520197022010572800 = true := by decide +kernel
private theorem child1 : forestFailed literal6 4 13 ⟨57,12826040031226363904,144115189384528011,6⟩ 10447574278998065152 = true := by decide +kernel
private theorem child2 : forestFailed literal6 4 13 ⟨57,3600407399001751552,720575941654397067,6⟩ 1221941646773452800 = true := by decide +kernel
private theorem child3 : forestFailed literal6 4 13 ⟨63,3600407399001751552,9799832790433317003,6⟩ 1258535592769093632 = true := by decide +kernel
private theorem child4 : forestFailed literal6 4 13 ⟨51,3600407399001751552,578712553392226443,6⟩ 3562689752122523648 = true := by decide +kernel
private theorem child5 : forestFailed literal6 4 13 ⟨43,3600407399001751552,576469549671563403,6⟩ 3600400801931984896 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 4 13 2 (⟨27,13546615972176068608,1275117707,5⟩,12970155219839090688) = [(⟨29,12826040031226363904,1845543051,5⟩,10520197022010572800), (⟨57,12826040031226363904,144115189384528011,6⟩,10447574278998065152), (⟨57,3600407399001751552,720575941654397067,6⟩,1221941646773452800), (⟨63,3600407399001751552,9799832790433317003,6⟩,1258535592769093632), (⟨51,3600407399001751552,578712553392226443,6⟩,3562689752122523648), (⟨43,3600407399001751552,576469549671563403,6⟩,3600400801931984896)] := by decide +kernel
theorem checked : forestFailed literal6 4 15 ⟨27,13546615972176068608,1275117707,5⟩ 12970155219839090688 = true := by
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
end Forest23Proof1_012
