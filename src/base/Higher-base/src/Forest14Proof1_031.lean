import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest14Proof1_031
private theorem child0 : forestFailed literal6 13 4 ⟨30,15636321383079739392,1728094347,5⟩ 11024635364648157184 = true := by decide +kernel
private theorem child1 : forestFailed literal6 13 4 ⟨18,15636321383079739392,654614667,5⟩ 15635195483168702464 = true := by decide +kernel
private theorem child2 : forestFailed literal6 13 4 ⟨10,15636321383079739392,654353547,5⟩ 15636316985033228288 = true := by decide +kernel
private theorem child3 : forestFailed literal6 13 4 ⟨58,15636321383079739392,288230376806064267,6⟩ 10447044314395574272 = true := by decide +kernel
private theorem child4 : forestFailed literal6 13 4 ⟨58,14483117305058558976,360287970776883339,6⟩ 9293840236374393856 = true := by decide +kernel
private theorem child5 : forestFailed literal6 13 4 ⟨60,14483117305058558976,1224979099232018571,6⟩ 9866910094817756160 = true := by decide +kernel
private theorem child6 : forestFailed literal6 13 4 ⟨48,14483117305058558976,72339069601882251,6⟩ 14476924855570924544 = true := by decide +kernel
private theorem child7 : forestFailed literal6 13 4 ⟨40,14483117305058558976,72058694136799371,6⟩ 14483093115802747904 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 13 4 2 (⟨24,15996609354410492928,587243659,5⟩,15924551760305456128) = [(⟨30,15636321383079739392,1728094347,5⟩,11024635364648157184), (⟨18,15636321383079739392,654614667,5⟩,15635195483168702464), (⟨10,15636321383079739392,654353547,5⟩,15636316985033228288), (⟨58,15636321383079739392,288230376806064267,6⟩,10447044314395574272), (⟨58,14483117305058558976,360287970776883339,6⟩,9293840236374393856), (⟨60,14483117305058558976,1224979099232018571,6⟩,9866910094817756160), (⟨48,14483117305058558976,72339069601882251,6⟩,14476924855570924544), (⟨40,14483117305058558976,72058694136799371,6⟩,14483093115802747904)] := by decide +kernel
theorem checked : forestFailed literal6 13 6 ⟨24,15996609354410492928,587243659,5⟩ 15924551760305456128 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
  · exact child4
  · exact child5
  · exact child6
  · exact child7
#print axioms checked
end Forest14Proof1_031
