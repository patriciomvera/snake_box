import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest20Proof1_032
private theorem child0 : forestFailed literal6 7 10 ⟨30,15131918224814243840,1845534859,5⟩ 10520232206382661632 = true := by decide +kernel
private theorem child1 : forestFailed literal6 7 10 ⟨18,15131918224814243840,772055179,5⟩ 15130792324903206912 = true := by decide +kernel
private theorem child2 : forestFailed literal6 7 10 ⟨10,15131918224814243840,771794059,5⟩ 15131913826767732736 = true := by decide +kernel
private theorem child3 : forestFailed literal6 7 10 ⟨58,15131918224814243840,288230376923504779,6⟩ 10447044314395574272 = true := by decide +kernel
private theorem child4 : forestFailed literal6 7 10 ⟨58,5906285593126765568,864691129159819403,6⟩ 1221411682708096000 = true := by decide +kernel
private theorem child5 : forestFailed literal6 7 10 ⟨63,5906285593126765568,9799832789862883467,6⟩ 1258570777680413696 = true := by decide +kernel
private theorem child6 : forestFailed literal6 7 10 ⟨51,5906285593126765568,578712552821792907,6⟩ 5868567946247537664 = true := by decide +kernel
private theorem child7 : forestFailed literal6 7 10 ⟨43,5906285593126765568,576469549101129867,6⟩ 5906278996056998912 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 7 10 2 (⟨27,15996609354410492928,704684171,5⟩,15420148602039960576) = [(⟨30,15131918224814243840,1845534859,5⟩,10520232206382661632), (⟨18,15131918224814243840,772055179,5⟩,15130792324903206912), (⟨10,15131918224814243840,771794059,5⟩,15131913826767732736), (⟨58,15131918224814243840,288230376923504779,6⟩,10447044314395574272), (⟨58,5906285593126765568,864691129159819403,6⟩,1221411682708096000), (⟨63,5906285593126765568,9799832789862883467,6⟩,1258570777680413696), (⟨51,5906285593126765568,578712552821792907,6⟩,5868567946247537664), (⟨43,5906285593126765568,576469549101129867,6⟩,5906278996056998912)] := by decide +kernel
theorem checked : forestFailed literal6 7 12 ⟨27,15996609354410492928,704684171,5⟩ 15420148602039960576 = true := by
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
end Forest20Proof1_032
