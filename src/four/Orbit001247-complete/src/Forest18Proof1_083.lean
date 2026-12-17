import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest18Proof1_083
private theorem child0 : forestFailed literal6 9 8 ⟨54,363770415962919936,11560740245607579787,6⟩ 362644241173976064 = true := by decide +kernel
private theorem child1 : forestFailed literal6 9 8 ⟨48,363770415962919936,11543007322074808459,6⟩ 290586922018149376 = true := by decide +kernel
private theorem child2 : forestFailed literal6 9 8 ⟨36,363770415962919936,11542725915817574539,6⟩ 363752548898968576 = true := by decide +kernel
private theorem child3 : forestFailed literal6 9 8 ⟨20,363770415962919936,11542725847099146379,6⟩ 363770415690290176 = true := by decide +kernel
private theorem child4 : forestFailed literal6 9 8 ⟨48,379533083379241984,11539066672400859275,6⟩ 306349589434471424 = true := by decide +kernel
private theorem child5 : forestFailed literal6 9 8 ⟨51,379533083379241984,11541036997237833867,6⟩ 378407183472399360 = true := by decide +kernel
private theorem child6 : forestFailed literal6 9 8 ⟨36,382066289450161152,11538222453629157515,6⟩ 382048422386209792 = true := by decide +kernel
private theorem child7 : forestFailed literal6 9 8 ⟨20,382066358168589312,11538222247473873035,6⟩ 382066357895959552 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 9 8 2 (⟨53,387133045191480320,11538222247470727307,6⟩,382066358169637888) = [(⟨54,363770415962919936,11560740245607579787,6⟩,362644241173976064), (⟨48,363770415962919936,11543007322074808459,6⟩,290586922018149376), (⟨36,363770415962919936,11542725915817574539,6⟩,363752548898968576), (⟨20,363770415962919936,11542725847099146379,6⟩,363770415690290176), (⟨48,379533083379241984,11539066672400859275,6⟩,306349589434471424), (⟨51,379533083379241984,11541036997237833867,6⟩,378407183472399360), (⟨36,382066289450161152,11538222453629157515,6⟩,382048422386209792), (⟨20,382066358168589312,11538222247473873035,6⟩,382066357895959552)] := by decide +kernel
theorem checked : forestFailed literal6 9 10 ⟨53,387133045191480320,11538222247470727307,6⟩ 382066358169637888 = true := by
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
end Forest18Proof1_083
