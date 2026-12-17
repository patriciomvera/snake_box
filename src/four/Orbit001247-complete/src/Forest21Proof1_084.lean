import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest21Proof1_084
private theorem child0 : forestFailed literal6 6 11 ⟨46,387041579567940608,11529338193518297227,6⟩ 387036906643522560 = true := by decide +kernel
private theorem child1 : forestFailed literal6 6 11 ⟨40,387041579567940608,11529268924285747339,6⟩ 314979587483501568 = true := by decide +kernel
private theorem child2 : forestFailed literal6 6 11 ⟨36,387041579567940608,11529267893493596299,6⟩ 382537705062663168 = true := by decide +kernel
private theorem child3 : forestFailed literal6 6 11 ⟨12,387041579567940608,11529267824774123659,6⟩ 387041579299505152 = true := by decide +kernel
private theorem child4 : forestFailed literal6 6 11 ⟨40,387103220938576896,11529253531122958475,6⟩ 315041228854137856 = true := by decide +kernel
private theorem child5 : forestFailed literal6 6 11 ⟨43,387103220938576896,11529261227704352907,6⟩ 387098822892065792 = true := by decide +kernel
private theorem child6 : forestFailed literal6 6 11 ⟨36,387113047823750144,11529250438746505355,6⟩ 382609173318472704 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 6 11 2 (⟨45,387133045191480320,11529250232588075147,6⟩,387113116543226880) = [(⟨46,387041579567940608,11529338193518297227,6⟩,387036906643522560), (⟨40,387041579567940608,11529268924285747339,6⟩,314979587483501568), (⟨36,387041579567940608,11529267893493596299,6⟩,382537705062663168), (⟨12,387041579567940608,11529267824774123659,6⟩,387041579299505152), (⟨40,387103220938576896,11529253531122958475,6⟩,315041228854137856), (⟨43,387103220938576896,11529261227704352907,6⟩,387098822892065792), (⟨36,387113047823750144,11529250438746505355,6⟩,382609173318472704)] := by decide +kernel
theorem checked : forestFailed literal6 6 13 ⟨45,387133045191480320,11529250232588075147,6⟩ 387113116543226880 = true := by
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
end Forest21Proof1_084
