import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest16Proof1_041
private theorem child0 : forestFailed literal6 11 6 ⟨53,3445112376188470272,9007202747580555,6⟩ 1102677482563437568 = true := by decide +kernel
private theorem child1 : forestFailed literal6 11 6 ⟨53,3426816433982800896,13510802372853899,6⟩ 1084381540357768192 = true := by decide +kernel
private theorem child2 : forestFailed literal6 11 6 ⟨54,3426816433982800896,22518001627594891,6⟩ 3389661462179087360 = true := by decide +kernel
private theorem child3 : forestFailed literal6 11 6 ⟨48,3426816433982800896,4785078094823563,6⟩ 3353069990084609024 = true := by decide +kernel
private theorem child4 : forestFailed literal6 11 6 ⟨36,3426816433982800896,4503671837589643,6⟩ 3426798429479896064 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 11 6 2 (⟨20,3458623175072678912,3490742411,5⟩,3454119575443211264) = [(⟨53,3445112376188470272,9007202747580555,6⟩,1102677482563437568), (⟨53,3426816433982800896,13510802372853899,6⟩,1084381540357768192), (⟨54,3426816433982800896,22518001627594891,6⟩,3389661462179087360), (⟨48,3426816433982800896,4785078094823563,6⟩,3353069990084609024), (⟨36,3426816433982800896,4503671837589643,6⟩,3426798429479896064)] := by decide +kernel
theorem checked : forestFailed literal6 11 8 ⟨20,3458623175072678912,3490742411,5⟩ 3454119575443211264 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
  · exact child4
#print axioms checked
end Forest16Proof1_041
