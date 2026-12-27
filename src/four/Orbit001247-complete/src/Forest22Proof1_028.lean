import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest22Proof1_028
private theorem child0 : forestFailed literal6 5 12 ⟨27,14627515066547699712,1023451275,5⟩ 14051054314244276224 = true := by decide +kernel
private theorem child1 : forestFailed literal6 5 12 ⟨18,14627515066547699712,889495691,5⟩ 14626389166636662784 = true := by decide +kernel
private theorem child2 : forestFailed literal6 5 12 ⟨10,14627515066547699712,889234571,5⟩ 14627510668501188608 = true := by decide +kernel
private theorem child3 : forestFailed literal6 5 12 ⟨58,14627515066547699712,288230377040945291,6⟩ 9438237997863534592 = true := by decide +kernel
private theorem child4 : forestFailed literal6 5 12 ⟨57,14483117304117986304,216172782935908491,6⟩ 13906091402837885952 = true := by decide +kernel
private theorem child5 : forestFailed literal6 5 12 ⟨58,14483117304117986304,360287971011764363,6⟩ 9293840235433821184 = true := by decide +kernel
private theorem child6 : forestFailed literal6 5 12 ⟨48,14483117304117986304,72339069836763275,6⟩ 14476924854630351872 = true := by decide +kernel
private theorem child7 : forestFailed literal6 5 12 ⟨40,14483117304117986304,72058694371680395,6⟩ 14483093114862175232 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 5 12 2 (⟨24,14987803036938929152,822124683,5⟩,14915745442833892352) = [(⟨27,14627515066547699712,1023451275,5⟩,14051054314244276224), (⟨18,14627515066547699712,889495691,5⟩,14626389166636662784), (⟨10,14627515066547699712,889234571,5⟩,14627510668501188608), (⟨58,14627515066547699712,288230377040945291,6⟩,9438237997863534592), (⟨57,14483117304117986304,216172782935908491,6⟩,13906091402837885952), (⟨58,14483117304117986304,360287971011764363,6⟩,9293840235433821184), (⟨48,14483117304117986304,72339069836763275,6⟩,14476924854630351872), (⟨40,14483117304117986304,72058694371680395,6⟩,14483093114862175232)] := by decide +kernel
theorem checked : forestFailed literal6 5 14 ⟨24,14987803036938929152,822124683,5⟩ 14915745442833892352 = true := by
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
end Forest22Proof1_028
