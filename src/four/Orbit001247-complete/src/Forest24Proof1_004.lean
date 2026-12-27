import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest24Proof1_004
private theorem child0 : forestFailed literal6 3 14 ⟨29,17437721651879870464,771802251,5⟩ 15131878642395643904 = true := by decide +kernel
private theorem child1 : forestFailed literal6 3 14 ⟨57,17437721651879870464,144115188310787211,6⟩ 15059255899651571712 = true := by decide +kernel
private theorem child2 : forestFailed literal6 3 14 ⟨57,8212089019655258112,720575940580656267,6⟩ 5833623267426959360 = true := by decide +kernel
private theorem child3 : forestFailed literal6 3 14 ⟨63,8212089019655258112,9799832789359576203,6⟩ 1258531194995212288 = true := by decide +kernel
private theorem child4 : forestFailed literal6 3 14 ⟨51,8212089019655258112,578712552318485643,6⟩ 8174371372776030208 = true := by decide +kernel
private theorem child5 : forestFailed literal6 3 14 ⟨43,8212089019655258112,576469548597822603,6⟩ 8212086820632002560 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 3 14 2 (⟨27,18158297592829575168,201376907,5⟩,17581836840492597248) = [(⟨29,17437721651879870464,771802251,5⟩,15131878642395643904), (⟨57,17437721651879870464,144115188310787211,6⟩,15059255899651571712), (⟨57,8212089019655258112,720575940580656267,6⟩,5833623267426959360), (⟨63,8212089019655258112,9799832789359576203,6⟩,1258531194995212288), (⟨51,8212089019655258112,578712552318485643,6⟩,8174371372776030208), (⟨43,8212089019655258112,576469548597822603,6⟩,8212086820632002560)] := by decide +kernel
theorem checked : forestFailed literal6 3 16 ⟨27,18158297592829575168,201376907,5⟩ 17581836840492597248 = true := by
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
end Forest24Proof1_004
