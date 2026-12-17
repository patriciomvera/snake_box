import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest26Proof1_005
private theorem child0 : forestFailed literal6 1 16 ⟨29,17942124809876930560,654361739,5⟩ 15636281800661139456 = true := by decide +kernel
private theorem child1 : forestFailed literal6 1 16 ⟨57,17942124809876930560,144115188193346699,6⟩ 15059255899383136256 = true := by decide +kernel
private theorem child2 : forestFailed literal6 1 16 ⟨29,16933318493344890880,889242763,5⟩ 14627475484129099776 = true := by decide +kernel
private theorem child3 : forestFailed literal6 1 16 ⟨20,16933318493344890880,353420427,5⟩ 16928814893711228928 = true := by decide +kernel
private theorem child4 : forestFailed literal6 1 16 ⟨60,16933318493344890880,1152921504959218827,6⟩ 10011268273890394112 = true := by decide +kernel
private theorem child5 : forestFailed literal6 1 16 ⟨57,16788920731318616064,216172782197720203,6⟩ 13906051820824821760 = true := by decide +kernel
private theorem child6 : forestFailed literal6 1 16 ⟨60,16788920731318616064,1224979098728711307,6⟩ 9866870511864119296 = true := by decide +kernel
private theorem child7 : forestFailed literal6 1 16 ⟨48,16788920731318616064,72339069098574987,6⟩ 16782728281830981632 = true := by decide +kernel
private theorem child8 : forestFailed literal6 1 16 ⟨40,16788920731318616064,72058693633492107,6⟩ 16788900940109316096 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 1 16 2 (⟨24,18158297592829575168,83936395,5⟩,18086239998489657344) = [(⟨29,17942124809876930560,654361739,5⟩,15636281800661139456), (⟨57,17942124809876930560,144115188193346699,6⟩,15059255899383136256), (⟨29,16933318493344890880,889242763,5⟩,14627475484129099776), (⟨20,16933318493344890880,353420427,5⟩,16928814893711228928), (⟨60,16933318493344890880,1152921504959218827,6⟩,10011268273890394112), (⟨57,16788920731318616064,216172782197720203,6⟩,13906051820824821760), (⟨60,16788920731318616064,1224979098728711307,6⟩,9866870511864119296), (⟨48,16788920731318616064,72339069098574987,6⟩,16782728281830981632), (⟨40,16788920731318616064,72058693633492107,6⟩,16788900940109316096)] := by decide +kernel
theorem checked : forestFailed literal6 1 18 ⟨24,18158297592829575168,83936395,5⟩ 18086239998489657344 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
  · exact child4
  · exact child5
  · exact child6
  · exact child7
  · exact child8
#print axioms checked
end Forest26Proof1_005
