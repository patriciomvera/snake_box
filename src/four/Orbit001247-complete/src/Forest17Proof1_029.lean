import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest17Proof1_029
private theorem child0 : forestFailed literal6 10 7 ⟨18,14965285038797620224,810852491,5⟩ 14964159138823668736 = true := by decide +kernel
private theorem child1 : forestFailed literal6 10 7 ⟨54,14965285038797620224,18014399320072331,6⟩ 10316444048566518784 = true := by decide +kernel
private theorem child2 : forestFailed literal6 10 7 ⟨53,14955996295846953984,13510799688507531,6⟩ 14919404411435615232 = true := by decide +kernel
private theorem child3 : forestFailed literal6 10 7 ⟨54,14955996295846953984,22517998943248523,6⟩ 10307155305615852544 = true := by decide +kernel
private theorem child4 : forestFailed literal6 10 7 ⟨48,14955996295846953984,4785075410477195,6⟩ 14882249851948762112 = true := by decide +kernel
private theorem child5 : forestFailed literal6 10 7 ⟨36,14955996295846953984,4503669153243275,6⟩ 14955978291344049152 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 10 7 2 (⟨20,14987803036938929152,806396043,5⟩,14983299437307364352) = [(⟨18,14965285038797620224,810852491,5⟩,14964159138823668736), (⟨54,14965285038797620224,18014399320072331,6⟩,10316444048566518784), (⟨53,14955996295846953984,13510799688507531,6⟩,14919404411435615232), (⟨54,14955996295846953984,22517998943248523,6⟩,10307155305615852544), (⟨48,14955996295846953984,4785075410477195,6⟩,14882249851948762112), (⟨36,14955996295846953984,4503669153243275,6⟩,14955978291344049152)] := by decide +kernel
theorem checked : forestFailed literal6 10 9 ⟨20,14987803036938929152,806396043,5⟩ 14983299437307364352 = true := by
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
end Forest17Proof1_029
