import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest20Proof1_049
private theorem child0 : forestFailed literal6 7 10 ⟨51,4301640713157743616,3377702946242699,6⟩ 3688588213881934848 = true := by decide +kernel
private theorem child1 : forestFailed literal6 7 10 ⟨48,4301640713157743616,1407378109268107,6⟩ 4224516569539023872 = true := by decide +kernel
private theorem child2 : forestFailed literal6 7 10 ⟨58,4301640713157743616,289356279284269195,6⟩ 3653117968769881088 = true := by decide +kernel
private theorem child3 : forestFailed literal6 7 10 ⟨34,4301640713157743616,1125920312426635,6⟩ 4301636040233325568 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 7 10 2 (⟨18,4593530281186563072,3225714827,5⟩,4592404381279720448) = [(⟨51,4301640713157743616,3377702946242699,6⟩,3688588213881934848), (⟨48,4301640713157743616,1407378109268107,6⟩,4224516569539023872), (⟨58,4301640713157743616,289356279284269195,6⟩,3653117968769881088), (⟨34,4301640713157743616,1125920312426635,6⟩,4301636040233325568)] := by decide +kernel
theorem checked : forestFailed literal6 7 12 ⟨18,4593530281186563072,3225714827,5⟩ 4592404381279720448 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
#print axioms checked
end Forest20Proof1_049
