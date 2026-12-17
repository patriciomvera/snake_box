import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest22Proof1_045
private theorem child0 : forestFailed literal6 5 12 ⟨51,4301640713142013952,3377703009157259,6⟩ 3688588213866205184 = true := by decide +kernel
private theorem child1 : forestFailed literal6 5 12 ⟨48,4301640713142013952,1407378172182667,6⟩ 4224516569523294208 = true := by decide +kernel
private theorem child2 : forestFailed literal6 5 12 ⟨54,4301640713142013952,19140301704953995,6⟩ 4261108041617772544 = true := by decide +kernel
private theorem child3 : forestFailed literal6 5 12 ⟨34,4301640713142013952,1125920375341195,6⟩ 4301636040217595904 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 5 12 2 (⟨18,4323314303528603648,3288629387,5⟩,4322188403621761024) = [(⟨51,4301640713142013952,3377703009157259,6⟩,3688588213866205184), (⟨48,4301640713142013952,1407378172182667,6⟩,4224516569523294208), (⟨54,4301640713142013952,19140301704953995,6⟩,4261108041617772544), (⟨34,4301640713142013952,1125920375341195,6⟩,4301636040217595904)] := by decide +kernel
theorem checked : forestFailed literal6 5 14 ⟨18,4323314303528603648,3288629387,5⟩ 4322188403621761024 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
#print axioms checked
end Forest22Proof1_045
