import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest17Proof0_010
private theorem child0 : forestFailed literal6 10 7 ⟨24,3891038833134018560,3405791435,5⟩ 3818981239096090624 = true := by decide +kernel
private theorem child1 : forestFailed literal6 10 7 ⟨57,3891038833134018560,144115191464870091,6⟩ 1512573080905719808 = true := by decide +kernel
private theorem child2 : forestFailed literal6 10 7 ⟨58,3600547861092376576,864691131810595019,6⟩ 3527359969101094912 = true := by decide +kernel
private theorem child3 : forestFailed literal6 10 7 ⟨57,3600547861092376576,720575943734739147,6⟩ 1222082108864077824 = true := by decide +kernel
private theorem child4 : forestFailed literal6 10 7 ⟨51,3600547861092376576,578712555472568523,6⟩ 3562830214213148672 = true := by decide +kernel
private theorem child5 : forestFailed literal6 10 7 ⟨43,3600547861092376576,576469551751905483,6⟩ 3600400526534254592 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 10 7 2 (⟨27,4611614773563629568,3355459787,5⟩,4035154021226651648) = [(⟨24,3891038833134018560,3405791435,5⟩,3818981239096090624), (⟨57,3891038833134018560,144115191464870091,6⟩,1512573080905719808), (⟨58,3600547861092376576,864691131810595019,6⟩,3527359969101094912), (⟨57,3600547861092376576,720575943734739147,6⟩,1222082108864077824), (⟨51,3600547861092376576,578712555472568523,6⟩,3562830214213148672), (⟨43,3600547861092376576,576469551751905483,6⟩,3600400526534254592)] := by decide +kernel
theorem checked : forestFailed literal6 10 9 ⟨27,4611614773563629568,3355459787,5⟩ 4035154021226651648 = true := by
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
end Forest17Proof0_010
