import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest21Proof1_042
private theorem child0 : forestFailed literal6 6 11 ⟨45,3458498861539263488,52780047831179,6⟩ 1152653515863360512 = true := by decide +kernel
private theorem child1 : forestFailed literal6 6 11 ⟨46,3458498861539263488,87964419920011,6⟩ 3458494188614845440 = true := by decide +kernel
private theorem child2 : forestFailed literal6 6 11 ⟨40,3458498861539263488,18695187370123,6⟩ 3386434670431568896 = true := by decide +kernel
private theorem child3 : forestFailed literal6 6 11 ⟨36,3458498861539263488,17664395219083,6⟩ 3453994849595032576 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 6 11 2 (⟨12,3458623175072678912,3489697931,5⟩,3458605582886634496) = [(⟨45,3458498861539263488,52780047831179,6⟩,1152653515863360512), (⟨46,3458498861539263488,87964419920011,6⟩,3458494188614845440), (⟨40,3458498861539263488,18695187370123,6⟩,3386434670431568896), (⟨36,3458498861539263488,17664395219083,6⟩,3453994849595032576)] := by decide +kernel
theorem checked : forestFailed literal6 6 13 ⟨12,3458623175072678912,3489697931,5⟩ 3458605582886634496 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
#print axioms checked
end Forest21Proof1_042
