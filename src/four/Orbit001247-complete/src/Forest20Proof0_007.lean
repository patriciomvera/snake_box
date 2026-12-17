import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest20Proof0_007
private theorem child0 : forestFailed literal6 7 10 ⟨51,18136764467196731392,3377699787916491,6⟩ 17523711967920922624 = true := by decide +kernel
private theorem child1 : forestFailed literal6 7 10 ⟨48,18136764467196731392,1407374950941899,6⟩ 18059640323578011648 = true := by decide +kernel
private theorem child2 : forestFailed literal6 7 10 ⟨54,18136764467196731392,19140298483713227,6⟩ 13484546052123009024 = true := by decide +kernel
private theorem child3 : forestFailed literal6 7 10 ⟨34,18136764467196731392,1125917154100427,6⟩ 18136764467196731392 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 7 10 2 (⟨18,18158438057583321088,67388619,5⟩,18157312157676478464) = [(⟨51,18136764467196731392,3377699787916491,6⟩,17523711967920922624), (⟨48,18136764467196731392,1407374950941899,6⟩,18059640323578011648), (⟨54,18136764467196731392,19140298483713227,6⟩,13484546052123009024), (⟨34,18136764467196731392,1125917154100427,6⟩,18136764467196731392)] := by decide +kernel
theorem checked : forestFailed literal6 7 12 ⟨18,18158438057583321088,67388619,5⟩ 18157312157676478464 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
#print axioms checked
end Forest20Proof0_007
