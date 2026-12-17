import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest22Proof0_016
private theorem child0 : forestFailed literal6 5 12 ⟨29,12826180493836820480,1845510347,5⟩ 10520337484621021184 = true := by decide +kernel
private theorem child1 : forestFailed literal6 5 12 ⟨57,12826180493836820480,144115189384495307,6⟩ 10447714741608521728 = true := by decide +kernel
private theorem child2 : forestFailed literal6 5 12 ⟨57,3600547861612208128,720575941654364363,6⟩ 1222082109383909376 = true := by decide +kernel
private theorem child3 : forestFailed literal6 5 12 ⟨63,3600547861612208128,9799832790433284299,6⟩ 1258535317891194880 = true := by decide +kernel
private theorem child4 : forestFailed literal6 5 12 ⟨51,3600547861612208128,578712553392193739,6⟩ 3562830214732980224 = true := by decide +kernel
private theorem child5 : forestFailed literal6 5 12 ⟨43,3600547861612208128,576469549671530699,6⟩ 3600400527054086144 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 5 12 2 (⟨27,13546756434786525184,1275085003,5⟩,12970295682449547264) = [(⟨29,12826180493836820480,1845510347,5⟩,10520337484621021184), (⟨57,12826180493836820480,144115189384495307,6⟩,10447714741608521728), (⟨57,3600547861612208128,720575941654364363,6⟩,1222082109383909376), (⟨63,3600547861612208128,9799832790433284299,6⟩,1258535317891194880), (⟨51,3600547861612208128,578712553392193739,6⟩,3562830214732980224), (⟨43,3600547861612208128,576469549671530699,6⟩,3600400527054086144)] := by decide +kernel
theorem checked : forestFailed literal6 5 14 ⟨27,13546756434786525184,1275085003,5⟩ 12970295682449547264 = true := by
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
end Forest22Proof0_016
