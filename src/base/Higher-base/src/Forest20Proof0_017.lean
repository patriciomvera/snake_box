import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest20Proof0_017
private theorem child0 : forestFailed literal6 7 10 ⟨29,13330583652102316032,1728069835,5⟩ 11024740642886516736 = true := by decide +kernel
private theorem child1 : forestFailed literal6 7 10 ⟨57,13330583652102316032,144115189267054795,6⟩ 10447714741608521728 = true := by decide +kernel
private theorem child2 : forestFailed literal6 7 10 ⟨57,12177379573544001536,216172783271428299,6⟩ 9294510663050207232 = true := by decide +kernel
private theorem child3 : forestFailed literal6 7 10 ⟨60,12177379573544001536,1224979099802419403,6⟩ 9867015372516892672 = true := by decide +kernel
private theorem child4 : forestFailed literal6 7 10 ⟨48,12177379573544001536,72339070172283083,6⟩ 12171187124056367104 = true := by decide +kernel
private theorem child5 : forestFailed literal6 7 10 ⟨40,12177379573544001536,72058694707200203,6⟩ 12177355384288190464 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 7 10 2 (⟨24,13546756434786525184,1157644491,5⟩,13474698840715042816) = [(⟨29,13330583652102316032,1728069835,5⟩,11024740642886516736), (⟨57,13330583652102316032,144115189267054795,6⟩,10447714741608521728), (⟨57,12177379573544001536,216172783271428299,6⟩,9294510663050207232), (⟨60,12177379573544001536,1224979099802419403,6⟩,9867015372516892672), (⟨48,12177379573544001536,72339070172283083,6⟩,12171187124056367104), (⟨40,12177379573544001536,72058694707200203,6⟩,12177355384288190464)] := by decide +kernel
theorem checked : forestFailed literal6 7 12 ⟨24,13546756434786525184,1157644491,5⟩ 13474698840715042816 = true := by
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
end Forest20Proof0_017
