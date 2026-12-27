import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest20Proof0_018
private theorem child0 : forestFailed literal6 7 10 ⟨51,13525082844399935488,3377700861657291,6⟩ 12912030345124126720 = true := by decide +kernel
private theorem child1 : forestFailed literal6 7 10 ⟨48,13525082844399935488,1407376024682699,6⟩ 13447958700781215744 = true := by decide +kernel
private theorem child2 : forestFailed literal6 7 10 ⟨54,13525082844399935488,19140299557454027,6⟩ 13484550447753601024 = true := by decide +kernel
private theorem child3 : forestFailed literal6 7 10 ⟨34,13525082844399935488,1125918227841227,6⟩ 13525078446353424384 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 7 10 2 (⟨18,13546756434786525184,1141129419,5⟩,13545630534879682560) = [(⟨51,13525082844399935488,3377700861657291,6⟩,12912030345124126720), (⟨48,13525082844399935488,1407376024682699,6⟩,13447958700781215744), (⟨54,13525082844399935488,19140299557454027,6⟩,13484550447753601024), (⟨34,13525082844399935488,1125918227841227,6⟩,13525078446353424384)] := by decide +kernel
theorem checked : forestFailed literal6 7 12 ⟨18,13546756434786525184,1141129419,5⟩ 13545630534879682560 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
#print axioms checked
end Forest20Proof0_018
