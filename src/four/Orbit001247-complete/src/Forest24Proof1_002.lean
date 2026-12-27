import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest24Proof1_002
private theorem child0 : forestFailed literal6 3 14 ⟨53,17280082470741737472,9007199526375563,6⟩ 14937647577116704768 = true := by decide +kernel
private theorem child1 : forestFailed literal6 3 14 ⟨18,17271075271486734336,273993867,5⟩ 17269949371512782848 = true := by decide +kernel
private theorem child2 : forestFailed literal6 3 14 ⟨54,17271075271486734336,18014398783213707,6⟩ 12622234281255632896 = true := by decide +kernel
private theorem child3 : forestFailed literal6 3 14 ⟨53,17261786528536068096,13510799151648907,6⟩ 14919351634911035392 = true := by decide +kernel
private theorem child4 : forestFailed literal6 3 14 ⟨54,17261786528536068096,22517998406389899,6⟩ 12612945538304966656 = true := by decide +kernel
private theorem child5 : forestFailed literal6 3 14 ⟨48,17261786528536068096,4785074873618571,6⟩ 17188040084637876224 = true := by decide +kernel
private theorem child6 : forestFailed literal6 3 14 ⟨36,17261786528536068096,4503668616384651,6⟩ 17261786116219207680 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 3 14 2 (⟨20,17293593269630140416,269537419,5⟩,17289089669996478464) = [(⟨53,17280082470741737472,9007199526375563,6⟩,14937647577116704768), (⟨18,17271075271486734336,273993867,5⟩,17269949371512782848), (⟨54,17271075271486734336,18014398783213707,6⟩,12622234281255632896), (⟨53,17261786528536068096,13510799151648907,6⟩,14919351634911035392), (⟨54,17261786528536068096,22517998406389899,6⟩,12612945538304966656), (⟨48,17261786528536068096,4785074873618571,6⟩,17188040084637876224), (⟨36,17261786528536068096,4503668616384651,6⟩,17261786116219207680)] := by decide +kernel
theorem checked : forestFailed literal6 3 16 ⟨20,17293593269630140416,269537419,5⟩ 17289089669996478464 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
  · exact child4
  · exact child5
  · exact child6
#print axioms checked
end Forest24Proof1_002
