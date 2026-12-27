import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest16Proof1_025
private theorem child0 : forestFailed literal6 11 6 ⟨53,17280117655113827328,9007199526367371,6⟩ 14937682761488794624 = true := by decide +kernel
private theorem child1 : forestFailed literal6 11 6 ⟨18,17271110455858824192,273985675,5⟩ 17269984555884872704 = true := by decide +kernel
private theorem child2 : forestFailed literal6 11 6 ⟨54,17271110455858824192,18014398783205515,6⟩ 12622269465627722752 = true := by decide +kernel
private theorem child3 : forestFailed literal6 11 6 ⟨53,17261821712908157952,13510799151640715,6⟩ 14919386819283125248 = true := by decide +kernel
private theorem child4 : forestFailed literal6 11 6 ⟨54,17261821712908157952,22517998406381707,6⟩ 12612980722677056512 = true := by decide +kernel
private theorem child5 : forestFailed literal6 11 6 ⟨48,17261821712908157952,4785074873610379,6⟩ 17188075269009966080 = true := by decide +kernel
private theorem child6 : forestFailed literal6 11 6 ⟨36,17261821712908157952,4503668616376459,6⟩ 17261821300591297536 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 11 6 2 (⟨20,17293628454002230272,269529227,5⟩,17289124854368568320) = [(⟨53,17280117655113827328,9007199526367371,6⟩,14937682761488794624), (⟨18,17271110455858824192,273985675,5⟩,17269984555884872704), (⟨54,17271110455858824192,18014398783205515,6⟩,12622269465627722752), (⟨53,17261821712908157952,13510799151640715,6⟩,14919386819283125248), (⟨54,17261821712908157952,22517998406381707,6⟩,12612980722677056512), (⟨48,17261821712908157952,4785074873610379,6⟩,17188075269009966080), (⟨36,17261821712908157952,4503668616376459,6⟩,17261821300591297536)] := by decide +kernel
theorem checked : forestFailed literal6 11 8 ⟨20,17293628454002230272,269529227,5⟩ 17289124854368568320 = true := by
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
end Forest16Proof1_025
