import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest16Proof0_003
private theorem child0 : forestFailed literal6 11 6 ⟨53,17280222935499669504,9007199526342859,6⟩ 14937788041874636800 = true := by decide +kernel
private theorem child1 : forestFailed literal6 11 6 ⟨53,17261926993294000128,13510799151616203,6⟩ 14919492099668967424 = true := by decide +kernel
private theorem child2 : forestFailed literal6 11 6 ⟨54,17261926993294000128,22517998406357195,6⟩ 12613086277940805632 = true := by decide +kernel
private theorem child3 : forestFailed literal6 11 6 ⟨48,17261926993294000128,4785074873585867,6⟩ 17188180549395808256 = true := by decide +kernel
private theorem child4 : forestFailed literal6 11 6 ⟨36,17261926993294000128,4503668616351947,6⟩ 17261926855855046656 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 11 6 2 (⟨20,17293733734383878144,269504715,5⟩,17289230134754410496) = [(⟨53,17280222935499669504,9007199526342859,6⟩,14937788041874636800), (⟨53,17261926993294000128,13510799151616203,6⟩,14919492099668967424), (⟨54,17261926993294000128,22517998406357195,6⟩,12613086277940805632), (⟨48,17261926993294000128,4785074873585867,6⟩,17188180549395808256), (⟨36,17261926993294000128,4503668616351947,6⟩,17261926855855046656)] := by decide +kernel
theorem checked : forestFailed literal6 11 8 ⟨20,17293733734383878144,269504715,5⟩ 17289230134754410496 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
  · exact child4
#print axioms checked
end Forest16Proof0_003
