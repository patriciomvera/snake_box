import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest20Proof1_006
private theorem child0 : forestFailed literal6 7 10 ⟨20,18139157294408007680,72664203,5⟩ 18134653694510104576 = true := by decide +kernel
private theorem child1 : forestFailed literal6 7 10 ⟨54,18139157294408007680,18014398581097611,6⟩ 13486938604456378368 = true := by decide +kernel
private theorem child2 : forestFailed literal6 7 10 ⟨51,18136624002438791168,3377699787949195,6⟩ 17523571503162982400 = true := by decide +kernel
private theorem child3 : forestFailed literal6 7 10 ⟨48,18136624002438791168,1407374950974603,6⟩ 18059499858820071424 = true := by decide +kernel
private theorem child4 : forestFailed literal6 7 10 ⟨54,18136624002438791168,19140298483745931,6⟩ 13484405312487161856 = true := by decide +kernel
private theorem child5 : forestFailed literal6 7 10 ⟨34,18136624002438791168,1125917154133131,6⟩ 18136623727560884224 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 7 10 2 (⟨18,18158297592829575168,67421323,5⟩,18157171692918538240) = [(⟨20,18139157294408007680,72664203,5⟩,18134653694510104576), (⟨54,18139157294408007680,18014398581097611,6⟩,13486938604456378368), (⟨51,18136624002438791168,3377699787949195,6⟩,17523571503162982400), (⟨48,18136624002438791168,1407374950974603,6⟩,18059499858820071424), (⟨54,18136624002438791168,19140298483745931,6⟩,13484405312487161856), (⟨34,18136624002438791168,1125917154133131,6⟩,18136623727560884224)] := by decide +kernel
theorem checked : forestFailed literal6 7 12 ⟨18,18158297592829575168,67421323,5⟩ 18157171692918538240 = true := by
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
end Forest20Proof1_006
