import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest14Proof1_068
private theorem child0 : forestFailed literal6 13 4 ⟨20,8339399271470075904,2354348171,5⟩ 8334895671572172800 = true := by decide +kernel
private theorem child1 : forestFailed literal6 13 4 ⟨54,8339399271470075904,18014400862781579,6⟩ 3687180581518446592 = true := by decide +kernel
private theorem child2 : forestFailed literal6 13 4 ⟨51,8336865979500859392,3377702069633163,6⟩ 8300274232528474112 = true := by decide +kernel
private theorem child3 : forestFailed literal6 13 4 ⟨48,8336865979500859392,1407377232658571,6⟩ 8259741835882139648 = true := by decide +kernel
private theorem child4 : forestFailed literal6 13 4 ⟨54,8336865979500859392,19140300765429899,6⟩ 3684647289549230080 = true := by decide +kernel
private theorem child5 : forestFailed literal6 13 4 ⟨34,8336865979500859392,1125919435817099,6⟩ 8336861306576441344 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 13 4 2 (⟨18,8358539569891643392,2349105291,5⟩,8357413669980606464) = [(⟨20,8339399271470075904,2354348171,5⟩,8334895671572172800), (⟨54,8339399271470075904,18014400862781579,6⟩,3687180581518446592), (⟨51,8336865979500859392,3377702069633163,6⟩,8300274232528474112), (⟨48,8336865979500859392,1407377232658571,6⟩,8259741835882139648), (⟨54,8336865979500859392,19140300765429899,6⟩,3684647289549230080), (⟨34,8336865979500859392,1125919435817099,6⟩,8336861306576441344)] := by decide +kernel
theorem checked : forestFailed literal6 13 6 ⟨18,8358539569891643392,2349105291,5⟩ 8357413669980606464 = true := by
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
end Forest14Proof1_068
