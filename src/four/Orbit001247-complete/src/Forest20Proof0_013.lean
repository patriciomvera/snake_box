import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest20Proof0_013
private theorem child0 : forestFailed literal6 7 10 ⟨27,12465892523646394368,1526743243,5⟩ 11889431771342970880 = true := by decide +kernel
private theorem child1 : forestFailed literal6 7 10 ⟨57,12465892523646394368,144115189468381387,6⟩ 9583023613152600064 = true := by decide +kernel
private theorem child2 : forestFailed literal6 7 10 ⟨57,12177379573140561920,216172783472754891,6⟩ 9294510662646767616 = true := by decide +kernel
private theorem child3 : forestFailed literal6 7 10 ⟨58,12177379573140561920,360287971548610763,6⟩ 11599788522883784704 = true := by decide +kernel
private theorem child4 : forestFailed literal6 7 10 ⟨48,12177379573140561920,72339070373609675,6⟩ 12171187123652927488 = true := by decide +kernel
private theorem child5 : forestFailed literal6 7 10 ⟨40,12177379573140561920,72058694908526795,6⟩ 12177355383884750848 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 7 10 2 (⟨24,12682065305927950336,1358971083,5⟩,12610007711856467968) = [(⟨27,12465892523646394368,1526743243,5⟩,11889431771342970880), (⟨57,12465892523646394368,144115189468381387,6⟩,9583023613152600064), (⟨57,12177379573140561920,216172783472754891,6⟩,9294510662646767616), (⟨58,12177379573140561920,360287971548610763,6⟩,11599788522883784704), (⟨48,12177379573140561920,72339070373609675,6⟩,12171187123652927488), (⟨40,12177379573140561920,72058694908526795,6⟩,12177355383884750848)] := by decide +kernel
theorem checked : forestFailed literal6 7 12 ⟨24,12682065305927950336,1358971083,5⟩ 12610007711856467968 = true := by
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
end Forest20Proof0_013
