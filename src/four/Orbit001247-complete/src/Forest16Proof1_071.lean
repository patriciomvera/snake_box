import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest16Proof1_071
private theorem child0 : forestFailed literal6 11 6 ⟨20,7277675659053499392,2601549963,5⟩ 7273172059419837440 = true := by decide +kernel
private theorem child1 : forestFailed literal6 11 6 ⟨12,7277675659053499392,2600505483,5⟩ 7277658066867454976 = true := by decide +kernel
private theorem child2 : forestFailed literal6 11 6 ⟨60,7277675659053499392,1152921507207348363,6⟩ 355625439599002624 = true := by decide +kernel
private theorem child3 : forestFailed literal6 11 6 ⟨58,6989162708414501888,360287972521705611,6⟩ 2376346392033760256 = true := by decide +kernel
private theorem child4 : forestFailed literal6 11 6 ⟨60,6989162708414501888,1224979100976840843,6⟩ 67112488960005120 = true := by decide +kernel
private theorem child5 : forestFailed literal6 11 6 ⟨48,6989162708414501888,72339071346704523,6⟩ 6982970258926867456 = true := by decide +kernel
private theorem child6 : forestFailed literal6 11 6 ⟨40,6989162708414501888,72058695881621643,6⟩ 6989138519158690816 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 11 6 2 (⟨24,8502654757967762432,2332065931,5⟩,8430597163661399040) = [(⟨20,7277675659053499392,2601549963,5⟩,7273172059419837440), (⟨12,7277675659053499392,2600505483,5⟩,7277658066867454976), (⟨60,7277675659053499392,1152921507207348363,6⟩,355625439599002624), (⟨58,6989162708414501888,360287972521705611,6⟩,2376346392033760256), (⟨60,6989162708414501888,1224979100976840843,6⟩,67112488960005120), (⟨48,6989162708414501888,72339071346704523,6⟩,6982970258926867456), (⟨40,6989162708414501888,72058695881621643,6⟩,6989138519158690816)] := by decide +kernel
theorem checked : forestFailed literal6 11 8 ⟨24,8502654757967762432,2332065931,5⟩ 8430597163661399040 = true := by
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
end Forest16Proof1_071
