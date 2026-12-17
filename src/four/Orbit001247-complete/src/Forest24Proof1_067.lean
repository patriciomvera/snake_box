import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest24Proof1_067
private theorem child0 : forestFailed literal6 3 14 ⟨20,7133560470977380352,2635104395,5⟩ 7129056871343718400 = true := by decide +kernel
private theorem child1 : forestFailed literal6 3 14 ⟨12,7133560470977380352,2634059915,5⟩ 7133542878791335936 = true := by decide +kernel
private theorem child2 : forestFailed literal6 3 14 ⟨60,7133560470977380352,1152921507240902795,6⟩ 211510251522883584 = true := by decide +kernel
private theorem child3 : forestFailed literal6 3 14 ⟨57,6989162708414238720,216172784479404171,6⟩ 4682754550223867904 = true := by decide +kernel
private theorem child4 : forestFailed literal6 3 14 ⟨60,6989162708414238720,1224979101010395275,6⟩ 67112488959741952 = true := by decide +kernel
private theorem child5 : forestFailed literal6 3 14 ⟨48,6989162708414238720,72339071380258955,6⟩ 6982970258926604288 = true := by decide +kernel
private theorem child6 : forestFailed literal6 3 14 ⟨40,6989162708414238720,72058695915176075,6⟩ 6989138519158427648 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 3 14 2 (⟨24,8358539569891643392,2365620363,5⟩,8286481975585280000) = [(⟨20,7133560470977380352,2635104395,5⟩,7129056871343718400), (⟨12,7133560470977380352,2634059915,5⟩,7133542878791335936), (⟨60,7133560470977380352,1152921507240902795,6⟩,211510251522883584), (⟨57,6989162708414238720,216172784479404171,6⟩,4682754550223867904), (⟨60,6989162708414238720,1224979101010395275,6⟩,67112488959741952), (⟨48,6989162708414238720,72339071380258955,6⟩,6982970258926604288), (⟨40,6989162708414238720,72058695915176075,6⟩,6989138519158427648)] := by decide +kernel
theorem checked : forestFailed literal6 3 16 ⟨24,8358539569891643392,2365620363,5⟩ 8286481975585280000 = true := by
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
end Forest24Proof1_067
