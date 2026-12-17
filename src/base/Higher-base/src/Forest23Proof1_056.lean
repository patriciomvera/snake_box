import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest23Proof1_056
private theorem child0 : forestFailed literal6 4 13 ⟨18,5741948186180715520,2958327947,5⟩ 5740822286206764032 = true := by decide +kernel
private theorem child1 : forestFailed literal6 4 13 ⟨54,5741948186180715520,18014401467547787,6⟩ 1093107195949614080 = true := by decide +kernel
private theorem child2 : forestFailed literal6 4 13 ⟨53,5732659443230049280,13510801835982987,6⟩ 5696067558818710528 = true := by decide +kernel
private theorem child3 : forestFailed literal6 4 13 ⟨54,5732659443230049280,22518001090723979,6⟩ 1083818452998947840 = true := by decide +kernel
private theorem child4 : forestFailed literal6 4 13 ⟨48,5732659443230049280,4785077557952651,6⟩ 5658912999331857408 = true := by decide +kernel
private theorem child5 : forestFailed literal6 4 13 ⟨36,5732659443230049280,4503671300718731,6⟩ 5732641438727144448 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 4 13 2 (⟨20,5764466184322024448,2953871499,5⟩,5759962584690459648) = [(⟨18,5741948186180715520,2958327947,5⟩,5740822286206764032), (⟨54,5741948186180715520,18014401467547787,6⟩,1093107195949614080), (⟨53,5732659443230049280,13510801835982987,6⟩,5696067558818710528), (⟨54,5732659443230049280,22518001090723979,6⟩,1083818452998947840), (⟨48,5732659443230049280,4785077557952651,6⟩,5658912999331857408), (⟨36,5732659443230049280,4503671300718731,6⟩,5732641438727144448)] := by decide +kernel
theorem checked : forestFailed literal6 4 15 ⟨20,5764466184322024448,2953871499,5⟩ 5759962584690459648 = true := by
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
end Forest23Proof1_056
