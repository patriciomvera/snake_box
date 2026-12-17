import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest22Proof1_066
private theorem child0 : forestFailed literal6 5 12 ⟨46,5611217147013628928,2305966157200392331,6⟩ 999526455661822976 = true := by decide +kernel
private theorem child1 : forestFailed literal6 5 12 ⟨40,5611217147013628928,2305896887967842443,6⟩ 5539155154929189888 = true := by decide +kernel
private theorem child2 : forestFailed literal6 5 12 ⟨36,5611217147013628928,2305895857175691403,6⟩ 5606713272508351488 = true := by decide +kernel
private theorem child3 : forestFailed literal6 5 12 ⟨12,5611217147013628928,2305895788456218763,6⟩ 5611217147013628928 = true := by decide +kernel
private theorem child4 : forestFailed literal6 5 12 ⟨40,5611278788384265216,2305881494805053579,6⟩ 5539216796299826176 = true := by decide +kernel
private theorem child5 : forestFailed literal6 5 12 ⟨43,5611278788384265216,2305889191386448011,6⟩ 5034813638034330624 = true := by decide +kernel
private theorem child6 : forestFailed literal6 5 12 ⟨36,5611288615269438464,2305878402428600459,6⟩ 5606784740764161024 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 5 12 2 (⟨45,5611308612637168640,2305878196270170251,6⟩,5611288683988915200) = [(⟨46,5611217147013628928,2305966157200392331,6⟩,999526455661822976), (⟨40,5611217147013628928,2305896887967842443,6⟩,5539155154929189888), (⟨36,5611217147013628928,2305895857175691403,6⟩,5606713272508351488), (⟨12,5611217147013628928,2305895788456218763,6⟩,5611217147013628928), (⟨40,5611278788384265216,2305881494805053579,6⟩,5539216796299826176), (⟨43,5611278788384265216,2305889191386448011,6⟩,5034813638034330624), (⟨36,5611288615269438464,2305878402428600459,6⟩,5606784740764161024)] := by decide +kernel
theorem checked : forestFailed literal6 5 14 ⟨45,5611308612637168640,2305878196270170251,6⟩ 5611288683988915200 = true := by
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
end Forest22Proof1_066
