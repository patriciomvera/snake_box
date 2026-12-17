import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest21Proof1_091
private theorem child0 : forestFailed literal6 6 11 ⟨48,1373738005754287104,9263060010718494859,6⟩ 1297176812088988672 = true := by decide +kernel
private theorem child1 : forestFailed literal6 6 11 ⟨58,1373738005754287104,9551008911893495947,6⟩ 1301676013602739200 = true := by decide +kernel
private theorem child2 : forestFailed literal6 6 11 ⟨34,1373738005754287104,9262778552921653387,6⟩ 1373733332829869056 = true := by decide +kernel
private theorem child3 : forestFailed literal6 6 11 ⟨18,1373738005754287104,9262778535742046347,6⟩ 1373738005682983936 = true := by decide +kernel
private theorem child4 : forestFailed literal6 6 11 ⟨48,1517853211010274304,9262497060765073547,6⟩ 1441292017344975872 = true := by decide +kernel
private theorem child5 : forestFailed literal6 6 11 ⟨57,1517853211010274304,9406330773864218763,6⟩ 1445793417915536384 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 6 11 2 (⟨51,1663938723923104768,9261652635834941579,6⟩,1662249874062840832) = [(⟨48,1373738005754287104,9263060010718494859,6⟩,1297176812088988672), (⟨58,1373738005754287104,9551008911893495947,6⟩,1301676013602739200), (⟨34,1373738005754287104,9262778552921653387,6⟩,1373733332829869056), (⟨18,1373738005754287104,9262778535742046347,6⟩,1373738005682983936), (⟨48,1517853211010274304,9262497060765073547,6⟩,1441292017344975872), (⟨57,1517853211010274304,9406330773864218763,6⟩,1445793417915536384)] := by decide +kernel
theorem checked : forestFailed literal6 6 13 ⟨51,1663938723923104768,9261652635834941579,6⟩ 1662249874062840832 = true := by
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
end Forest21Proof1_091
