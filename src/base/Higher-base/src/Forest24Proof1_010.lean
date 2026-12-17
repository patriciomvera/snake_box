import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest24Proof1_010
private theorem child0 : forestFailed literal6 3 14 ⟨53,12668414044433285120,9007200600113291,6⟩ 10325979150808252416 = true := by decide +kernel
private theorem child1 : forestFailed literal6 3 14 ⟨53,12650118102227615744,13510800225386635,6⟩ 10307683208602583040 = true := by decide +kernel
private theorem child2 : forestFailed literal6 3 14 ⟨54,12650118102227615744,22517999480127627,6⟩ 12612963130423902208 = true := by decide +kernel
private theorem child3 : forestFailed literal6 3 14 ⟨48,12650118102227615744,4785075947356299,6⟩ 12576371658329423872 = true := by decide +kernel
private theorem child4 : forestFailed literal6 3 14 ⟨36,12650118102227615744,4503669690122379,6⟩ 12650100097724710912 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 3 14 2 (⟨20,12681924843317493760,1343275147,5⟩,12677421243688026112) = [(⟨53,12668414044433285120,9007200600113291,6⟩,10325979150808252416), (⟨53,12650118102227615744,13510800225386635,6⟩,10307683208602583040), (⟨54,12650118102227615744,22517999480127627,6⟩,12612963130423902208), (⟨48,12650118102227615744,4785075947356299,6⟩,12576371658329423872), (⟨36,12650118102227615744,4503669690122379,6⟩,12650100097724710912)] := by decide +kernel
theorem checked : forestFailed literal6 3 16 ⟨20,12681924843317493760,1343275147,5⟩ 12677421243688026112 = true := by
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
end Forest24Proof1_010
