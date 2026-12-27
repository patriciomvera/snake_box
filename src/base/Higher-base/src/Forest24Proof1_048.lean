import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest24Proof1_048
private theorem child0 : forestFailed literal6 3 14 ⟨53,4580019482302354432,9007202483339403,6⟩ 2237584588677321728 = true := by decide +kernel
private theorem child1 : forestFailed literal6 3 14 ⟨53,3426816433999320064,13510802108612747,6⟩ 1084381540374287360 = true := by decide +kernel
private theorem child2 : forestFailed literal6 3 14 ⟨48,3426816433999320064,4785077830582411,6⟩ 3353069990101128192 = true := by decide +kernel
private theorem child3 : forestFailed literal6 3 14 ⟨60,3426816433999320064,1157425107460718731,6⟩ 1048898238561653760 = true := by decide +kernel
private theorem child4 : forestFailed literal6 3 14 ⟨36,3426816433999320064,4503671573348491,6⟩ 3426798429496415232 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 3 14 2 (⟨20,4593530281186563072,3226501259,5⟩,4589026681557095424) = [(⟨53,4580019482302354432,9007202483339403,6⟩,2237584588677321728), (⟨53,3426816433999320064,13510802108612747,6⟩,1084381540374287360), (⟨48,3426816433999320064,4785077830582411,6⟩,3353069990101128192), (⟨60,3426816433999320064,1157425107460718731,6⟩,1048898238561653760), (⟨36,3426816433999320064,4503671573348491,6⟩,3426798429496415232)] := by decide +kernel
theorem checked : forestFailed literal6 3 16 ⟨20,4593530281186563072,3226501259,5⟩ 4589026681557095424 = true := by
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
end Forest24Proof1_048
