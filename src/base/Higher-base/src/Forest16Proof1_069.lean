import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest16Proof1_069
private theorem child0 : forestFailed literal6 11 6 ⟨43,8358454890316435456,13196488377483,6⟩ 8358452691293179904 = true := by decide +kernel
private theorem child1 : forestFailed literal6 11 6 ⟨40,8358454890316435456,5499906983051,6⟩ 8286377505069207552 = true := by decide +kernel
private theorem child2 : forestFailed literal6 11 6 ⟨46,8358454890316435456,74769139532939,6⟩ 3746751004825096192 = true := by decide +kernel
private theorem child3 : forestFailed literal6 11 6 ⟨34,8358454890316435456,4417575224459,6⟩ 8357328715531685888 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 11 6 2 (⟨10,8358539569891643392,2348844171,5⟩,8358535171845132288) = [(⟨43,8358454890316435456,13196488377483,6⟩,8358452691293179904), (⟨40,8358454890316435456,5499906983051,6⟩,8286377505069207552), (⟨46,8358454890316435456,74769139532939,6⟩,3746751004825096192), (⟨34,8358454890316435456,4417575224459,6⟩,8357328715531685888)] := by decide +kernel
theorem checked : forestFailed literal6 11 8 ⟨10,8358539569891643392,2348844171,5⟩ 8358535171845132288 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
#print axioms checked
end Forest16Proof1_069
