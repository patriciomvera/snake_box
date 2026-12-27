import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest26Proof1_044
private theorem child0 : forestFailed literal6 1 16 ⟨57,4107141521381265408,144115191414554763,6⟩ 1224272610887471104 = true := by decide +kernel
private theorem child1 : forestFailed literal6 1 16 ⟨57,2953937442286080000,216172785418928267,6⟩ 71068531792285696 = true := by decide +kernel
private theorem child2 : forestFailed literal6 1 16 ⟨60,2953937442286080000,1224979101949919371,6⟩ 643573241258971136 = true := by decide +kernel
private theorem child3 : forestFailed literal6 1 16 ⟨48,2953937442286080000,72339072319783051,6⟩ 2947744992798445568 = true := by decide +kernel
private theorem child4 : forestFailed literal6 1 16 ⟨40,2953937442286080000,72058696854700171,6⟩ 2953913253030268928 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 1 16 2 (⟨24,4323314303528603648,3305144459,5⟩,4251256709457121280) = [(⟨57,4107141521381265408,144115191414554763,6⟩,1224272610887471104), (⟨57,2953937442286080000,216172785418928267,6⟩,71068531792285696), (⟨60,2953937442286080000,1224979101949919371,6⟩,643573241258971136), (⟨48,2953937442286080000,72339072319783051,6⟩,2947744992798445568), (⟨40,2953937442286080000,72058696854700171,6⟩,2953913253030268928)] := by decide +kernel
theorem checked : forestFailed literal6 1 18 ⟨24,4323314303528603648,3305144459,5⟩ 4251256709457121280 = true := by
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
end Forest26Proof1_044
