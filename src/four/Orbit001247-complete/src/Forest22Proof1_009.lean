import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest22Proof1_009
private theorem child0 : forestFailed literal6 5 12 ⟨27,12465752061035937792,1526775947,5⟩ 11889291308732514304 = true := by decide +kernel
private theorem child1 : forestFailed literal6 5 12 ⟨57,12465752061035937792,144115189468414091,6⟩ 9582883150542143488 = true := by decide +kernel
private theorem child2 : forestFailed literal6 5 12 ⟨57,12177239110530105344,216172783472787595,6⟩ 9294370200036311040 = true := by decide +kernel
private theorem child3 : forestFailed literal6 5 12 ⟨58,12177239110530105344,360287971548643467,6⟩ 11599648060273328128 = true := by decide +kernel
private theorem child4 : forestFailed literal6 5 12 ⟨48,12177239110530105344,72339070373642379,6⟩ 12171046661042470912 = true := by decide +kernel
private theorem child5 : forestFailed literal6 5 12 ⟨40,12177239110530105344,72058694908559499,6⟩ 12177214921274294272 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 5 12 2 (⟨24,12681924843317493760,1359003787,5⟩,12609867249246011392) = [(⟨27,12465752061035937792,1526775947,5⟩,11889291308732514304), (⟨57,12465752061035937792,144115189468414091,6⟩,9582883150542143488), (⟨57,12177239110530105344,216172783472787595,6⟩,9294370200036311040), (⟨58,12177239110530105344,360287971548643467,6⟩,11599648060273328128), (⟨48,12177239110530105344,72339070373642379,6⟩,12171046661042470912), (⟨40,12177239110530105344,72058694908559499,6⟩,12177214921274294272)] := by decide +kernel
theorem checked : forestFailed literal6 5 14 ⟨24,12681924843317493760,1359003787,5⟩ 12609867249246011392 = true := by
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
end Forest22Proof1_009
