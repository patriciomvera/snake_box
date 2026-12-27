import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest14Proof1_040
private theorem child0 : forestFailed literal6 13 4 ⟨57,3242450392925340672,144115191615881355,6⟩ 359581482431546368 = true := by decide +kernel
private theorem child1 : forestFailed literal6 13 4 ⟨57,2953937442285290496,216172785620254859,6⟩ 71068531791496192 = true := by decide +kernel
private theorem child2 : forestFailed literal6 13 4 ⟨58,2953937442285290496,360287973696110731,6⟩ 2376346392028513280 = true := by decide +kernel
private theorem child3 : forestFailed literal6 13 4 ⟨48,2953937442285290496,72339072521109643,6⟩ 2947744992797656064 = true := by decide +kernel
private theorem child4 : forestFailed literal6 13 4 ⟨40,2953937442285290496,72058697056026763,6⟩ 2953913253029479424 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 13 4 2 (⟨24,3458623175072678912,3506471051,5⟩,3386565581001196544) = [(⟨57,3242450392925340672,144115191615881355,6⟩,359581482431546368), (⟨57,2953937442285290496,216172785620254859,6⟩,71068531791496192), (⟨58,2953937442285290496,360287973696110731,6⟩,2376346392028513280), (⟨48,2953937442285290496,72339072521109643,6⟩,2947744992797656064), (⟨40,2953937442285290496,72058697056026763,6⟩,2953913253029479424)] := by decide +kernel
theorem checked : forestFailed literal6 13 6 ⟨24,3458623175072678912,3506471051,5⟩ 3386565581001196544 = true := by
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
end Forest14Proof1_040
