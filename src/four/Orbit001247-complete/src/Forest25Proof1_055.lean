import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest25Proof1_055
private theorem child0 : forestFailed literal6 2 15 ⟨18,5404178214065012736,3036971147,5⟩ 5403052314153975808 = true := by decide +kernel
private theorem child1 : forestFailed literal6 2 15 ⟨10,5404178214065012736,3036710027,5⟩ 5404173816018501632 = true := by decide +kernel
private theorem child2 : forestFailed literal6 2 15 ⟨58,5404178214065012736,288230379188420747,6⟩ 214901145380847616 = true := by decide +kernel
private theorem child3 : forestFailed literal6 2 15 ⟨57,5259780451501081600,216172785083383947,6⟩ 4682754550220981248 = true := by decide +kernel
private theorem child4 : forestFailed literal6 2 15 ⟨58,5259780451501081600,360287973159239819,6⟩ 70503382816916480 = true := by decide +kernel
private theorem child5 : forestFailed literal6 2 15 ⟨48,5259780451501081600,72339071984238731,6⟩ 5253588002013447168 = true := by decide +kernel
private theorem child6 : forestFailed literal6 2 15 ⟨40,5259780451501081600,72058696519155851,6⟩ 5259756262245270528 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 2 15 2 (⟨24,5764466184322024448,2969600139,5⟩,5692408590216987648) = [(⟨18,5404178214065012736,3036971147,5⟩,5403052314153975808), (⟨10,5404178214065012736,3036710027,5⟩,5404173816018501632), (⟨58,5404178214065012736,288230379188420747,6⟩,214901145380847616), (⟨57,5259780451501081600,216172785083383947,6⟩,4682754550220981248), (⟨58,5259780451501081600,360287973159239819,6⟩,70503382816916480), (⟨48,5259780451501081600,72339071984238731,6⟩,5253588002013447168), (⟨40,5259780451501081600,72058696519155851,6⟩,5259756262245270528)] := by decide +kernel
theorem checked : forestFailed literal6 2 17 ⟨24,5764466184322024448,2969600139,5⟩ 5692408590216987648 = true := by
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
end Forest25Proof1_055
