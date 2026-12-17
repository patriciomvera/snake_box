import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest22Proof1_001
private theorem child0 : forestFailed literal6 5 12 ⟨27,17077420487281475584,453038219,5⟩ 16500959734978052096 = true := by decide +kernel
private theorem child1 : forestFailed literal6 5 12 ⟨57,17077420487281475584,144115188394676363,6⟩ 14194551576787681280 = true := by decide +kernel
private theorem child2 : forestFailed literal6 5 12 ⟨27,16933305299205357568,486592651,5⟩ 16356844546901934080 = true := by decide +kernel
private theorem child3 : forestFailed literal6 5 12 ⟨18,16933305299205357568,352637067,5⟩ 16932179399294320640 = true := by decide +kernel
private theorem child4 : forestFailed literal6 5 12 ⟨58,16933305299205357568,288230376504086667,6⟩ 11744028230521192448 = true := by decide +kernel
private theorem child5 : forestFailed literal6 5 12 ⟨57,16788907536775643136,216172782399049867,6⟩ 13906038626281848832 = true := by decide +kernel
private theorem child6 : forestFailed literal6 5 12 ⟨58,16788907536775643136,360287970474905739,6⟩ 11599630468091478016 = true := by decide +kernel
private theorem child7 : forestFailed literal6 5 12 ⟨48,16788907536775643136,72339069299904651,6⟩ 16782715087288008704 = true := by decide +kernel
private theorem child8 : forestFailed literal6 5 12 ⟨40,16788907536775643136,72058693834821771,6⟩ 16788900939705876480 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 5 12 2 (⟨24,17293593269630140416,285266059,5⟩,17221535675491549184) = [(⟨27,17077420487281475584,453038219,5⟩,16500959734978052096), (⟨57,17077420487281475584,144115188394676363,6⟩,14194551576787681280), (⟨27,16933305299205357568,486592651,5⟩,16356844546901934080), (⟨18,16933305299205357568,352637067,5⟩,16932179399294320640), (⟨58,16933305299205357568,288230376504086667,6⟩,11744028230521192448), (⟨57,16788907536775643136,216172782399049867,6⟩,13906038626281848832), (⟨58,16788907536775643136,360287970474905739,6⟩,11599630468091478016), (⟨48,16788907536775643136,72339069299904651,6⟩,16782715087288008704), (⟨40,16788907536775643136,72058693834821771,6⟩,16788900939705876480)] := by decide +kernel
theorem checked : forestFailed literal6 5 14 ⟨24,17293593269630140416,285266059,5⟩ 17221535675491549184 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
  · exact child4
  · exact child5
  · exact child6
  · exact child7
  · exact child8
#print axioms checked
end Forest22Proof1_001
