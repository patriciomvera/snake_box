import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest22Proof1_000
private theorem child0 : forestFailed literal6 5 12 ⟨27,14843635072170721280,973131915,5⟩ 14267174319800188928 = true := by decide +kernel
private theorem child1 : forestFailed literal6 5 12 ⟨57,14843635072170721280,144115188914770059,6⟩ 14194551576852692992 = true := by decide +kernel
private theorem child2 : forestFailed literal6 5 12 ⟨53,14978743061126053888,9007200062197899,6⟩ 14937647577087344640 = true := by decide +kernel
private theorem child3 : forestFailed literal6 5 12 ⟨63,5611220651823333376,11529215046873829515,6⟩ 387045084073558016 = true := by decide +kernel
private theorem child4 : forestFailed literal6 5 12 ⟨57,5611220651823333376,2449958198094909579,6⟩ 4962137156505305088 = true := by decide +kernel
private theorem child5 : forestFailed literal6 5 12 ⟨53,5611220651823333376,2314850209273794699,6⟩ 5570125167784624128 = true := by decide +kernel
private theorem child6 : forestFailed literal6 5 12 ⟨45,5611220651823333376,2305878194391142539,6⟩ 5611218315361124352 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 5 12 2 (⟨29,17293593269630140416,805359755,5⟩,14987750260380794880) = [(⟨27,14843635072170721280,973131915,5⟩,14267174319800188928), (⟨57,14843635072170721280,144115188914770059,6⟩,14194551576852692992), (⟨53,14978743061126053888,9007200062197899,6⟩,14937647577087344640), (⟨63,5611220651823333376,11529215046873829515,6⟩,387045084073558016), (⟨57,5611220651823333376,2449958198094909579,6⟩,4962137156505305088), (⟨53,5611220651823333376,2314850209273794699,6⟩,5570125167784624128), (⟨45,5611220651823333376,2305878194391142539,6⟩,5611218315361124352)] := by decide +kernel
theorem checked : forestFailed literal6 5 14 ⟨29,17293593269630140416,805359755,5⟩ 14987750260380794880 = true := by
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
end Forest22Proof1_000
