import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest19Proof0_001
private theorem child0 : forestFailed literal6 8 9 ⟨27,5764518685998055424,3087028427,5⟩ 5188057933627523072 = true := by decide +kernel
private theorem child1 : forestFailed literal6 8 9 ⟨63,5764518685998055424,9223372039807586507,6⟩ 540202380759924736 = true := by decide +kernel
private theorem child2 : forestFailed literal6 8 9 ⟨27,14843775534776975360,973099211,5⟩ 14267314782406443008 = true := by decide +kernel
private theorem child3 : forestFailed literal6 8 9 ⟨57,14843775534776975360,144115188914737355,6⟩ 14194692039458947072 = true := by decide +kernel
private theorem child4 : forestFailed literal6 8 9 ⟨53,14978883523732307968,9007200062165195,6⟩ 14937788039693598720 = true := by decide +kernel
private theorem child5 : forestFailed literal6 8 9 ⟨63,5611361114429587456,11529215046873796811,6⟩ 387044809191456768 = true := by decide +kernel
private theorem child6 : forestFailed literal6 8 9 ⟨57,5611361114429587456,2449958198094876875,6⟩ 4962277619111559168 = true := by decide +kernel
private theorem child7 : forestFailed literal6 8 9 ⟨53,5611361114429587456,2314850209273761995,6⟩ 5570265630390878208 = true := by decide +kernel
private theorem child8 : forestFailed literal6 8 9 ⟨45,5611361114429587456,2305878194391109835,6⟩ 5611218040479023104 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 8 9 2 (⟨29,17293733734383878144,805327051,5⟩,14987890722987048960) = [(⟨27,5764518685998055424,3087028427,5⟩,5188057933627523072), (⟨63,5764518685998055424,9223372039807586507,6⟩,540202380759924736), (⟨27,14843775534776975360,973099211,5⟩,14267314782406443008), (⟨57,14843775534776975360,144115188914737355,6⟩,14194692039458947072), (⟨53,14978883523732307968,9007200062165195,6⟩,14937788039693598720), (⟨63,5611361114429587456,11529215046873796811,6⟩,387044809191456768), (⟨57,5611361114429587456,2449958198094876875,6⟩,4962277619111559168), (⟨53,5611361114429587456,2314850209273761995,6⟩,5570265630390878208), (⟨45,5611361114429587456,2305878194391109835,6⟩,5611218040479023104)] := by decide +kernel
theorem checked : forestFailed literal6 8 11 ⟨29,17293733734383878144,805327051,5⟩ 14987890722987048960 = true := by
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
end Forest19Proof0_001
