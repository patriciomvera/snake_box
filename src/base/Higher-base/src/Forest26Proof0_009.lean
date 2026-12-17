import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest26Proof0_009
private theorem child0 : forestFailed literal6 1 16 ⟨24,2161656576221642752,3808444619,5⟩ 2089598982183714816 = true := by decide +kernel
private theorem child1 : forestFailed literal6 1 16 ⟨57,2161656576221642752,144115191867523275,6⟩ 1512573080903614464 = true := by decide +kernel
private theorem child2 : forestFailed literal6 1 16 ⟨20,2296764565058486272,3761258699,5⟩ 2292260965431115776 = true := by decide +kernel
private theorem child3 : forestFailed literal6 1 16 ⟨53,2296764565058486272,9007203014951115,6⟩ 2255669081019777024 = true := by decide +kernel
private theorem child4 : forestFailed literal6 1 16 ⟨45,2305736579942187008,35188130209995,6⟩ 2305575913805578240 = true := by decide +kernel
private theorem child5 : forestFailed literal6 1 16 ⟨60,999692688004743168,3458764517578653899,6⟩ 923113902153400320 = true := by decide +kernel
private theorem child6 : forestFailed literal6 1 16 ⟨57,999692688004743168,2449958201047662795,6⟩ 350609192686714880 = true := by decide +kernel
private theorem child7 : forestFailed literal6 1 16 ⟨53,999692688004743168,2314850212226547915,6⟩ 958597203966033920 = true := by decide +kernel
private theorem child8 : forestFailed literal6 1 16 ⟨45,999692688004743168,2305878197343895755,6⟩ 999532021868134400 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 1 16 2 (⟨29,4611614773563629568,3758112971,5⟩,2305771764314275840) = [(⟨24,2161656576221642752,3808444619,5⟩,2089598982183714816), (⟨57,2161656576221642752,144115191867523275,6⟩,1512573080903614464), (⟨20,2296764565058486272,3761258699,5⟩,2292260965431115776), (⟨53,2296764565058486272,9007203014951115,6⟩,2255669081019777024), (⟨45,2305736579942187008,35188130209995,6⟩,2305575913805578240), (⟨60,999692688004743168,3458764517578653899,6⟩,923113902153400320), (⟨57,999692688004743168,2449958201047662795,6⟩,350609192686714880), (⟨53,999692688004743168,2314850212226547915,6⟩,958597203966033920), (⟨45,999692688004743168,2305878197343895755,6⟩,999532021868134400)] := by decide +kernel
theorem checked : forestFailed literal6 1 18 ⟨29,4611614773563629568,3758112971,5⟩ 2305771764314275840 = true := by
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
end Forest26Proof0_009
