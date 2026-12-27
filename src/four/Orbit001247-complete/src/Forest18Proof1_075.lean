import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest18Proof1_075
private theorem child0 : forestFailed literal6 9 8 ⟨48,8156150248380568576,580119929282396299,6⟩ 8079589054715270144 = true := by decide +kernel
private theorem child1 : forestFailed literal6 9 8 ⟨54,8156150248380568576,597852852815167627,6⟩ 3539960355443708928 = true := by decide +kernel
private theorem child2 : forestFailed literal6 9 8 ⟨34,8156150248380568576,579838471485554827,6⟩ 8156145575456150528 = true := by decide +kernel
private theorem child3 : forestFailed literal6 9 8 ⟨18,8156150248380568576,579838454305947787,6⟩ 8156150248376374272 = true := by decide +kernel
private theorem child4 : forestFailed literal6 9 8 ⟨48,8165157464815440896,579556979328974987,6⟩ 8088596271150142464 = true := by decide +kernel
private theorem child5 : forestFailed literal6 9 8 ⟨53,8165157464815440896,588282703607005323,6⟩ 5854810718533325824 = true := by decide +kernel
private theorem child6 : forestFailed literal6 9 8 ⟨54,8147424541282669568,632755749927288971,6⟩ 3531234648345809920 = true := by decide +kernel
private theorem child7 : forestFailed literal6 9 8 ⟨53,8147424541282669568,623748550672547979,6⟩ 5837077795000554496 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 9 8 2 (⟨51,8212163785926120448,578712554398843019,6⟩,8174446139046892544) = [(⟨48,8156150248380568576,580119929282396299,6⟩,8079589054715270144), (⟨54,8156150248380568576,597852852815167627,6⟩,3539960355443708928), (⟨34,8156150248380568576,579838471485554827,6⟩,8156145575456150528), (⟨18,8156150248380568576,579838454305947787,6⟩,8156150248376374272), (⟨48,8165157464815440896,579556979328974987,6⟩,8088596271150142464), (⟨53,8165157464815440896,588282703607005323,6⟩,5854810718533325824), (⟨54,8147424541282669568,632755749927288971,6⟩,3531234648345809920), (⟨53,8147424541282669568,623748550672547979,6⟩,5837077795000554496)] := by decide +kernel
theorem checked : forestFailed literal6 9 10 ⟨51,8212163785926120448,578712554398843019,6⟩ 8174446139046892544 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
  · exact child4
  · exact child5
  · exact child6
  · exact child7
#print axioms checked
end Forest18Proof1_075
