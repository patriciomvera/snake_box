import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest23Proof1_087
private theorem child0 : forestFailed literal6 4 13 ⟨48,1238621220840150016,9803491966002954379,6⟩ 1162060027174851584 = true := by decide +kernel
private theorem child1 : forestFailed literal6 4 13 ⟨54,1238621220840150016,9821224889535725707,6⟩ 1234117346330678272 = true := by decide +kernel
private theorem child2 : forestFailed literal6 4 13 ⟨34,1238621220840150016,9803210508206112907,6⟩ 1238616547915731968 = true := by decide +kernel
private theorem child3 : forestFailed literal6 4 13 ⟨18,1238621220840150016,9803210491026505867,6⟩ 1238621220768846848 = true := by decide +kernel
private theorem child4 : forestFailed literal6 4 13 ⟨48,1247628437275022336,9802929016049533067,6⟩ 1171067243609723904 = true := by decide +kernel
private theorem child5 : forestFailed literal6 4 13 ⟨53,1247628437275022336,9811654740327563403,6⟩ 1243124700206601216 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 4 13 2 (⟨51,1258605961366737920,9802084591119401099,6⟩,1256917111506473984) = [(⟨48,1238621220840150016,9803491966002954379,6⟩,1162060027174851584), (⟨54,1238621220840150016,9821224889535725707,6⟩,1234117346330678272), (⟨34,1238621220840150016,9803210508206112907,6⟩,1238616547915731968), (⟨18,1238621220840150016,9803210491026505867,6⟩,1238621220768846848), (⟨48,1247628437275022336,9802929016049533067,6⟩,1171067243609723904), (⟨53,1247628437275022336,9811654740327563403,6⟩,1243124700206601216)] := by decide +kernel
theorem checked : forestFailed literal6 4 15 ⟨51,1258605961366737920,9802084591119401099,6⟩ 1256917111506473984 = true := by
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
end Forest23Proof1_087
