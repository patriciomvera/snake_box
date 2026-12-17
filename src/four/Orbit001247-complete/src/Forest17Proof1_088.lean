import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest17Proof1_088
private theorem child0 : forestFailed literal6 10 7 ⟨40,1258527878861295616,9799847084956876939,6⟩ 1186452692637323264 = true := by decide +kernel
private theorem child1 : forestFailed literal6 10 7 ⟨46,1258527878861295616,9799916354189426827,6⟩ 1258510011797344256 = true := by decide +kernel
private theorem child2 : forestFailed literal6 10 7 ⟨34,1258527878861295616,9799846002625118347,6⟩ 1257401704076546048 = true := by decide +kernel
private theorem child3 : forestFailed literal6 10 7 ⟨10,1258527878861295616,9799845985445250187,6⟩ 1258527878794186752 = true := by decide +kernel
private theorem child4 : forestFailed literal6 10 7 ⟨40,1258563080413254656,9799844885933621387,6⟩ 1186487894189282304 = true := by decide +kernel
private theorem child5 : forestFailed literal6 10 7 ⟨45,1258563080413254656,9799878970794082443,6⟩ 1258545350788256768 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 10 7 2 (⟨43,1258605961366737920,9799841587398738059,6⟩,1258599364296971264) = [(⟨40,1258527878861295616,9799847084956876939,6⟩,1186452692637323264), (⟨46,1258527878861295616,9799916354189426827,6⟩,1258510011797344256), (⟨34,1258527878861295616,9799846002625118347,6⟩,1257401704076546048), (⟨10,1258527878861295616,9799845985445250187,6⟩,1258527878794186752), (⟨40,1258563080413254656,9799844885933621387,6⟩,1186487894189282304), (⟨45,1258563080413254656,9799878970794082443,6⟩,1258545350788256768)] := by decide +kernel
theorem checked : forestFailed literal6 10 9 ⟨43,1258605961366737920,9799841587398738059,6⟩ 1258599364296971264 = true := by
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
end Forest17Proof1_088
