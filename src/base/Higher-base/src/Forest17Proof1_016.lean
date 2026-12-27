import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest17Proof1_016
private theorem child0 : forestFailed literal6 10 7 ⟨29,13803321150547165184,1618002059,5⟩ 11497478141299916800 = true := by decide +kernel
private theorem child1 : forestFailed literal6 10 7 ⟨53,13803321150547165184,9007200335872139,6⟩ 11460886256922132480 = true := by decide +kernel
private theorem child2 : forestFailed literal6 10 7 ⟨53,12650118102781001728,13510799961145483,6⟩ 10307683209155969024 = true := by decide +kernel
private theorem child3 : forestFailed literal6 10 7 ⟨48,12650118102781001728,4785075683115147,6⟩ 12576371658882809856 = true := by decide +kernel
private theorem child4 : forestFailed literal6 10 7 ⟨60,12650118102781001728,1157425105313251467,6⟩ 10272199907343335424 = true := by decide +kernel
private theorem child5 : forestFailed literal6 10 7 ⟨36,12650118102781001728,4503669425881227,6⟩ 12650100098278096896 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 10 7 2 (⟨20,13816831949968244736,1079033995,5⟩,13812328350338777088) = [(⟨29,13803321150547165184,1618002059,5⟩,11497478141299916800), (⟨53,13803321150547165184,9007200335872139,6⟩,11460886256922132480), (⟨53,12650118102781001728,13510799961145483,6⟩,10307683209155969024), (⟨48,12650118102781001728,4785075683115147,6⟩,12576371658882809856), (⟨60,12650118102781001728,1157425105313251467,6⟩,10272199907343335424), (⟨36,12650118102781001728,4503669425881227,6⟩,12650100098278096896)] := by decide +kernel
theorem checked : forestFailed literal6 10 9 ⟨20,13816831949968244736,1079033995,5⟩ 13812328350338777088 = true := by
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
end Forest17Proof1_016
