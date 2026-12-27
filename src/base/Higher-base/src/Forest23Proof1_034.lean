import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest23Proof1_034
private theorem child0 : forestFailed literal6 4 13 ⟨18,16109199344166503424,544514187,5⟩ 16108073444192551936 = true := by decide +kernel
private theorem child1 : forestFailed literal6 4 13 ⟨30,16109199344166503424,1617993867,5⟩ 11497513325672006656 = true := by decide +kernel
private theorem child2 : forestFailed literal6 4 13 ⟨54,16109199344166503424,18014399053734027,6⟩ 11460358353935401984 = true := by decide +kernel
private theorem child3 : forestFailed literal6 4 13 ⟨54,14955996296937473024,22517998676910219,6⟩ 10307155306706371584 = true := by decide +kernel
private theorem child4 : forestFailed literal6 4 13 ⟨48,14955996296937473024,4785075144138891,6⟩ 14882249853039281152 = true := by decide +kernel
private theorem child5 : forestFailed literal6 4 13 ⟨60,14955996296937473024,1157425104774275211,6⟩ 10272235092286112768 = true := by decide +kernel
private theorem child6 : forestFailed literal6 4 13 ⟨36,14955996296937473024,4503668886904971,6⟩ 14955978292434568192 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 4 13 2 (⟨20,16131717343381554176,540057739,5⟩,16127213743749989376) = [(⟨18,16109199344166503424,544514187,5⟩,16108073444192551936), (⟨30,16109199344166503424,1617993867,5⟩,11497513325672006656), (⟨54,16109199344166503424,18014399053734027,6⟩,11460358353935401984), (⟨54,14955996296937473024,22517998676910219,6⟩,10307155306706371584), (⟨48,14955996296937473024,4785075144138891,6⟩,14882249853039281152), (⟨60,14955996296937473024,1157425104774275211,6⟩,10272235092286112768), (⟨36,14955996296937473024,4503668886904971,6⟩,14955978292434568192)] := by decide +kernel
theorem checked : forestFailed literal6 4 15 ⟨20,16131717343381554176,540057739,5⟩ 16127213743749989376 = true := by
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
end Forest23Proof1_034
