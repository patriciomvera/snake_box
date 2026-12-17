import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest18Proof1_027
private theorem child0 : forestFailed literal6 9 8 ⟨27,10087886642154045440,2080415883,5⟩ 9511425889850621952 = true := by decide +kernel
private theorem child1 : forestFailed literal6 9 8 ⟨18,10087886642154045440,1946460299,5⟩ 10086760742247202816 = true := by decide +kernel
private theorem child2 : forestFailed literal6 9 8 ⟨10,10087886642154045440,1946199179,5⟩ 10087882244107534336 = true := by decide +kernel
private theorem child3 : forestFailed literal6 9 8 ⟨58,10087886642154045440,288230378097909899,6⟩ 9438237997859340288 = true := by decide +kernel
private theorem child4 : forestFailed literal6 9 8 ⟨18,10358102619930493952,1883545739,5⟩ 10356976720023651328 = true := by decide +kernel
private theorem child5 : forestFailed literal6 9 8 ⟨54,10358102619930493952,18014400392765579,6⟩ 10316444048499409920 = true := by decide +kernel
private theorem child6 : forestFailed literal6 9 8 ⟨63,846429838180090880,13835058057161253003,6⟩ 233940288857703424 = true := by decide +kernel
private theorem child7 : forestFailed literal6 9 8 ⟨58,846429838180090880,4899916396458188939,6⟩ 196781193885385728 = true := by decide +kernel
private theorem child8 : forestFailed literal6 9 8 ⟨54,846429838180090880,4629700418815959179,6⟩ 804771266749006848 = true := by decide +kernel
private theorem child9 : forestFailed literal6 9 8 ⟨46,846429838180090880,4611756389050654859,6⟩ 846407573069628416 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 9 8 2 (⟨30,14987803036938929152,1879089291,5⟩,10376117018440238080) = [(⟨27,10087886642154045440,2080415883,5⟩,9511425889850621952), (⟨18,10087886642154045440,1946460299,5⟩,10086760742247202816), (⟨10,10087886642154045440,1946199179,5⟩,10087882244107534336), (⟨58,10087886642154045440,288230378097909899,6⟩,9438237997859340288), (⟨18,10358102619930493952,1883545739,5⟩,10356976720023651328), (⟨54,10358102619930493952,18014400392765579,6⟩,10316444048499409920), (⟨63,846429838180090880,13835058057161253003,6⟩,233940288857703424), (⟨58,846429838180090880,4899916396458188939,6⟩,196781193885385728), (⟨54,846429838180090880,4629700418815959179,6⟩,804771266749006848), (⟨46,846429838180090880,4611756389050654859,6⟩,846407573069628416)] := by decide +kernel
theorem checked : forestFailed literal6 9 10 ⟨30,14987803036938929152,1879089291,5⟩ 10376117018440238080 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
  · exact child4
  · exact child5
  · exact child6
  · exact child7
  · exact child8
  · exact child9
#print axioms checked
end Forest18Proof1_027
