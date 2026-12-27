import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest16Proof0_005
private theorem child0 : forestFailed literal6 11 6 ⟨29,17437862114486132736,771769547,5⟩ 15132019105001897984 = true := by decide +kernel
private theorem child1 : forestFailed literal6 11 6 ⟨57,17437862114486132736,144115188310754507,6⟩ 15059396362257833984 = true := by decide +kernel
private theorem child2 : forestFailed literal6 11 6 ⟨29,8358605265707212800,2885698763,5⟩ 6052762256222978048 = true := by decide +kernel
private theorem child3 : forestFailed literal6 11 6 ⟨63,8358605265707212800,9223372039203603659,6⟩ 1404906703558811648 = true := by decide +kernel
private theorem child4 : forestFailed literal6 11 6 ⟨57,8212229482261520384,720575940580623563,6⟩ 5833763730033221632 = true := by decide +kernel
private theorem child5 : forestFailed literal6 11 6 ⟨63,8212229482261520384,9799832789359543499,6⟩ 1258530920113119232 = true := by decide +kernel
private theorem child6 : forestFailed literal6 11 6 ⟨51,8212229482261520384,578712552318452939,6⟩ 8174511835382292480 = true := by decide +kernel
private theorem child7 : forestFailed literal6 11 6 ⟨43,8212229482261520384,576469548597789899,6⟩ 8212086545749909504 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 11 6 2 (⟨27,18158438057583321088,201344203,5⟩,17581977303098859520) = [(⟨29,17437862114486132736,771769547,5⟩,15132019105001897984), (⟨57,17437862114486132736,144115188310754507,6⟩,15059396362257833984), (⟨29,8358605265707212800,2885698763,5⟩,6052762256222978048), (⟨63,8358605265707212800,9223372039203603659,6⟩,1404906703558811648), (⟨57,8212229482261520384,720575940580623563,6⟩,5833763730033221632), (⟨63,8212229482261520384,9799832789359543499,6⟩,1258530920113119232), (⟨51,8212229482261520384,578712552318452939,6⟩,8174511835382292480), (⟨43,8212229482261520384,576469548597789899,6⟩,8212086545749909504)] := by decide +kernel
theorem checked : forestFailed literal6 11 8 ⟨27,18158438057583321088,201344203,5⟩ 17581977303098859520 = true := by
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
end Forest16Proof0_005
