import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest17Proof0_012
private theorem child0 : forestFailed literal6 10 7 ⟨27,10232107108468523008,2046836939,5⟩ 9655646356165099520 = true := by decide +kernel
private theorem child1 : forestFailed literal6 10 7 ⟨57,10232107108468523008,144115189988475083,6⟩ 9583023613150494720 = true := by decide +kernel
private theorem child2 : forestFailed literal6 10 7 ⟨53,10367215097423855616,9007201135902923,6⟩ 10326119613385146368 = true := by decide +kernel
private theorem child3 : forestFailed literal6 10 7 ⟨45,10376187112306507776,35186251161803,6⟩ 10376026446169899008 = true := by decide +kernel
private theorem child4 : forestFailed literal6 10 7 ⟨63,999692688121135104,11529215047947534539,6⟩ 387062401310392320 = true := by decide +kernel
private theorem child5 : forestFailed literal6 10 7 ⟨57,999692688121135104,2449958199168614603,6⟩ 350609192803106816 = true := by decide +kernel
private theorem child6 : forestFailed literal6 10 7 ⟨53,999692688121135104,2314850210347499723,6⟩ 958597204082425856 = true := by decide +kernel
private theorem child7 : forestFailed literal6 10 7 ⟨45,999692688121135104,2305878195464847563,6⟩ 999532021984526336 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 10 7 2 (⟨29,12682065305927950336,1879064779,5⟩,10376222296678596608) = [(⟨27,10232107108468523008,2046836939,5⟩,9655646356165099520), (⟨57,10232107108468523008,144115189988475083,6⟩,9583023613150494720), (⟨53,10367215097423855616,9007201135902923,6⟩,10326119613385146368), (⟨45,10376187112306507776,35186251161803,6⟩,10376026446169899008), (⟨63,999692688121135104,11529215047947534539,6⟩,387062401310392320), (⟨57,999692688121135104,2449958199168614603,6⟩,350609192803106816), (⟨53,999692688121135104,2314850210347499723,6⟩,958597204082425856), (⟨45,999692688121135104,2305878195464847563,6⟩,999532021984526336)] := by decide +kernel
theorem checked : forestFailed literal6 10 9 ⟨29,12682065305927950336,1879064779,5⟩ 10376222296678596608 = true := by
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
end Forest17Proof0_012
