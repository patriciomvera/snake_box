import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest17Proof1_008
private theorem child0 : forestFailed literal6 10 7 ⟨27,10231966645858074624,2046869643,5⟩ 9655505893554651136 = true := by decide +kernel
private theorem child1 : forestFailed literal6 10 7 ⟨57,10231966645858074624,144115189988507787,6⟩ 9582883150540046336 = true := by decide +kernel
private theorem child2 : forestFailed literal6 10 7 ⟨53,10367074634813407232,9007201135935627,6⟩ 10325979150774697984 = true := by decide +kernel
private theorem child3 : forestFailed literal6 10 7 ⟨63,999552225510686720,11529215047947567243,6⟩ 387062676188299264 = true := by decide +kernel
private theorem child4 : forestFailed literal6 10 7 ⟨57,999552225510686720,2449958199168647307,6⟩ 350468730192658432 = true := by decide +kernel
private theorem child5 : forestFailed literal6 10 7 ⟨53,999552225510686720,2314850210347532427,6⟩ 958456741471977472 = true := by decide +kernel
private theorem child6 : forestFailed literal6 10 7 ⟨45,999552225510686720,2305878195464880267,6⟩ 999532296862433280 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 10 7 2 (⟨29,12681924843317493760,1879097483,5⟩,10376081834068148224) = [(⟨27,10231966645858074624,2046869643,5⟩,9655505893554651136), (⟨57,10231966645858074624,144115189988507787,6⟩,9582883150540046336), (⟨53,10367074634813407232,9007201135935627,6⟩,10325979150774697984), (⟨63,999552225510686720,11529215047947567243,6⟩,387062676188299264), (⟨57,999552225510686720,2449958199168647307,6⟩,350468730192658432), (⟨53,999552225510686720,2314850210347532427,6⟩,958456741471977472), (⟨45,999552225510686720,2305878195464880267,6⟩,999532296862433280)] := by decide +kernel
theorem checked : forestFailed literal6 10 9 ⟨29,12681924843317493760,1879097483,5⟩ 10376081834068148224 = true := by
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
end Forest17Proof1_008
