import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest25Proof0_006
private theorem child0 : forestFailed literal6 2 15 ⟨29,17942265274630676480,654329035,5⟩ 15636422263267393536 = true := by decide +kernel
private theorem child1 : forestFailed literal6 2 15 ⟨57,17942265274630676480,144115188193313995,6⟩ 15059396364136882176 = true := by decide +kernel
private theorem child2 : forestFailed literal6 2 15 ⟨29,16933458958098636800,889210059,5⟩ 14627615946735353856 = true := by decide +kernel
private theorem child3 : forestFailed literal6 2 15 ⟨20,16933458958098636800,353387723,5⟩ 16928955358469169152 = true := by decide +kernel
private theorem child4 : forestFailed literal6 2 15 ⟨60,16933458958098636800,1152921504959186123,6⟩ 10011408738644140032 = true := by decide +kernel
private theorem child5 : forestFailed literal6 2 15 ⟨57,16789061196072361984,216172782197687499,6⟩ 13906192285578567680 = true := by decide +kernel
private theorem child6 : forestFailed literal6 2 15 ⟨60,16789061196072361984,1224979098728678603,6⟩ 9867010976617865216 = true := by decide +kernel
private theorem child7 : forestFailed literal6 2 15 ⟨48,16789061196072361984,72339069098542283,6⟩ 16782868746584727552 = true := by decide +kernel
private theorem child8 : forestFailed literal6 2 15 ⟨40,16789061196072361984,72058693633459403,6⟩ 16789041404863062016 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 2 15 2 (⟨24,18158438057583321088,83903691,5⟩,18086380463243403264) = [(⟨29,17942265274630676480,654329035,5⟩,15636422263267393536), (⟨57,17942265274630676480,144115188193313995,6⟩,15059396364136882176), (⟨29,16933458958098636800,889210059,5⟩,14627615946735353856), (⟨20,16933458958098636800,353387723,5⟩,16928955358469169152), (⟨60,16933458958098636800,1152921504959186123,6⟩,10011408738644140032), (⟨57,16789061196072361984,216172782197687499,6⟩,13906192285578567680), (⟨60,16789061196072361984,1224979098728678603,6⟩,9867010976617865216), (⟨48,16789061196072361984,72339069098542283,6⟩,16782868746584727552), (⟨40,16789061196072361984,72058693633459403,6⟩,16789041404863062016)] := by decide +kernel
theorem checked : forestFailed literal6 2 17 ⟨24,18158438057583321088,83903691,5⟩ 18086380463243403264 = true := by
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
end Forest25Proof0_006
