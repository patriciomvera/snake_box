import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest26Proof1_057
private theorem child0 : forestFailed literal6 1 16 ⟨45,5764341870788609024,52779510960267,6⟩ 5764339534326400000 = true := by decide +kernel
private theorem child1 : forestFailed literal6 1 16 ⟨46,5764341870788609024,87963883049099,6⟩ 1152651179436803072 = true := by decide +kernel
private theorem child2 : forestFailed literal6 1 16 ⟨40,5764341870788609024,18694650499211,6⟩ 5692277679680914432 = true := by decide +kernel
private theorem child3 : forestFailed literal6 1 16 ⟨36,5764341870788609024,17663858348171,6⟩ 5759837858844378112 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 1 16 2 (⟨12,5764466184322024448,2952827019,5⟩,5764448592135980032) = [(⟨45,5764341870788609024,52779510960267,6⟩,5764339534326400000), (⟨46,5764341870788609024,87963883049099,6⟩,1152651179436803072), (⟨40,5764341870788609024,18694650499211,6⟩,5692277679680914432), (⟨36,5764341870788609024,17663858348171,6⟩,5759837858844378112)] := by decide +kernel
theorem checked : forestFailed literal6 1 18 ⟨12,5764466184322024448,2952827019,5⟩ 5764448592135980032 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
#print axioms checked
end Forest26Proof1_057
