import ForestCert
open SnakeForestCert SnakeForestSearch SnakePairProgram SnakePairLiteral
set_option maxRecDepth 8000
set_option maxHeartbeats 18000000
namespace Forest24Proof1_017
private theorem child0 : forestFailed literal6 3 14 ⟨51,13524942381939425280,3377700798775435,6⟩ 12911889882663616512 = true := by decide +kernel
private theorem child1 : forestFailed literal6 3 14 ⟨48,13524942381939425280,1407375961800843,6⟩ 13447818238320705536 = true := by decide +kernel
private theorem child2 : forestFailed literal6 3 14 ⟨58,13524942381939425280,289356277136801931,6⟩ 12876419637551562752 = true := by decide +kernel
private theorem child3 : forestFailed literal6 3 14 ⟨34,13524942381939425280,1125918164959371,6⟩ 13524937709015007232 = true := by decide +kernel
private theorem checked_cover : forestFrontier literal6 3 14 2 (⟨18,13816831949968244736,1078247563,5⟩,13815706050061402112) = [(⟨51,13524942381939425280,3377700798775435,6⟩,12911889882663616512), (⟨48,13524942381939425280,1407375961800843,6⟩,13447818238320705536), (⟨58,13524942381939425280,289356277136801931,6⟩,12876419637551562752), (⟨34,13524942381939425280,1125918164959371,6⟩,13524937709015007232)] := by decide +kernel
theorem checked : forestFailed literal6 3 16 ⟨18,13816831949968244736,1078247563,5⟩ 13815706050061402112 = true := by
  apply forest_blocks checked_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact child0
  · exact child1
  · exact child2
  · exact child3
#print axioms checked
end Forest24Proof1_017
