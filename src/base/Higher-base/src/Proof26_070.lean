import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded26_70
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨43,4323229623953395712,13197427901579,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 16 ⟨43,4323229623953395712,13197427901579,6⟩).all (safePass 24) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨40,4323229623953395712,5500846507147,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 16 ⟨40,4323229623953395712,5500846507147,6⟩).all (safePass 24) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨46,4323229623953395712,74770079057035,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 16 ⟨46,4323229623953395712,74770079057035,6⟩).all (safePass 24) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨34,4323229623953395712,4418514748555,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 16 ⟨34,4323229623953395712,4418514748555,6⟩).all (safePass 24) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem localCover : frontier literal6 16 2 ⟨10,4323314303528603648,3288368267,5⟩ = [⟨43,4323229623953395712,13197427901579,6⟩, ⟨40,4323229623953395712,5500846507147,6⟩, ⟨46,4323229623953395712,74770079057035,6⟩, ⟨34,4323229623953395712,4418514748555,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 18 ⟨10,4323314303528603648,3288368267,5⟩).all (safePass 24) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
#print axioms checked
end Unfolded26_70
