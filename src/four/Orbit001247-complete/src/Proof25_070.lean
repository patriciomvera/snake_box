import PairUnfolded
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink
set_option maxRecDepth 7000
set_option maxHeartbeats 15000000
namespace Unfolded25_70
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨43,4323229623953395712,13197427901579,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨43,4323229623953395712,13197427901579,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry row0_exclude
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨40,4323229623953395712,5500846507147,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨40,4323229623953395712,5500846507147,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry row1_exclude
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨46,4323229623953395712,74770079057035,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨46,4323229623953395712,74770079057035,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry row2_exclude
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨34,4323229623953395712,4418514748555,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨34,4323229623953395712,4418514748555,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry row3_exclude
private theorem localCover : frontier literal6 15 2 ⟨10,4323314303528603648,3288368267,5⟩ = [⟨43,4323229623953395712,13197427901579,6⟩, ⟨40,4323229623953395712,5500846507147,6⟩, ⟨46,4323229623953395712,74770079057035,6⟩, ⟨34,4323229623953395712,4418514748555,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨10,4323314303528603648,3288368267,5⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
#print axioms checked
end Unfolded25_70
