import PairUnfolded
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink
set_option maxRecDepth 7000
set_option maxHeartbeats 15000000
namespace Unfolded25_41
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,13524942381939425280,3377700798775435,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,13524942381939425280,3377700798775435,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry row0_exclude
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,13524942381939425280,1407375961800843,6⟩ = [9918397871292727435] := by decide +kernel
private theorem row1_exclude : ([9918397871292727435] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,13524942381939425280,1407375961800843,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry row1_exclude
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,13524942381939425280,289356277136801931,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,13524942381939425280,289356277136801931,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry row2_exclude
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨34,13524942381939425280,1125918164959371,6⟩ = [9918116413495885963, 11071002733730644107] := by decide +kernel
private theorem row3_exclude : ([9918116413495885963, 11071002733730644107] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨34,13524942381939425280,1125918164959371,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry row3_exclude
private theorem localCover : frontier literal6 15 2 ⟨18,13816831949968244736,1078247563,5⟩ = [⟨51,13524942381939425280,3377700798775435,6⟩, ⟨48,13524942381939425280,1407375961800843,6⟩, ⟨58,13524942381939425280,289356277136801931,6⟩, ⟨34,13524942381939425280,1125918164959371,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨18,13816831949968244736,1078247563,5⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
#print axioms checked
end Unfolded25_41
