import PairUnfolded
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink
set_option maxRecDepth 7000
set_option maxHeartbeats 15000000
namespace Unfolded25_7
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,18136764467196731392,3377699787916491,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,18136764467196731392,3377699787916491,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry row0_exclude
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,18136764467196731392,1407374950941899,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,18136764467196731392,1407374950941899,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry row1_exclude
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,18136764467196731392,19140298483713227,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,18136764467196731392,19140298483713227,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry row2_exclude
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨34,18136764467196731392,1125917154100427,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨34,18136764467196731392,1125917154100427,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry row3_exclude
private theorem localCover : frontier literal6 15 2 ⟨18,18158438057583321088,67388619,5⟩ = [⟨51,18136764467196731392,3377699787916491,6⟩, ⟨48,18136764467196731392,1407374950941899,6⟩, ⟨54,18136764467196731392,19140298483713227,6⟩, ⟨34,18136764467196731392,1125917154100427,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨18,18158438057583321088,67388619,5⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
#print axioms checked
end Unfolded25_7
