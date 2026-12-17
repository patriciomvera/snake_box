import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_64
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,3242450392925340672,144115191615881355,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,3242450392925340672,144115191615881355,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,2953937442285290496,216172785620254859,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,2953937442285290496,216172785620254859,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,2953937442285290496,360287973696110731,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,2953937442285290496,360287973696110731,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,2953937442285290496,72339072521109643,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,2953937442285290496,72339072521109643,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨40,2953937442285290496,72058697056026763,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨40,2953937442285290496,72058697056026763,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem localCover : frontier literal6 15 2 ⟨24,3458623175072678912,3506471051,5⟩ = [⟨57,3242450392925340672,144115191615881355,6⟩, ⟨57,2953937442285290496,216172785620254859,6⟩, ⟨58,2953937442285290496,360287973696110731,6⟩, ⟨48,2953937442285290496,72339072521109643,6⟩, ⟨40,2953937442285290496,72058697056026763,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨24,3458623175072678912,3506471051,5⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
#print axioms checked
end Unfolded25_64
