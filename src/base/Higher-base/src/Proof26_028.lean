import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded26_28
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨29,17437721651879870464,771802251,5⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 16 ⟨29,17437721651879870464,771802251,5⟩).all (safePass 24) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨57,17437721651879870464,144115188310787211,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 16 ⟨57,17437721651879870464,144115188310787211,6⟩).all (safePass 24) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨57,8212089019655258112,720575940580656267,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 16 ⟨57,8212089019655258112,720575940580656267,6⟩).all (safePass 24) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨63,8212089019655258112,9799832789359576203,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 16 ⟨63,8212089019655258112,9799832789359576203,6⟩).all (safePass 24) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨51,8212089019655258112,578712552318485643,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 16 ⟨51,8212089019655258112,578712552318485643,6⟩).all (safePass 24) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨43,8212089019655258112,576469548597822603,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 16 ⟨43,8212089019655258112,576469548597822603,6⟩).all (safePass 24) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem localCover : frontier literal6 16 2 ⟨27,18158297592829575168,201376907,5⟩ = [⟨29,17437721651879870464,771802251,5⟩, ⟨57,17437721651879870464,144115188310787211,6⟩, ⟨57,8212089019655258112,720575940580656267,6⟩, ⟨63,8212089019655258112,9799832789359576203,6⟩, ⟨51,8212089019655258112,578712552318485643,6⟩, ⟨43,8212089019655258112,576469548597822603,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 18 ⟨27,18158297592829575168,201376907,5⟩).all (safePass 24) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
#print axioms checked
end Unfolded26_28
