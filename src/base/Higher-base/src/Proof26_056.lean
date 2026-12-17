import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded26_56
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨30,15131918224814243840,1845534859,5⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 16 ⟨30,15131918224814243840,1845534859,5⟩).all (safePass 24) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨18,15131918224814243840,772055179,5⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 16 ⟨18,15131918224814243840,772055179,5⟩).all (safePass 24) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨10,15131918224814243840,771794059,5⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 16 ⟨10,15131918224814243840,771794059,5⟩).all (safePass 24) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨58,15131918224814243840,288230376923504779,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 16 ⟨58,15131918224814243840,288230376923504779,6⟩).all (safePass 24) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨58,5906285593126765568,864691129159819403,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 16 ⟨58,5906285593126765568,864691129159819403,6⟩).all (safePass 24) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨63,5906285593126765568,9799832789862883467,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 16 ⟨63,5906285593126765568,9799832789862883467,6⟩).all (safePass 24) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨51,5906285593126765568,578712552821792907,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 16 ⟨51,5906285593126765568,578712552821792907,6⟩).all (safePass 24) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨43,5906285593126765568,576469549101129867,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 16 ⟨43,5906285593126765568,576469549101129867,6⟩).all (safePass 24) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem localCover : frontier literal6 16 2 ⟨27,15996609354410492928,704684171,5⟩ = [⟨30,15131918224814243840,1845534859,5⟩, ⟨18,15131918224814243840,772055179,5⟩, ⟨10,15131918224814243840,771794059,5⟩, ⟨58,15131918224814243840,288230376923504779,6⟩, ⟨58,5906285593126765568,864691129159819403,6⟩, ⟨63,5906285593126765568,9799832789862883467,6⟩, ⟨51,5906285593126765568,578712552821792907,6⟩, ⟨43,5906285593126765568,576469549101129867,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 18 ⟨27,15996609354410492928,704684171,5⟩).all (safePass 24) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
#print axioms checked
end Unfolded26_56
