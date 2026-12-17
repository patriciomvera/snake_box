import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_108
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨46,387041579567940608,11529338193518297227,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨46,387041579567940608,11529338193518297227,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨40,387041579567940608,11529268924285747339,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨40,387041579567940608,11529268924285747339,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨36,387041579567940608,11529267893493596299,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨36,387041579567940608,11529267893493596299,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨12,387041579567940608,11529267824774123659,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨12,387041579567940608,11529267824774123659,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨40,387103220938576896,11529253531122958475,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨40,387103220938576896,11529253531122958475,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨43,387103220938576896,11529261227704352907,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨43,387103220938576896,11529261227704352907,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨36,387113047823750144,11529250438746505355,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨36,387113047823750144,11529250438746505355,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem localCover : frontier literal6 15 2 ⟨45,387133045191480320,11529250232588075147,6⟩ = [⟨46,387041579567940608,11529338193518297227,6⟩, ⟨40,387041579567940608,11529268924285747339,6⟩, ⟨36,387041579567940608,11529267893493596299,6⟩, ⟨12,387041579567940608,11529267824774123659,6⟩, ⟨40,387103220938576896,11529253531122958475,6⟩, ⟨43,387103220938576896,11529261227704352907,6⟩, ⟨36,387113047823750144,11529250438746505355,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨45,387133045191480320,11529250232588075147,6⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
#print axioms checked
end Unfolded25_108
