import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded26_47
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨27,12393712059217346560,1543549067,5⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 16 ⟨27,12393712059217346560,1543549067,5⟩).all (safePass 24) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨18,12393712059217346560,1409593483,5⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 16 ⟨18,12393712059217346560,1409593483,5⟩).all (safePass 24) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨10,12393712059217346560,1409332363,5⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 16 ⟨10,12393712059217346560,1409332363,5⟩).all (safePass 24) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨58,12393712059217346560,288230377561043083,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 16 ⟨58,12393712059217346560,288230377561043083,6⟩).all (safePass 24) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨18,12663928036993795072,1346678923,5⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 16 ⟨18,12663928036993795072,1346678923,5⟩).all (safePass 24) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨54,12663928036993795072,18014399855898763,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 16 ⟨54,12663928036993795072,18014399855898763,6⟩).all (safePass 24) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨63,3152255255243392000,13835058056624386187,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 16 ⟨63,3152255255243392000,13835058056624386187,6⟩).all (safePass 24) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨58,3152255255243392000,4899916395921322123,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 16 ⟨58,3152255255243392000,4899916395921322123,6⟩).all (safePass 24) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨54,3152255255243392000,4629700418279092363,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 16 ⟨54,3152255255243392000,4629700418279092363,6⟩).all (safePass 24) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨46,3152255255243392000,4611756388513788043,6⟩ = [] := by decide +kernel
private theorem row9_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 16 ⟨46,3152255255243392000,4611756388513788043,6⟩).all (safePass 24) = true := excluded_by_sheet row9_geometry (same_check _ _ row9_exclude)
private theorem localCover : frontier literal6 16 2 ⟨30,17293628454002230272,1342222475,5⟩ = [⟨27,12393712059217346560,1543549067,5⟩, ⟨18,12393712059217346560,1409593483,5⟩, ⟨10,12393712059217346560,1409332363,5⟩, ⟨58,12393712059217346560,288230377561043083,6⟩, ⟨18,12663928036993795072,1346678923,5⟩, ⟨54,12663928036993795072,18014399855898763,6⟩, ⟨63,3152255255243392000,13835058056624386187,6⟩, ⟨58,3152255255243392000,4899916395921322123,6⟩, ⟨54,3152255255243392000,4629700418279092363,6⟩, ⟨46,3152255255243392000,4611756388513788043,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 18 ⟨30,17293628454002230272,1342222475,5⟩).all (safePass 24) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
  · exact row9
#print axioms checked
end Unfolded26_47
