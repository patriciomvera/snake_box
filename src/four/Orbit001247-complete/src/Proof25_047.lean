import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_47
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨27,12393712059217346560,1543549067,5⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨27,12393712059217346560,1543549067,5⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,12393712059217346560,1409593483,5⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,12393712059217346560,1409593483,5⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨10,12393712059217346560,1409332363,5⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨10,12393712059217346560,1409332363,5⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,12393712059217346560,288230377561043083,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,12393712059217346560,288230377561043083,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,12663928036993795072,1346678923,5⟩ = [9918410103206490251, 12188224315401220235] := by decide +kernel
-- 788 proposed nodes.
private theorem row4_mask0_state0 : safeSecondOn literal6 24 2 8528333966208028256 = false := by decide +kernel
private theorem row4_mask0_state1 : safeSecondOn literal6 24 4 8528333966208028256 = false := by decide +kernel
private theorem row4_mask0_state2 : safeSecondOn literal6 24 8 8528333966208028256 = false := by decide +kernel
private theorem row4_mask0_state3 : safeSecondOn literal6 24 16 8528333966208028256 = false := by decide +kernel
private theorem row4_mask0_state4 : safeSecondOn literal6 24 32 8528333966208028256 = false := by decide +kernel
private theorem row4_mask0_state5_cover : rightFrontier literal6 24 1 0 8528333970503061364 = [(2,8528333966208028256), (4,8528333966208028256), (8,8528333966208028256), (16,8528333966208028256), (32,8528333966208028256)] := by decide +kernel
private theorem row4_mask0_state5 : safeSecondOn literal6 25 0 8528333970503061364 = false := by
  apply right_batch row4_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask0_state0
  · exact row4_mask0_state1
  · exact row4_mask0_state2
  · exact row4_mask0_state3
  · exact row4_mask0_state4
private theorem row4_mask0 : fastPass 25 9918410103206490251 = true := fastPass_from_false row4_mask0_state5
-- 664 proposed nodes.
private theorem row4_mask1_state0 : safeSecondOn literal6 24 2 6258519754013298272 = false := by decide +kernel
private theorem row4_mask1_state1 : safeSecondOn literal6 24 4 6258519754013298272 = false := by decide +kernel
private theorem row4_mask1_state2 : safeSecondOn literal6 24 8 6258519754013298272 = false := by decide +kernel
private theorem row4_mask1_state3 : safeSecondOn literal6 24 16 6258519754013298272 = false := by decide +kernel
private theorem row4_mask1_state4 : safeSecondOn literal6 24 32 6258519754013298272 = false := by decide +kernel
private theorem row4_mask1_state5_cover : rightFrontier literal6 24 1 0 6258519758308331380 = [(2,6258519754013298272), (4,6258519754013298272), (8,6258519754013298272), (16,6258519754013298272), (32,6258519754013298272)] := by decide +kernel
private theorem row4_mask1_state5 : safeSecondOn literal6 25 0 6258519758308331380 = false := by
  apply right_batch row4_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask1_state0
  · exact row4_mask1_state1
  · exact row4_mask1_state2
  · exact row4_mask1_state3
  · exact row4_mask1_state4
private theorem row4_mask1 : fastPass 25 12188224315401220235 = true := fastPass_from_false row4_mask1_state5
private theorem row4_exclude : ([9918410103206490251, 12188224315401220235] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row4_mask0, row4_mask1]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,12663928036993795072,1346678923,5⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,12663928036993795072,18014399855898763,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,12663928036993795072,18014399855898763,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨63,3152255255243392000,13835058056624386187,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨63,3152255255243392000,13835058056624386187,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,3152255255243392000,4899916395921322123,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,3152255255243392000,4899916395921322123,6⟩).all (safePass 25) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,3152255255243392000,4629700418279092363,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,3152255255243392000,4629700418279092363,6⟩).all (safePass 25) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨46,3152255255243392000,4611756388513788043,6⟩ = [] := by decide +kernel
private theorem row9_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 15 ⟨46,3152255255243392000,4611756388513788043,6⟩).all (safePass 25) = true := excluded_by_sheet row9_geometry (same_check _ _ row9_exclude)
private theorem localCover : frontier literal6 15 2 ⟨30,17293628454002230272,1342222475,5⟩ = [⟨27,12393712059217346560,1543549067,5⟩, ⟨18,12393712059217346560,1409593483,5⟩, ⟨10,12393712059217346560,1409332363,5⟩, ⟨58,12393712059217346560,288230377561043083,6⟩, ⟨18,12663928036993795072,1346678923,5⟩, ⟨54,12663928036993795072,18014399855898763,6⟩, ⟨63,3152255255243392000,13835058056624386187,6⟩, ⟨58,3152255255243392000,4899916395921322123,6⟩, ⟨54,3152255255243392000,4629700418279092363,6⟩, ⟨46,3152255255243392000,4611756388513788043,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨30,17293628454002230272,1342222475,5⟩).all (safePass 25) = true := by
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
end Unfolded25_47
