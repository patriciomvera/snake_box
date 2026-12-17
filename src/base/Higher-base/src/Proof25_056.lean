import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_56
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨30,15131918224814243840,1845534859,5⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨30,15131918224814243840,1845534859,5⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,15131918224814243840,772055179,5⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,15131918224814243840,772055179,5⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨10,15131918224814243840,771794059,5⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨10,15131918224814243840,771794059,5⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,15131918224814243840,288230376923504779,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,15131918224814243840,288230376923504779,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,5906285593126765568,864691129159819403,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,5906285593126765568,864691129159819403,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨63,5906285593126765568,9799832789862883467,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨63,5906285593126765568,9799832789862883467,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,5906285593126765568,578712552821792907,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,5906285593126765568,578712552821792907,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨43,5906285593126765568,576469549101129867,6⟩ = [6459300360183128203, 6423834513117585547, 5306730682117300363] := by decide +kernel
-- 548 proposed nodes.
private theorem row7_mask0_state0 : safeSecondOn literal6 24 2 11987443709231390304 = false := by decide +kernel
private theorem row7_mask0_state1 : safeSecondOn literal6 24 4 11987443709231390304 = false := by decide +kernel
private theorem row7_mask0_state2 : safeSecondOn literal6 24 8 11987443709231390304 = false := by decide +kernel
private theorem row7_mask0_state3 : safeSecondOn literal6 24 16 11987443709231390304 = false := by decide +kernel
private theorem row7_mask0_state4 : safeSecondOn literal6 24 32 11987443709231390304 = false := by decide +kernel
private theorem row7_mask0_state5_cover : rightFrontier literal6 24 1 0 11987443713526423412 = [(2,11987443709231390304), (4,11987443709231390304), (8,11987443709231390304), (16,11987443709231390304), (32,11987443709231390304)] := by decide +kernel
private theorem row7_mask0_state5 : safeSecondOn literal6 25 0 11987443713526423412 = false := by
  apply right_batch row7_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row7_mask0_state0
  · exact row7_mask0_state1
  · exact row7_mask0_state2
  · exact row7_mask0_state3
  · exact row7_mask0_state4
private theorem row7_mask0 : fastPass 25 6459300360183128203 = true := fastPass_from_false row7_mask0_state5
-- 533 proposed nodes.
private theorem row7_mask1_state0 : safeSecondOn literal6 24 2 12022909556296932960 = false := by decide +kernel
private theorem row7_mask1_state1 : safeSecondOn literal6 24 4 12022909556296932960 = false := by decide +kernel
private theorem row7_mask1_state2 : safeSecondOn literal6 24 8 12022909556296932960 = false := by decide +kernel
private theorem row7_mask1_state3 : safeSecondOn literal6 24 16 12022909556296932960 = false := by decide +kernel
private theorem row7_mask1_state4 : safeSecondOn literal6 24 32 12022909556296932960 = false := by decide +kernel
private theorem row7_mask1_state5_cover : rightFrontier literal6 24 1 0 12022909560591966068 = [(2,12022909556296932960), (4,12022909556296932960), (8,12022909556296932960), (16,12022909556296932960), (32,12022909556296932960)] := by decide +kernel
private theorem row7_mask1_state5 : safeSecondOn literal6 25 0 12022909560591966068 = false := by
  apply right_batch row7_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row7_mask1_state0
  · exact row7_mask1_state1
  · exact row7_mask1_state2
  · exact row7_mask1_state3
  · exact row7_mask1_state4
private theorem row7_mask1 : fastPass 25 6423834513117585547 = true := fastPass_from_false row7_mask1_state5
-- 721 proposed nodes.
private theorem row7_mask2_state0 : safeSecondOn literal6 24 2 13140013387297218144 = false := by decide +kernel
private theorem row7_mask2_state1 : safeSecondOn literal6 24 4 13140013387297218144 = false := by decide +kernel
private theorem row7_mask2_state2 : safeSecondOn literal6 24 8 13140013387297218144 = false := by decide +kernel
private theorem row7_mask2_state3 : safeSecondOn literal6 24 16 13140013387297218144 = false := by decide +kernel
private theorem row7_mask2_state4 : safeSecondOn literal6 24 32 13140013387297218144 = false := by decide +kernel
private theorem row7_mask2_state5_cover : rightFrontier literal6 24 1 0 13140013391592251252 = [(2,13140013387297218144), (4,13140013387297218144), (8,13140013387297218144), (16,13140013387297218144), (32,13140013387297218144)] := by decide +kernel
private theorem row7_mask2_state5 : safeSecondOn literal6 25 0 13140013391592251252 = false := by
  apply right_batch row7_mask2_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row7_mask2_state0
  · exact row7_mask2_state1
  · exact row7_mask2_state2
  · exact row7_mask2_state3
  · exact row7_mask2_state4
private theorem row7_mask2 : fastPass 25 5306730682117300363 = true := fastPass_from_false row7_mask2_state5
private theorem row7_exclude : ([6459300360183128203, 6423834513117585547, 5306730682117300363] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row7_mask0, row7_mask1, row7_mask2]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 15 ⟨43,5906285593126765568,576469549101129867,6⟩).all (safePass 25) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem localCover : frontier literal6 15 2 ⟨27,15996609354410492928,704684171,5⟩ = [⟨30,15131918224814243840,1845534859,5⟩, ⟨18,15131918224814243840,772055179,5⟩, ⟨10,15131918224814243840,771794059,5⟩, ⟨58,15131918224814243840,288230376923504779,6⟩, ⟨58,5906285593126765568,864691129159819403,6⟩, ⟨63,5906285593126765568,9799832789862883467,6⟩, ⟨51,5906285593126765568,578712552821792907,6⟩, ⟨43,5906285593126765568,576469549101129867,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨27,15996609354410492928,704684171,5⟩).all (safePass 25) = true := by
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
end Unfolded25_56
