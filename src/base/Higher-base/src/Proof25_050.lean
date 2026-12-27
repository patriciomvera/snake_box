import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_50
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨63,923043808510477312,12682136550943797387,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨63,923043808510477312,12682136550943797387,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,923043808510477312,3602879702164877451,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,923043808510477312,3602879702164877451,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,923043808510477312,3467771713343762571,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,923043808510477312,3467771713343762571,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨63,769851052435702784,14987979560157491339,6⟩ = [15177146636125384843, 15177138939543990411] := by decide +kernel
-- 854 proposed nodes.
private theorem row3_mask0_state0 : safeSecondOn literal6 24 2 3269597433289133664 = false := by decide +kernel
private theorem row3_mask0_state1 : safeSecondOn literal6 24 4 3269597433289133664 = false := by decide +kernel
private theorem row3_mask0_state2 : safeSecondOn literal6 24 8 3269597433289133664 = false := by decide +kernel
private theorem row3_mask0_state3 : safeSecondOn literal6 24 16 3269597433289133664 = false := by decide +kernel
private theorem row3_mask0_state4 : safeSecondOn literal6 24 32 3269597433289133664 = false := by decide +kernel
private theorem row3_mask0_state5_cover : rightFrontier literal6 24 1 0 3269597437584166772 = [(2,3269597433289133664), (4,3269597433289133664), (8,3269597433289133664), (16,3269597433289133664), (32,3269597433289133664)] := by decide +kernel
private theorem row3_mask0_state5 : safeSecondOn literal6 25 0 3269597437584166772 = false := by
  apply right_batch row3_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row3_mask0_state0
  · exact row3_mask0_state1
  · exact row3_mask0_state2
  · exact row3_mask0_state3
  · exact row3_mask0_state4
private theorem row3_mask0 : fastPass 25 15177146636125384843 = true := fastPass_from_false row3_mask0_state5
-- 1068 proposed nodes.
private theorem row3_mask1_state0 : safeSecondOn literal6 24 2 3269605129870528096 = false := by decide +kernel
private theorem row3_mask1_state1 : safeSecondOn literal6 24 4 3269605129870528096 = false := by decide +kernel
private theorem row3_mask1_state2 : safeSecondOn literal6 24 8 3269605129870528096 = false := by decide +kernel
private theorem row3_mask1_state3 : safeSecondOn literal6 24 16 3269605129870528096 = false := by decide +kernel
private theorem row3_mask1_state4 : safeSecondOn literal6 24 32 3269605129870528096 = false := by decide +kernel
private theorem row3_mask1_state5_cover : rightFrontier literal6 24 1 0 3269605134165561204 = [(2,3269605129870528096), (4,3269605129870528096), (8,3269605129870528096), (16,3269605129870528096), (32,3269605129870528096)] := by decide +kernel
private theorem row3_mask1_state5 : safeSecondOn literal6 25 0 3269605134165561204 = false := by
  apply right_batch row3_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row3_mask1_state0
  · exact row3_mask1_state1
  · exact row3_mask1_state2
  · exact row3_mask1_state3
  · exact row3_mask1_state4
private theorem row3_mask1 : fastPass 25 15177138939543990411 = true := fastPass_from_false row3_mask1_state5
private theorem row3_exclude : ([15177146636125384843, 15177138939543990411] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row3_mask0, row3_mask1]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨63,769851052435702784,14987979560157491339,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,769851052435702784,6052837899454427275,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,769851052435702784,6052837899454427275,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,769851052435702784,5782621921812197515,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,769851052435702784,5782621921812197515,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨46,769851052435702784,5764677892046893195,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨46,769851052435702784,5764677892046893195,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,9866910093979943936,1369094286989111435,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,9866910093979943936,1369094286989111435,6⟩).all (safePass 25) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,9866910093979943936,1513209475064967307,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,9866910093979943936,1513209475064967307,6⟩).all (safePass 25) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,9866910093979943936,1225260573889966219,6⟩ = [] := by decide +kernel
private theorem row9_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,9866910093979943936,1225260573889966219,6⟩).all (safePass 25) = true := excluded_by_sheet row9_geometry (same_check _ _ row9_exclude)
private theorem row10_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨40,9866910093979943936,1224980198424883339,6⟩ = [] := by decide +kernel
private theorem row10_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row10 : (SnakePairPrunedFirst.candidates literal6 15 ⟨40,9866910093979943936,1224980198424883339,6⟩).all (safePass 25) = true := excluded_by_sheet row10_geometry (same_check _ _ row10_exclude)
private theorem row11_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,10272235091235439616,1166432303757439115,6⟩ = [] := by decide +kernel
private theorem row11_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row11 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,10272235091235439616,1166432303757439115,6⟩).all (safePass 25) = true := excluded_by_sheet row11_geometry (same_check _ _ row11_exclude)
private theorem row12_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,10272235091235439616,1175439503012180107,6⟩ = [] := by decide +kernel
private theorem row12_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row12 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,10272235091235439616,1175439503012180107,6⟩).all (safePass 25) = true := excluded_by_sheet row12_geometry (same_check _ _ row12_exclude)
private theorem row13_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,10272235091235439616,1157706579479408779,6⟩ = [] := by decide +kernel
private theorem row13_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row13 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,10272235091235439616,1157706579479408779,6⟩).all (safePass 25) = true := excluded_by_sheet row13_geometry (same_check _ _ row13_exclude)
private theorem row14_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨36,10272235091235439616,1157425173222174859,6⟩ = [] := by decide +kernel
private theorem row14_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row14 : (SnakePairPrunedFirst.candidates literal6 15 ⟨36,10272235091235439616,1157425173222174859,6⟩).all (safePass 25) = true := excluded_by_sheet row14_geometry (same_check _ _ row14_exclude)
private theorem localCover : frontier literal6 15 2 ⟨60,17293628454002230272,1152921504875327627,6⟩ = [⟨63,923043808510477312,12682136550943797387,6⟩, ⟨57,923043808510477312,3602879702164877451,6⟩, ⟨53,923043808510477312,3467771713343762571,6⟩, ⟨63,769851052435702784,14987979560157491339,6⟩, ⟨58,769851052435702784,6052837899454427275,6⟩, ⟨54,769851052435702784,5782621921812197515,6⟩, ⟨46,769851052435702784,5764677892046893195,6⟩, ⟨57,9866910093979943936,1369094286989111435,6⟩, ⟨58,9866910093979943936,1513209475064967307,6⟩, ⟨48,9866910093979943936,1225260573889966219,6⟩, ⟨40,9866910093979943936,1224980198424883339,6⟩, ⟨53,10272235091235439616,1166432303757439115,6⟩, ⟨54,10272235091235439616,1175439503012180107,6⟩, ⟨48,10272235091235439616,1157706579479408779,6⟩, ⟨36,10272235091235439616,1157425173222174859,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨60,17293628454002230272,1152921504875327627,6⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact row10
  · exact row11
  · exact row12
  · exact row13
  · exact row14
#print axioms checked
end Unfolded25_50
