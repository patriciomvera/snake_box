import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_20
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,80817626702684160,16285016253645471947,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,80817626702684160,16285016253645471947,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,80817626702684160,16149908264824357067,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,80817626702684160,16149908264824357067,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨45,80817626702684160,16140936249941704907,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨45,80817626702684160,16140936249941704907,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨29,80817626702684160,16140901066106486987,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨29,80817626702684160,16140901066106486987,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,87599414825459712,14555633996735201483,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,87599414825459712,14555633996735201483,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,87599414825459712,14413770608473030859,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,87599414825459712,14413770608473030859,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨43,87599414825459712,14411527604752367819,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨43,87599414825459712,14411527604752367819,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨27,87599414825459712,14411518808793563339,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 15 ⟨27,87599414825459712,14411518808793563339,6⟩).all (safePass 25) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,222716199873814528,13880094052629627083,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,222716199873814528,13880094052629627083,6⟩).all (safePass 25) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,222716199873814528,13873338653188571339,6⟩ = [13951094002971328715, 13951076548224237771] := by decide +kernel
-- 1164 proposed nodes.
private theorem row9_mask0_state0 : safeSecondOn literal6 24 2 4495650066443189792 = false := by decide +kernel
private theorem row9_mask0_state1 : safeSecondOn literal6 24 4 4495650066443189792 = false := by decide +kernel
private theorem row9_mask0_state2 : safeSecondOn literal6 24 8 4495650066443189792 = false := by decide +kernel
private theorem row9_mask0_state3 : safeSecondOn literal6 24 16 4495650066443189792 = false := by decide +kernel
private theorem row9_mask0_state4 : safeSecondOn literal6 24 32 4495650066443189792 = false := by decide +kernel
private theorem row9_mask0_state5_cover : rightFrontier literal6 24 1 0 4495650070738222900 = [(2,4495650066443189792), (4,4495650066443189792), (8,4495650066443189792), (16,4495650066443189792), (32,4495650066443189792)] := by decide +kernel
private theorem row9_mask0_state5 : safeSecondOn literal6 25 0 4495650070738222900 = false := by
  apply right_batch row9_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row9_mask0_state0
  · exact row9_mask0_state1
  · exact row9_mask0_state2
  · exact row9_mask0_state3
  · exact row9_mask0_state4
private theorem row9_mask0 : fastPass 25 13951094002971328715 = true := fastPass_from_false row9_mask0_state5
-- 1236 proposed nodes.
private theorem row9_mask1_state0 : safeSecondOn literal6 24 2 4495667521190280736 = false := by decide +kernel
private theorem row9_mask1_state1 : safeSecondOn literal6 24 4 4495667521190280736 = false := by decide +kernel
private theorem row9_mask1_state2 : safeSecondOn literal6 24 8 4495667521190280736 = false := by decide +kernel
private theorem row9_mask1_state3 : safeSecondOn literal6 24 16 4495667521190280736 = false := by decide +kernel
private theorem row9_mask1_state4 : safeSecondOn literal6 23 33 4495384938112007712 = false := by decide +kernel
private theorem row9_mask1_state5 : safeSecondOn literal6 23 40 4495384938112007712 = false := by decide +kernel
private theorem row9_mask1_state6 : safeSecondOn literal6 23 48 4495384938112007712 = false := by decide +kernel
private theorem row9_mask1_state7_cover : rightFrontier literal6 23 1 32 4495667521190280736 = [(33,4495384938112007712), (40,4495384938112007712), (48,4495384938112007712)] := by decide +kernel
private theorem row9_mask1_state7 : safeSecondOn literal6 24 32 4495667521190280736 = false := by
  apply right_batch row9_mask1_state7_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact row9_mask1_state4
  · exact row9_mask1_state5
  · exact row9_mask1_state6
private theorem row9_mask1_state8_cover : rightFrontier literal6 24 1 0 4495667525485313844 = [(2,4495667521190280736), (4,4495667521190280736), (8,4495667521190280736), (16,4495667521190280736), (32,4495667521190280736)] := by decide +kernel
private theorem row9_mask1_state8 : safeSecondOn literal6 25 0 4495667525485313844 = false := by
  apply right_batch row9_mask1_state8_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row9_mask1_state0
  · exact row9_mask1_state1
  · exact row9_mask1_state2
  · exact row9_mask1_state3
  · exact row9_mask1_state7
private theorem row9_mask1 : fastPass 25 13951076548224237771 = true := fastPass_from_false row9_mask1_state8
private theorem row9_exclude : ([13951094002971328715, 13951076548224237771] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row9_mask0, row9_mask1]
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,222716199873814528,13873338653188571339,6⟩).all (safePass 25) = true := excluded_by_sheet row9_geometry (same_check _ _ row9_exclude)
private theorem row10_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨45,233931218477129728,13835233978216366283,6⟩ = [13915741543042400459] := by decide +kernel
-- 820 proposed nodes.
private theorem row10_mask0_state0 : safeSecondOn literal6 24 2 4531002526372118048 = false := by decide +kernel
private theorem row10_mask0_state1 : safeSecondOn literal6 24 4 4531002526372118048 = false := by decide +kernel
private theorem row10_mask0_state2 : safeSecondOn literal6 24 8 4531002526372118048 = false := by decide +kernel
private theorem row10_mask0_state3 : safeSecondOn literal6 24 16 4531002526372118048 = false := by decide +kernel
private theorem row10_mask0_state4 : safeSecondOn literal6 24 32 4531002526372118048 = false := by decide +kernel
private theorem row10_mask0_state5_cover : rightFrontier literal6 24 1 0 4531002530667151156 = [(2,4531002526372118048), (4,4531002526372118048), (8,4531002526372118048), (16,4531002526372118048), (32,4531002526372118048)] := by decide +kernel
private theorem row10_mask0_state5 : safeSecondOn literal6 25 0 4531002530667151156 = false := by
  apply right_batch row10_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row10_mask0_state0
  · exact row10_mask0_state1
  · exact row10_mask0_state2
  · exact row10_mask0_state3
  · exact row10_mask0_state4
private theorem row10_mask0 : fastPass 25 13915741543042400459 = true := fastPass_from_false row10_mask0_state5
private theorem row10_exclude : ([13915741543042400459] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row10_mask0]
private theorem row10 : (SnakePairPrunedFirst.candidates literal6 15 ⟨45,233931218477129728,13835233978216366283,6⟩).all (safePass 25) = true := excluded_by_sheet row10_geometry (same_check _ _ row10_exclude)
private theorem row11_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨43,233931218477129728,13835207589937299659,6⟩ = [] := by decide +kernel
private theorem row11_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row11 : (SnakePairPrunedFirst.candidates literal6 15 ⟨43,233931218477129728,13835207589937299659,6⟩).all (safePass 25) = true := excluded_by_sheet row11_geometry (same_check _ _ row11_exclude)
private theorem localCover : frontier literal6 15 2 ⟨63,3152448494966677504,13835058056355922123,6⟩ = [⟨57,80817626702684160,16285016253645471947,6⟩, ⟨53,80817626702684160,16149908264824357067,6⟩, ⟨45,80817626702684160,16140936249941704907,6⟩, ⟨29,80817626702684160,16140901066106486987,6⟩, ⟨57,87599414825459712,14555633996735201483,6⟩, ⟨51,87599414825459712,14413770608473030859,6⟩, ⟨43,87599414825459712,14411527604752367819,6⟩, ⟨27,87599414825459712,14411518808793563339,6⟩, ⟨53,222716199873814528,13880094052629627083,6⟩, ⟨51,222716199873814528,13873338653188571339,6⟩, ⟨45,233931218477129728,13835233978216366283,6⟩, ⟨43,233931218477129728,13835207589937299659,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨63,3152448494966677504,13835058056355922123,6⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
#print axioms checked
end Unfolded25_20
