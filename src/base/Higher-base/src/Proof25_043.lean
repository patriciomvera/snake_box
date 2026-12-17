import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_43
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,80817901580582912,16285016253645504651,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,80817901580582912,16285016253645504651,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,80817901580582912,16149908264824389771,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,80817901580582912,16149908264824389771,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨45,80817901580582912,16140936249941737611,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨45,80817901580582912,16140936249941737611,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨29,80817901580582912,16140901066106519691,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨29,80817901580582912,16140901066106519691,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,87599689703358464,14555633996735234187,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,87599689703358464,14555633996735234187,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,87599689703358464,14413770608473063563,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,87599689703358464,14413770608473063563,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨43,87599689703358464,14411527604752400523,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨43,87599689703358464,14411527604752400523,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨27,87599689703358464,14411518808793596043,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 15 ⟨27,87599689703358464,14411518808793596043,6⟩).all (safePass 25) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,222716474751713280,13880094052629659787,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,222716474751713280,13880094052629659787,6⟩).all (safePass 25) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,222716474751713280,13873338653188604043,6⟩ = [13951094002971361419, 13951076548224270475] := by decide +kernel
-- 1043 proposed nodes.
private theorem row9_mask0_state0 : safeSecondOn literal6 24 2 4495650066443157088 = false := by decide +kernel
private theorem row9_mask0_state1 : safeSecondOn literal6 24 4 4495650066443157088 = false := by decide +kernel
private theorem row9_mask0_state2 : safeSecondOn literal6 24 8 4495650066443157088 = false := by decide +kernel
private theorem row9_mask0_state3 : safeSecondOn literal6 24 16 4495650066443157088 = false := by decide +kernel
private theorem row9_mask0_state4 : safeSecondOn literal6 24 32 4495650066443157088 = false := by decide +kernel
private theorem row9_mask0_state5_cover : rightFrontier literal6 24 1 0 4495650070738190196 = [(2,4495650066443157088), (4,4495650066443157088), (8,4495650066443157088), (16,4495650066443157088), (32,4495650066443157088)] := by decide +kernel
private theorem row9_mask0_state5 : safeSecondOn literal6 25 0 4495650070738190196 = false := by
  apply right_batch row9_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row9_mask0_state0
  · exact row9_mask0_state1
  · exact row9_mask0_state2
  · exact row9_mask0_state3
  · exact row9_mask0_state4
private theorem row9_mask0 : fastPass 25 13951094002971361419 = true := fastPass_from_false row9_mask0_state5
-- 1115 proposed nodes.
private theorem row9_mask1_state0 : safeSecondOn literal6 24 2 4495667521190248032 = false := by decide +kernel
private theorem row9_mask1_state1 : safeSecondOn literal6 24 4 4495667521190248032 = false := by decide +kernel
private theorem row9_mask1_state2 : safeSecondOn literal6 24 8 4495667521190248032 = false := by decide +kernel
private theorem row9_mask1_state3 : safeSecondOn literal6 24 16 4495667521190248032 = false := by decide +kernel
private theorem row9_mask1_state4 : safeSecondOn literal6 23 33 4495384938111975008 = false := by decide +kernel
private theorem row9_mask1_state5 : safeSecondOn literal6 23 40 4495384938111975008 = false := by decide +kernel
private theorem row9_mask1_state6 : safeSecondOn literal6 23 48 4495384938111975008 = false := by decide +kernel
private theorem row9_mask1_state7_cover : rightFrontier literal6 23 1 32 4495667521190248032 = [(33,4495384938111975008), (40,4495384938111975008), (48,4495384938111975008)] := by decide +kernel
private theorem row9_mask1_state7 : safeSecondOn literal6 24 32 4495667521190248032 = false := by
  apply right_batch row9_mask1_state7_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact row9_mask1_state4
  · exact row9_mask1_state5
  · exact row9_mask1_state6
private theorem row9_mask1_state8_cover : rightFrontier literal6 24 1 0 4495667525485281140 = [(2,4495667521190248032), (4,4495667521190248032), (8,4495667521190248032), (16,4495667521190248032), (32,4495667521190248032)] := by decide +kernel
private theorem row9_mask1_state8 : safeSecondOn literal6 25 0 4495667525485281140 = false := by
  apply right_batch row9_mask1_state8_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row9_mask1_state0
  · exact row9_mask1_state1
  · exact row9_mask1_state2
  · exact row9_mask1_state3
  · exact row9_mask1_state7
private theorem row9_mask1 : fastPass 25 13951076548224270475 = true := fastPass_from_false row9_mask1_state8
private theorem row9_exclude : ([13951094002971361419, 13951076548224270475] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row9_mask0, row9_mask1]
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,222716474751713280,13873338653188604043,6⟩).all (safePass 25) = true := excluded_by_sheet row9_geometry (same_check _ _ row9_exclude)
private theorem localCover : frontier literal6 15 2 ⟨63,3152308032356220928,13835058056355954827,6⟩ = [⟨57,80817901580582912,16285016253645504651,6⟩, ⟨53,80817901580582912,16149908264824389771,6⟩, ⟨45,80817901580582912,16140936249941737611,6⟩, ⟨29,80817901580582912,16140901066106519691,6⟩, ⟨57,87599689703358464,14555633996735234187,6⟩, ⟨51,87599689703358464,14413770608473063563,6⟩, ⟨43,87599689703358464,14411527604752400523,6⟩, ⟨27,87599689703358464,14411518808793596043,6⟩, ⟨53,222716474751713280,13880094052629659787,6⟩, ⟨51,222716474751713280,13873338653188604043,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨63,3152308032356220928,13835058056355954827,6⟩).all (safePass 25) = true := by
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
end Unfolded25_43
