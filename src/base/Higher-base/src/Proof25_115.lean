import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_115
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,1373738005754287104,9263060010718494859,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,1373738005754287104,9263060010718494859,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,1373738005754287104,9551008911893495947,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,1373738005754287104,9551008911893495947,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨34,1373738005754287104,9262778552921653387,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨34,1373738005754287104,9262778552921653387,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,1373738005754287104,9262778535742046347,6⟩ = [10631985454023738507] := by decide +kernel
-- 942 proposed nodes.
private theorem row3_mask0_state0 : safeSecondOn literal6 24 2 7814758615390780000 = false := by decide +kernel
private theorem row3_mask0_state1 : safeSecondOn literal6 24 4 7814758615390780000 = false := by decide +kernel
private theorem row3_mask0_state2 : safeSecondOn literal6 24 8 7814758615390780000 = false := by decide +kernel
private theorem row3_mask0_state3 : safeSecondOn literal6 24 16 7814758615390780000 = false := by decide +kernel
private theorem row3_mask0_state4 : safeSecondOn literal6 24 32 7814758615390780000 = false := by decide +kernel
private theorem row3_mask0_state5_cover : rightFrontier literal6 24 1 0 7814758619685813108 = [(2,7814758615390780000), (4,7814758615390780000), (8,7814758615390780000), (16,7814758615390780000), (32,7814758615390780000)] := by decide +kernel
private theorem row3_mask0_state5 : safeSecondOn literal6 25 0 7814758619685813108 = false := by
  apply right_batch row3_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row3_mask0_state0
  · exact row3_mask0_state1
  · exact row3_mask0_state2
  · exact row3_mask0_state3
  · exact row3_mask0_state4
private theorem row3_mask0 : fastPass 25 10631985454023738507 = true := fastPass_from_false row3_mask0_state5
private theorem row3_exclude : ([10631985454023738507] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row3_mask0]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,1373738005754287104,9262778535742046347,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,1517853211010274304,9262497060765073547,6⟩ = [10487527218322113675, 10487588790973269131, 10487518439408960651] := by decide +kernel
-- 607 proposed nodes.
private theorem row4_mask0_state0 : safeSecondOn literal6 24 2 7959216851092404832 = false := by decide +kernel
private theorem row4_mask0_state1 : safeSecondOn literal6 24 4 7959216851092404832 = false := by decide +kernel
private theorem row4_mask0_state2 : safeSecondOn literal6 24 8 7959216851092404832 = false := by decide +kernel
private theorem row4_mask0_state3 : safeSecondOn literal6 24 16 7959216851092404832 = false := by decide +kernel
private theorem row4_mask0_state4 : safeSecondOn literal6 24 32 7959216851092404832 = false := by decide +kernel
private theorem row4_mask0_state5_cover : rightFrontier literal6 24 1 0 7959216855387437940 = [(2,7959216851092404832), (4,7959216851092404832), (8,7959216851092404832), (16,7959216851092404832), (32,7959216851092404832)] := by decide +kernel
private theorem row4_mask0_state5 : safeSecondOn literal6 25 0 7959216855387437940 = false := by
  apply right_batch row4_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask0_state0
  · exact row4_mask0_state1
  · exact row4_mask0_state2
  · exact row4_mask0_state3
  · exact row4_mask0_state4
private theorem row4_mask0 : fastPass 25 10487527218322113675 = true := fastPass_from_false row4_mask0_state5
-- 578 proposed nodes.
private theorem row4_mask1_state0 : safeSecondOn literal6 24 2 7959155278441249376 = false := by decide +kernel
private theorem row4_mask1_state1 : safeSecondOn literal6 24 4 7959155278441249376 = false := by decide +kernel
private theorem row4_mask1_state2 : safeSecondOn literal6 24 8 7959155278441249376 = false := by decide +kernel
private theorem row4_mask1_state3 : safeSecondOn literal6 24 16 7959155278441249376 = false := by decide +kernel
private theorem row4_mask1_state4 : safeSecondOn literal6 24 32 7959155278441249376 = false := by decide +kernel
private theorem row4_mask1_state5_cover : rightFrontier literal6 24 1 0 7959155282736282484 = [(2,7959155278441249376), (4,7959155278441249376), (8,7959155278441249376), (16,7959155278441249376), (32,7959155278441249376)] := by decide +kernel
private theorem row4_mask1_state5 : safeSecondOn literal6 25 0 7959155282736282484 = false := by
  apply right_batch row4_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask1_state0
  · exact row4_mask1_state1
  · exact row4_mask1_state2
  · exact row4_mask1_state3
  · exact row4_mask1_state4
private theorem row4_mask1 : fastPass 25 10487588790973269131 = true := fastPass_from_false row4_mask1_state5
-- 731 proposed nodes.
private theorem row4_mask2_state0 : safeSecondOn literal6 24 2 7959225630005557856 = false := by decide +kernel
private theorem row4_mask2_state1 : safeSecondOn literal6 24 4 7959225630005557856 = false := by decide +kernel
private theorem row4_mask2_state2 : safeSecondOn literal6 24 8 7959225630005557856 = false := by decide +kernel
private theorem row4_mask2_state3 : safeSecondOn literal6 24 16 7959225630005557856 = false := by decide +kernel
private theorem row4_mask2_state4 : safeSecondOn literal6 24 32 7959225630005557856 = false := by decide +kernel
private theorem row4_mask2_state5_cover : rightFrontier literal6 24 1 0 7959225634300590964 = [(2,7959225630005557856), (4,7959225630005557856), (8,7959225630005557856), (16,7959225630005557856), (32,7959225630005557856)] := by decide +kernel
private theorem row4_mask2_state5 : safeSecondOn literal6 25 0 7959225634300590964 = false := by
  apply right_batch row4_mask2_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask2_state0
  · exact row4_mask2_state1
  · exact row4_mask2_state2
  · exact row4_mask2_state3
  · exact row4_mask2_state4
private theorem row4_mask2 : fastPass 25 10487518439408960651 = true := fastPass_from_false row4_mask2_state5
private theorem row4_exclude : ([10487527218322113675, 10487588790973269131, 10487518439408960651] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row4_mask0, row4_mask1, row4_mask2]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,1517853211010274304,9262497060765073547,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,1517853211010274304,9406330773864218763,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,1517853211010274304,9406330773864218763,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem localCover : frontier literal6 15 2 ⟨51,1663938723923104768,9261652635834941579,6⟩ = [⟨48,1373738005754287104,9263060010718494859,6⟩, ⟨58,1373738005754287104,9551008911893495947,6⟩, ⟨34,1373738005754287104,9262778552921653387,6⟩, ⟨18,1373738005754287104,9262778535742046347,6⟩, ⟨48,1517853211010274304,9262497060765073547,6⟩, ⟨57,1517853211010274304,9406330773864218763,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨51,1663938723923104768,9261652635834941579,6⟩).all (safePass 25) = true := by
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
end Unfolded25_115
