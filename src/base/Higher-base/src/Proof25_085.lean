import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_85
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,6885862491549602816,2691989643,5⟩ = [6416057651187449995, 6451523498252992651, 5263417621557313675] := by decide +kernel
-- 750 proposed nodes.
private theorem row0_mask0_state0 : safeSecondOn literal6 24 2 12030686418227068512 = false := by decide +kernel
private theorem row0_mask0_state1 : safeSecondOn literal6 24 4 12030686418227068512 = false := by decide +kernel
private theorem row0_mask0_state2 : safeSecondOn literal6 24 8 12030686418227068512 = false := by decide +kernel
private theorem row0_mask0_state3 : safeSecondOn literal6 24 16 12030686418227068512 = false := by decide +kernel
private theorem row0_mask0_state4 : safeSecondOn literal6 24 32 12030686418227068512 = false := by decide +kernel
private theorem row0_mask0_state5_cover : rightFrontier literal6 24 1 0 12030686422522101620 = [(2,12030686418227068512), (4,12030686418227068512), (8,12030686418227068512), (16,12030686418227068512), (32,12030686418227068512)] := by decide +kernel
private theorem row0_mask0_state5 : safeSecondOn literal6 25 0 12030686422522101620 = false := by
  apply right_batch row0_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask0_state0
  · exact row0_mask0_state1
  · exact row0_mask0_state2
  · exact row0_mask0_state3
  · exact row0_mask0_state4
private theorem row0_mask0 : fastPass 25 6416057651187449995 = true := fastPass_from_false row0_mask0_state5
-- 554 proposed nodes.
private theorem row0_mask1_state0 : safeSecondOn literal6 24 2 11995220571161525856 = false := by decide +kernel
private theorem row0_mask1_state1 : safeSecondOn literal6 24 4 11995220571161525856 = false := by decide +kernel
private theorem row0_mask1_state2 : safeSecondOn literal6 24 8 11995220571161525856 = false := by decide +kernel
private theorem row0_mask1_state3 : safeSecondOn literal6 24 16 11995220571161525856 = false := by decide +kernel
private theorem row0_mask1_state4 : safeSecondOn literal6 24 32 11995220571161525856 = false := by decide +kernel
private theorem row0_mask1_state5_cover : rightFrontier literal6 24 1 0 11995220575456558964 = [(2,11995220571161525856), (4,11995220571161525856), (8,11995220571161525856), (16,11995220571161525856), (32,11995220571161525856)] := by decide +kernel
private theorem row0_mask1_state5 : safeSecondOn literal6 25 0 11995220575456558964 = false := by
  apply right_batch row0_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask1_state0
  · exact row0_mask1_state1
  · exact row0_mask1_state2
  · exact row0_mask1_state3
  · exact row0_mask1_state4
private theorem row0_mask1 : fastPass 25 6451523498252992651 = true := fastPass_from_false row0_mask1_state5
-- 906 proposed nodes.
private theorem row0_mask2_state0 : safeSecondOn literal6 24 2 13183326447857204832 = false := by decide +kernel
private theorem row0_mask2_state1 : safeSecondOn literal6 24 4 13183326447857204832 = false := by decide +kernel
private theorem row0_mask2_state2 : safeSecondOn literal6 24 8 13183326447857204832 = false := by decide +kernel
private theorem row0_mask2_state3 : safeSecondOn literal6 24 16 13183326447857204832 = false := by decide +kernel
private theorem row0_mask2_state4 : safeSecondOn literal6 24 32 13183326447857204832 = false := by decide +kernel
private theorem row0_mask2_state5_cover : rightFrontier literal6 24 1 0 13183326452152237940 = [(2,13183326447857204832), (4,13183326447857204832), (8,13183326447857204832), (16,13183326447857204832), (32,13183326447857204832)] := by decide +kernel
private theorem row0_mask2_state5 : safeSecondOn literal6 25 0 13183326452152237940 = false := by
  apply right_batch row0_mask2_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask2_state0
  · exact row0_mask2_state1
  · exact row0_mask2_state2
  · exact row0_mask2_state3
  · exact row0_mask2_state4
private theorem row0_mask2 : fastPass 25 5263417621557313675 = true := fastPass_from_false row0_mask2_state5
private theorem row0_exclude : ([6416057651187449995, 6451523498252992651, 5263417621557313675] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row0_mask0, row0_mask1, row0_mask2]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,6885862491549602816,2691989643,5⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,6885862491549602816,18014401201209483,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,6885862491549602816,18014401201209483,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,5732659443246830592,22518000824385675,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,5732659443246830592,22518000824385675,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,5732659443246830592,4785077291614347,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,5732659443246830592,4785077291614347,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨60,5732659443246830592,1157425106921750667,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨60,5732659443246830592,1157425106921750667,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨36,5732659443246830592,4503671034380427,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨36,5732659443246830592,4503671034380427,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem localCover : frontier literal6 15 2 ⟨20,6908380489690911744,2687533195,5⟩ = [⟨18,6885862491549602816,2691989643,5⟩, ⟨54,6885862491549602816,18014401201209483,6⟩, ⟨54,5732659443246830592,22518000824385675,6⟩, ⟨48,5732659443246830592,4785077291614347,6⟩, ⟨60,5732659443246830592,1157425106921750667,6⟩, ⟨36,5732659443246830592,4503671034380427,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨20,6908380489690911744,2687533195,5⟩).all (safePass 25) = true := by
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
end Unfolded25_85
