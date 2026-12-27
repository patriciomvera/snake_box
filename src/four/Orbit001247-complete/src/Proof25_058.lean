import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_58
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,16109199344166503424,544514187,5⟩ = [15170971486869824651, 15170971624308778123, 15170962845395625099] := by decide +kernel
-- 1028 proposed nodes.
private theorem row0_mask0_state0 : safeSecondOn literal6 24 2 3275772582544693856 = false := by decide +kernel
private theorem row0_mask0_state1 : safeSecondOn literal6 24 4 3275772582544693856 = false := by decide +kernel
private theorem row0_mask0_state2 : safeSecondOn literal6 24 8 3275772582544693856 = false := by decide +kernel
private theorem row0_mask0_state3 : safeSecondOn literal6 24 16 3275772582544693856 = false := by decide +kernel
private theorem row0_mask0_state4 : safeSecondOn literal6 24 32 3275772582544693856 = false := by decide +kernel
private theorem row0_mask0_state5_cover : rightFrontier literal6 24 1 0 3275772586839726964 = [(2,3275772582544693856), (4,3275772582544693856), (8,3275772582544693856), (16,3275772582544693856), (32,3275772582544693856)] := by decide +kernel
private theorem row0_mask0_state5 : safeSecondOn literal6 25 0 3275772586839726964 = false := by
  apply right_batch row0_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask0_state0
  · exact row0_mask0_state1
  · exact row0_mask0_state2
  · exact row0_mask0_state3
  · exact row0_mask0_state4
private theorem row0_mask0 : fastPass 25 15170971486869824651 = true := fastPass_from_false row0_mask0_state5
-- 1102 proposed nodes.
private theorem row0_mask1_state0 : safeSecondOn literal6 24 2 3275772445105740384 = false := by decide +kernel
private theorem row0_mask1_state1 : safeSecondOn literal6 24 4 3275772445105740384 = false := by decide +kernel
private theorem row0_mask1_state2 : safeSecondOn literal6 24 8 3275772445105740384 = false := by decide +kernel
private theorem row0_mask1_state3 : safeSecondOn literal6 24 16 3275772445105740384 = false := by decide +kernel
private theorem row0_mask1_state4 : safeSecondOn literal6 24 32 3275772445105740384 = false := by decide +kernel
private theorem row0_mask1_state5_cover : rightFrontier literal6 24 1 0 3275772449400773492 = [(2,3275772445105740384), (4,3275772445105740384), (8,3275772445105740384), (16,3275772445105740384), (32,3275772445105740384)] := by decide +kernel
private theorem row0_mask1_state5 : safeSecondOn literal6 25 0 3275772449400773492 = false := by
  apply right_batch row0_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask1_state0
  · exact row0_mask1_state1
  · exact row0_mask1_state2
  · exact row0_mask1_state3
  · exact row0_mask1_state4
private theorem row0_mask1 : fastPass 25 15170971624308778123 = true := fastPass_from_false row0_mask1_state5
-- 1080 proposed nodes.
private theorem row0_mask2_state0 : safeSecondOn literal6 24 2 3275781224018893408 = false := by decide +kernel
private theorem row0_mask2_state1 : safeSecondOn literal6 24 4 3275781224018893408 = false := by decide +kernel
private theorem row0_mask2_state2 : safeSecondOn literal6 24 8 3275781224018893408 = false := by decide +kernel
private theorem row0_mask2_state3 : safeSecondOn literal6 24 16 3275781224018893408 = false := by decide +kernel
private theorem row0_mask2_state4 : safeSecondOn literal6 24 32 3275781224018893408 = false := by decide +kernel
private theorem row0_mask2_state5_cover : rightFrontier literal6 24 1 0 3275781228313926516 = [(2,3275781224018893408), (4,3275781224018893408), (8,3275781224018893408), (16,3275781224018893408), (32,3275781224018893408)] := by decide +kernel
private theorem row0_mask2_state5 : safeSecondOn literal6 25 0 3275781228313926516 = false := by
  apply right_batch row0_mask2_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask2_state0
  · exact row0_mask2_state1
  · exact row0_mask2_state2
  · exact row0_mask2_state3
  · exact row0_mask2_state4
private theorem row0_mask2 : fastPass 25 15170962845395625099 = true := fastPass_from_false row0_mask2_state5
private theorem row0_exclude : ([15170971486869824651, 15170971624308778123, 15170962845395625099] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row0_mask0, row0_mask1, row0_mask2]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,16109199344166503424,544514187,5⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨30,16109199344166503424,1617993867,5⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨30,16109199344166503424,1617993867,5⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,16109199344166503424,18014399053734027,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,16109199344166503424,18014399053734027,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,14955996296937473024,22517998676910219,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,14955996296937473024,22517998676910219,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,14955996296937473024,4785075144138891,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,14955996296937473024,4785075144138891,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨60,14955996296937473024,1157425104774275211,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨60,14955996296937473024,1157425104774275211,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨36,14955996296937473024,4503668886904971,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨36,14955996296937473024,4503668886904971,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem localCover : frontier literal6 15 2 ⟨20,16131717343381554176,540057739,5⟩ = [⟨18,16109199344166503424,544514187,5⟩, ⟨30,16109199344166503424,1617993867,5⟩, ⟨54,16109199344166503424,18014399053734027,6⟩, ⟨54,14955996296937473024,22517998676910219,6⟩, ⟨48,14955996296937473024,4785075144138891,6⟩, ⟨60,14955996296937473024,1157425104774275211,6⟩, ⟨36,14955996296937473024,4503668886904971,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨20,16131717343381554176,540057739,5⟩).all (safePass 25) = true := by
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
end Unfolded25_58
