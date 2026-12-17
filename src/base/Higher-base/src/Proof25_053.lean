import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_53
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,14965285038797620224,810852491,5⟩ = [14493502175135965323, 5270138934374211723] := by decide +kernel
-- 1207 proposed nodes.
private theorem row0_mask0_state0 : safeSecondOn literal6 24 2 3953241894278553184 = false := by decide +kernel
private theorem row0_mask0_state1 : safeSecondOn literal6 24 4 3953241894278553184 = false := by decide +kernel
private theorem row0_mask0_state2 : safeSecondOn literal6 24 8 3953241894278553184 = false := by decide +kernel
private theorem row0_mask0_state3 : safeSecondOn literal6 24 16 3953241894278553184 = false := by decide +kernel
private theorem row0_mask0_state4 : safeSecondOn literal6 24 32 3953241894278553184 = false := by decide +kernel
private theorem row0_mask0_state5_cover : rightFrontier literal6 24 1 0 3953241898573586292 = [(2,3953241894278553184), (4,3953241894278553184), (8,3953241894278553184), (16,3953241894278553184), (32,3953241894278553184)] := by decide +kernel
private theorem row0_mask0_state5 : safeSecondOn literal6 25 0 3953241898573586292 = false := by
  apply right_batch row0_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask0_state0
  · exact row0_mask0_state1
  · exact row0_mask0_state2
  · exact row0_mask0_state3
  · exact row0_mask0_state4
private theorem row0_mask0 : fastPass 25 14493502175135965323 = true := fastPass_from_false row0_mask0_state5
-- 1131 proposed nodes.
private theorem row0_mask1_state0 : safeSecondOn literal6 24 2 13176605135040306784 = false := by decide +kernel
private theorem row0_mask1_state1 : safeSecondOn literal6 24 4 13176605135040306784 = false := by decide +kernel
private theorem row0_mask1_state2 : safeSecondOn literal6 24 8 13176605135040306784 = false := by decide +kernel
private theorem row0_mask1_state3 : safeSecondOn literal6 24 16 13176605135040306784 = false := by decide +kernel
private theorem row0_mask1_state4 : safeSecondOn literal6 24 32 13176605135040306784 = false := by decide +kernel
private theorem row0_mask1_state5_cover : rightFrontier literal6 24 1 0 13176605139335339892 = [(2,13176605135040306784), (4,13176605135040306784), (8,13176605135040306784), (16,13176605135040306784), (32,13176605135040306784)] := by decide +kernel
private theorem row0_mask1_state5 : safeSecondOn literal6 25 0 13176605139335339892 = false := by
  apply right_batch row0_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask1_state0
  · exact row0_mask1_state1
  · exact row0_mask1_state2
  · exact row0_mask1_state3
  · exact row0_mask1_state4
private theorem row0_mask1 : fastPass 25 5270138934374211723 = true := fastPass_from_false row0_mask1_state5
private theorem row0_exclude : ([14493502175135965323, 5270138934374211723] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row0_mask0, row0_mask1]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,14965285038797620224,810852491,5⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,14965285038797620224,18014399320072331,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,14965285038797620224,18014399320072331,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,14955996295846953984,13510799688507531,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,14955996295846953984,13510799688507531,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,14955996295846953984,22517998943248523,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,14955996295846953984,22517998943248523,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,14955996295846953984,4785075410477195,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,14955996295846953984,4785075410477195,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨36,14955996295846953984,4503669153243275,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨36,14955996295846953984,4503669153243275,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem localCover : frontier literal6 15 2 ⟨20,14987803036938929152,806396043,5⟩ = [⟨18,14965285038797620224,810852491,5⟩, ⟨54,14965285038797620224,18014399320072331,6⟩, ⟨53,14955996295846953984,13510799688507531,6⟩, ⟨54,14955996295846953984,22517998943248523,6⟩, ⟨48,14955996295846953984,4785075410477195,6⟩, ⟨36,14955996295846953984,4503669153243275,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨20,14987803036938929152,806396043,5⟩).all (safePass 25) = true := by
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
end Unfolded25_53
