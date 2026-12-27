import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_28
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨29,17437721651879870464,771802251,5⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨29,17437721651879870464,771802251,5⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,17437721651879870464,144115188310787211,6⟩ = [15171539126822421643, 15171539126824518795] := by decide +kernel
-- 1203 proposed nodes.
private theorem row1_mask0_state0 : safeSecondOn literal6 24 2 3275204942592096864 = false := by decide +kernel
private theorem row1_mask0_state1 : safeSecondOn literal6 24 4 3275204942592096864 = false := by decide +kernel
private theorem row1_mask0_state2 : safeSecondOn literal6 24 8 3275204942592096864 = false := by decide +kernel
private theorem row1_mask0_state3 : safeSecondOn literal6 24 16 3275204942592096864 = false := by decide +kernel
private theorem row1_mask0_state4 : safeSecondOn literal6 24 32 3275204942592096864 = false := by decide +kernel
private theorem row1_mask0_state5_cover : rightFrontier literal6 24 1 0 3275204946887129972 = [(2,3275204942592096864), (4,3275204942592096864), (8,3275204942592096864), (16,3275204942592096864), (32,3275204942592096864)] := by decide +kernel
private theorem row1_mask0_state5 : safeSecondOn literal6 25 0 3275204946887129972 = false := by
  apply right_batch row1_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask0_state0
  · exact row1_mask0_state1
  · exact row1_mask0_state2
  · exact row1_mask0_state3
  · exact row1_mask0_state4
private theorem row1_mask0 : fastPass 25 15171539126822421643 = true := fastPass_from_false row1_mask0_state5
-- 683 proposed nodes.
private theorem row1_mask1_state0 : safeSecondOn literal6 24 2 3275204942589999712 = false := by decide +kernel
private theorem row1_mask1_state1 : safeSecondOn literal6 24 4 3275204942589999712 = false := by decide +kernel
private theorem row1_mask1_state2 : safeSecondOn literal6 24 8 3275204942589999712 = false := by decide +kernel
private theorem row1_mask1_state3 : safeSecondOn literal6 24 16 3275204942589999712 = false := by decide +kernel
private theorem row1_mask1_state4 : safeSecondOn literal6 24 32 3275204942589999712 = false := by decide +kernel
private theorem row1_mask1_state5_cover : rightFrontier literal6 24 1 0 3275204946885032820 = [(2,3275204942589999712), (4,3275204942589999712), (8,3275204942589999712), (16,3275204942589999712), (32,3275204942589999712)] := by decide +kernel
private theorem row1_mask1_state5 : safeSecondOn literal6 25 0 3275204946885032820 = false := by
  apply right_batch row1_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask1_state0
  · exact row1_mask1_state1
  · exact row1_mask1_state2
  · exact row1_mask1_state3
  · exact row1_mask1_state4
private theorem row1_mask1 : fastPass 25 15171539126824518795 = true := fastPass_from_false row1_mask1_state5
private theorem row1_exclude : ([15171539126822421643, 15171539126824518795] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row1_mask0, row1_mask1]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,17437721651879870464,144115188310787211,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,8212089019655258112,720575940580656267,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,8212089019655258112,720575940580656267,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨63,8212089019655258112,9799832789359576203,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨63,8212089019655258112,9799832789359576203,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,8212089019655258112,578712552318485643,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,8212089019655258112,578712552318485643,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨43,8212089019655258112,576469548597822603,6⟩ = [2893311334211961995, 2964788523549377675] := by decide +kernel
-- 739 proposed nodes.
private theorem row5_mask0_state0 : safeSecondOn literal6 24 2 15553432735202556512 = false := by decide +kernel
private theorem row5_mask0_state1 : safeSecondOn literal6 24 4 15553432735202556512 = false := by decide +kernel
private theorem row5_mask0_state2 : safeSecondOn literal6 24 8 15553432735202556512 = false := by decide +kernel
private theorem row5_mask0_state3 : safeSecondOn literal6 24 16 15553432735202556512 = false := by decide +kernel
private theorem row5_mask0_state4 : safeSecondOn literal6 24 32 15553432735202556512 = false := by decide +kernel
private theorem row5_mask0_state5_cover : rightFrontier literal6 24 1 0 15553432739497589620 = [(2,15553432735202556512), (4,15553432735202556512), (8,15553432735202556512), (16,15553432735202556512), (32,15553432735202556512)] := by decide +kernel
private theorem row5_mask0_state5 : safeSecondOn literal6 25 0 15553432739497589620 = false := by
  apply right_batch row5_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row5_mask0_state0
  · exact row5_mask0_state1
  · exact row5_mask0_state2
  · exact row5_mask0_state3
  · exact row5_mask0_state4
private theorem row5_mask0 : fastPass 25 2893311334211961995 = true := fastPass_from_false row5_mask0_state5
-- 743 proposed nodes.
private theorem row5_mask1_state0 : safeSecondOn literal6 24 2 15481955545865140832 = false := by decide +kernel
private theorem row5_mask1_state1 : safeSecondOn literal6 24 4 15481955545865140832 = false := by decide +kernel
private theorem row5_mask1_state2 : safeSecondOn literal6 24 8 15481955545865140832 = false := by decide +kernel
private theorem row5_mask1_state3 : safeSecondOn literal6 24 16 15481955545865140832 = false := by decide +kernel
private theorem row5_mask1_state4 : safeSecondOn literal6 24 32 15481955545865140832 = false := by decide +kernel
private theorem row5_mask1_state5_cover : rightFrontier literal6 24 1 0 15481955550160173940 = [(2,15481955545865140832), (4,15481955545865140832), (8,15481955545865140832), (16,15481955545865140832), (32,15481955545865140832)] := by decide +kernel
private theorem row5_mask1_state5 : safeSecondOn literal6 25 0 15481955550160173940 = false := by
  apply right_batch row5_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row5_mask1_state0
  · exact row5_mask1_state1
  · exact row5_mask1_state2
  · exact row5_mask1_state3
  · exact row5_mask1_state4
private theorem row5_mask1 : fastPass 25 2964788523549377675 = true := fastPass_from_false row5_mask1_state5
private theorem row5_exclude : ([2893311334211961995, 2964788523549377675] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row5_mask0, row5_mask1]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨43,8212089019655258112,576469548597822603,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem localCover : frontier literal6 15 2 ⟨27,18158297592829575168,201376907,5⟩ = [⟨29,17437721651879870464,771802251,5⟩, ⟨57,17437721651879870464,144115188310787211,6⟩, ⟨57,8212089019655258112,720575940580656267,6⟩, ⟨63,8212089019655258112,9799832789359576203,6⟩, ⟨51,8212089019655258112,578712552318485643,6⟩, ⟨43,8212089019655258112,576469548597822603,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨27,18158297592829575168,201376907,5⟩).all (safePass 25) = true := by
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
end Unfolded25_28
