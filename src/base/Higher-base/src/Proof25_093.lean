import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_93
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨43,8358454890316435456,13196488377483,6⟩ = [1282169580108678283, 264901147214517387, 264901284651373707] := by decide +kernel
-- 770 proposed nodes.
private theorem row0_mask0_state0 : safeSecondOn literal6 24 2 17164574489305840224 = false := by decide +kernel
private theorem row0_mask0_state1 : safeSecondOn literal6 24 4 17164574489305840224 = false := by decide +kernel
private theorem row0_mask0_state2 : safeSecondOn literal6 24 8 17164574489305840224 = false := by decide +kernel
private theorem row0_mask0_state3 : safeSecondOn literal6 24 16 17164574489305840224 = false := by decide +kernel
private theorem row0_mask0_state4 : safeSecondOn literal6 24 32 17164574489305840224 = false := by decide +kernel
private theorem row0_mask0_state5_cover : rightFrontier literal6 24 1 0 17164574493600873332 = [(2,17164574489305840224), (4,17164574489305840224), (8,17164574489305840224), (16,17164574489305840224), (32,17164574489305840224)] := by decide +kernel
private theorem row0_mask0_state5 : safeSecondOn literal6 25 0 17164574493600873332 = false := by
  apply right_batch row0_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask0_state0
  · exact row0_mask0_state1
  · exact row0_mask0_state2
  · exact row0_mask0_state3
  · exact row0_mask0_state4
private theorem row0_mask0 : fastPass 25 1282169580108678283 = true := fastPass_from_false row0_mask0_state5
-- 616 proposed nodes.
private theorem row0_mask1_state0 : safeSecondOn literal6 24 2 18181842922200001120 = false := by decide +kernel
private theorem row0_mask1_state1 : safeSecondOn literal6 24 4 18181842922200001120 = false := by decide +kernel
private theorem row0_mask1_state2 : safeSecondOn literal6 24 8 18181842922200001120 = false := by decide +kernel
private theorem row0_mask1_state3 : safeSecondOn literal6 24 16 18181842922200001120 = false := by decide +kernel
private theorem row0_mask1_state4 : safeSecondOn literal6 24 32 18181842922200001120 = false := by decide +kernel
private theorem row0_mask1_state5_cover : rightFrontier literal6 24 1 0 18181842926495034228 = [(2,18181842922200001120), (4,18181842922200001120), (8,18181842922200001120), (16,18181842922200001120), (32,18181842922200001120)] := by decide +kernel
private theorem row0_mask1_state5 : safeSecondOn literal6 25 0 18181842926495034228 = false := by
  apply right_batch row0_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask1_state0
  · exact row0_mask1_state1
  · exact row0_mask1_state2
  · exact row0_mask1_state3
  · exact row0_mask1_state4
private theorem row0_mask1 : fastPass 25 264901147214517387 = true := fastPass_from_false row0_mask1_state5
-- 887 proposed nodes.
private theorem row0_mask2_state0 : safeSecondOn literal6 24 2 18181842784763144800 = false := by decide +kernel
private theorem row0_mask2_state1 : safeSecondOn literal6 24 4 18181842784763144800 = false := by decide +kernel
private theorem row0_mask2_state2 : safeSecondOn literal6 24 8 18181842784763144800 = false := by decide +kernel
private theorem row0_mask2_state3 : safeSecondOn literal6 24 16 18181842784763144800 = false := by decide +kernel
private theorem row0_mask2_state4 : safeSecondOn literal6 24 32 18181842784763144800 = false := by decide +kernel
private theorem row0_mask2_state5_cover : rightFrontier literal6 24 1 0 18181842789058177908 = [(2,18181842784763144800), (4,18181842784763144800), (8,18181842784763144800), (16,18181842784763144800), (32,18181842784763144800)] := by decide +kernel
private theorem row0_mask2_state5 : safeSecondOn literal6 25 0 18181842789058177908 = false := by
  apply right_batch row0_mask2_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask2_state0
  · exact row0_mask2_state1
  · exact row0_mask2_state2
  · exact row0_mask2_state3
  · exact row0_mask2_state4
private theorem row0_mask2 : fastPass 25 264901284651373707 = true := fastPass_from_false row0_mask2_state5
private theorem row0_exclude : ([1282169580108678283, 264901147214517387, 264901284651373707] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row0_mask0, row0_mask1, row0_mask2]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨43,8358454890316435456,13196488377483,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨40,8358454890316435456,5499906983051,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨40,8358454890316435456,5499906983051,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨46,8358454890316435456,74769139532939,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨46,8358454890316435456,74769139532939,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨34,8358454890316435456,4417575224459,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨34,8358454890316435456,4417575224459,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem localCover : frontier literal6 15 2 ⟨10,8358539569891643392,2348844171,5⟩ = [⟨43,8358454890316435456,13196488377483,6⟩, ⟨40,8358454890316435456,5499906983051,6⟩, ⟨46,8358454890316435456,74769139532939,6⟩, ⟨34,8358454890316435456,4417575224459,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨10,8358539569891643392,2348844171,5⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
#print axioms checked
end Unfolded25_93
