import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_26
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,17280082470741737472,9007199526375563,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,17280082470741737472,9007199526375563,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,17271075271486734336,273993867,5⟩ = [14096272829952872587, 14024217434938200203, 14024225131519594635, 12178618997961707659, 2957498760920617099] := by decide +kernel
-- 302 proposed nodes.
private theorem row1_mask0_state0 : safeSecondOn literal6 25 0 4350471243756679028 = false := by decide +kernel
private theorem row1_mask0 : fastPass 25 14096272829952872587 = true := fastPass_from_false row1_mask0_state0
-- 523 proposed nodes.
private theorem row1_mask1_state0 : safeSecondOn literal6 24 2 4422526634476318304 = false := by decide +kernel
private theorem row1_mask1_state1 : safeSecondOn literal6 24 4 4422526634476318304 = false := by decide +kernel
private theorem row1_mask1_state2 : safeSecondOn literal6 24 8 4422526634476318304 = false := by decide +kernel
private theorem row1_mask1_state3 : safeSecondOn literal6 24 16 4422526634476318304 = false := by decide +kernel
private theorem row1_mask1_state4 : safeSecondOn literal6 24 32 4422526634476318304 = false := by decide +kernel
private theorem row1_mask1_state5_cover : rightFrontier literal6 24 1 0 4422526638771351412 = [(2,4422526634476318304), (4,4422526634476318304), (8,4422526634476318304), (16,4422526634476318304), (32,4422526634476318304)] := by decide +kernel
private theorem row1_mask1_state5 : safeSecondOn literal6 25 0 4422526638771351412 = false := by
  apply right_batch row1_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask1_state0
  · exact row1_mask1_state1
  · exact row1_mask1_state2
  · exact row1_mask1_state3
  · exact row1_mask1_state4
private theorem row1_mask1 : fastPass 25 14024217434938200203 = true := fastPass_from_false row1_mask1_state5
-- 488 proposed nodes.
private theorem row1_mask2_state0 : safeSecondOn literal6 24 2 4422518937894923872 = false := by decide +kernel
private theorem row1_mask2_state1 : safeSecondOn literal6 24 4 4422518937894923872 = false := by decide +kernel
private theorem row1_mask2_state2 : safeSecondOn literal6 24 8 4422518937894923872 = false := by decide +kernel
private theorem row1_mask2_state3 : safeSecondOn literal6 24 16 4422518937894923872 = false := by decide +kernel
private theorem row1_mask2_state4 : safeSecondOn literal6 24 32 4422518937894923872 = false := by decide +kernel
private theorem row1_mask2_state5_cover : rightFrontier literal6 24 1 0 4422518942189956980 = [(2,4422518937894923872), (4,4422518937894923872), (8,4422518937894923872), (16,4422518937894923872), (32,4422518937894923872)] := by decide +kernel
private theorem row1_mask2_state5 : safeSecondOn literal6 25 0 4422518942189956980 = false := by
  apply right_batch row1_mask2_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask2_state0
  · exact row1_mask2_state1
  · exact row1_mask2_state2
  · exact row1_mask2_state3
  · exact row1_mask2_state4
private theorem row1_mask2 : fastPass 25 14024225131519594635 = true := fastPass_from_false row1_mask2_state5
-- 641 proposed nodes.
private theorem row1_mask3_state0 : safeSecondOn literal6 24 2 6268125071452810848 = false := by decide +kernel
private theorem row1_mask3_state1 : safeSecondOn literal6 24 4 6268125071452810848 = false := by decide +kernel
private theorem row1_mask3_state2 : safeSecondOn literal6 24 8 6268125071452810848 = false := by decide +kernel
private theorem row1_mask3_state3 : safeSecondOn literal6 24 16 6268125071452810848 = false := by decide +kernel
private theorem row1_mask3_state4 : safeSecondOn literal6 24 32 6268125071452810848 = false := by decide +kernel
private theorem row1_mask3_state5_cover : rightFrontier literal6 24 1 0 6268125075747843956 = [(2,6268125071452810848), (4,6268125071452810848), (8,6268125071452810848), (16,6268125071452810848), (32,6268125071452810848)] := by decide +kernel
private theorem row1_mask3_state5 : safeSecondOn literal6 25 0 6268125075747843956 = false := by
  apply right_batch row1_mask3_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask3_state0
  · exact row1_mask3_state1
  · exact row1_mask3_state2
  · exact row1_mask3_state3
  · exact row1_mask3_state4
private theorem row1_mask3 : fastPass 25 12178618997961707659 = true := fastPass_from_false row1_mask3_state5
-- 610 proposed nodes.
private theorem row1_mask4_state0 : safeSecondOn literal6 24 2 15489245308493901408 = false := by decide +kernel
private theorem row1_mask4_state1 : safeSecondOn literal6 24 4 15489245308493901408 = false := by decide +kernel
private theorem row1_mask4_state2 : safeSecondOn literal6 24 8 15489245308493901408 = false := by decide +kernel
private theorem row1_mask4_state3 : safeSecondOn literal6 24 16 15489245308493901408 = false := by decide +kernel
private theorem row1_mask4_state4 : safeSecondOn literal6 24 32 15489245308493901408 = false := by decide +kernel
private theorem row1_mask4_state5_cover : rightFrontier literal6 24 1 0 15489245312788934516 = [(2,15489245308493901408), (4,15489245308493901408), (8,15489245308493901408), (16,15489245308493901408), (32,15489245308493901408)] := by decide +kernel
private theorem row1_mask4_state5 : safeSecondOn literal6 25 0 15489245312788934516 = false := by
  apply right_batch row1_mask4_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask4_state0
  · exact row1_mask4_state1
  · exact row1_mask4_state2
  · exact row1_mask4_state3
  · exact row1_mask4_state4
private theorem row1_mask4 : fastPass 25 2957498760920617099 = true := fastPass_from_false row1_mask4_state5
private theorem row1_exclude : ([14096272829952872587, 14024217434938200203, 14024225131519594635, 12178618997961707659, 2957498760920617099] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row1_mask0, row1_mask1, row1_mask2, row1_mask3, row1_mask4]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,17271075271486734336,273993867,5⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,17271075271486734336,18014398783213707,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,17271075271486734336,18014398783213707,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,17261786528536068096,13510799151648907,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,17261786528536068096,13510799151648907,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,17261786528536068096,22517998406389899,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,17261786528536068096,22517998406389899,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,17261786528536068096,4785074873618571,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,17261786528536068096,4785074873618571,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨36,17261786528536068096,4503668616384651,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨36,17261786528536068096,4503668616384651,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem localCover : frontier literal6 15 2 ⟨20,17293593269630140416,269537419,5⟩ = [⟨53,17280082470741737472,9007199526375563,6⟩, ⟨18,17271075271486734336,273993867,5⟩, ⟨54,17271075271486734336,18014398783213707,6⟩, ⟨53,17261786528536068096,13510799151648907,6⟩, ⟨54,17261786528536068096,22517998406389899,6⟩, ⟨48,17261786528536068096,4785074873618571,6⟩, ⟨36,17261786528536068096,4503668616384651,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨20,17293593269630140416,269537419,5⟩).all (safePass 25) = true := by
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
end Unfolded25_26
