import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_27
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨63,922973439766298624,12682136550943805579,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨63,922973439766298624,12682136550943805579,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,922973439766298624,3602879702164885643,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,922973439766298624,3602879702164885643,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,922973439766298624,3467771713343770763,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,922973439766298624,3467771713343770763,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨45,922973439766298624,3458799698461118603,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨45,922973439766298624,3458799698461118603,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨63,769886236807790592,14987979560157499531,6⟩ = [15177146636125393035, 15177138939543998603] := by decide +kernel
-- 545 proposed nodes.
private theorem row4_mask0_state0 : safeSecondOn literal6 24 2 3269597433289125472 = false := by decide +kernel
private theorem row4_mask0_state1 : safeSecondOn literal6 24 4 3269597433289125472 = false := by decide +kernel
private theorem row4_mask0_state2 : safeSecondOn literal6 24 8 3269597433289125472 = false := by decide +kernel
private theorem row4_mask0_state3 : safeSecondOn literal6 24 16 3269597433289125472 = false := by decide +kernel
private theorem row4_mask0_state4 : safeSecondOn literal6 24 32 3269597433289125472 = false := by decide +kernel
private theorem row4_mask0_state5_cover : rightFrontier literal6 24 1 0 3269597437584158580 = [(2,3269597433289125472), (4,3269597433289125472), (8,3269597433289125472), (16,3269597433289125472), (32,3269597433289125472)] := by decide +kernel
private theorem row4_mask0_state5 : safeSecondOn literal6 25 0 3269597437584158580 = false := by
  apply right_batch row4_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask0_state0
  · exact row4_mask0_state1
  · exact row4_mask0_state2
  · exact row4_mask0_state3
  · exact row4_mask0_state4
private theorem row4_mask0 : fastPass 25 15177146636125393035 = true := fastPass_from_false row4_mask0_state5
-- 542 proposed nodes.
private theorem row4_mask1_state0 : safeSecondOn literal6 24 2 3269605129870519904 = false := by decide +kernel
private theorem row4_mask1_state1 : safeSecondOn literal6 24 4 3269605129870519904 = false := by decide +kernel
private theorem row4_mask1_state2 : safeSecondOn literal6 24 8 3269605129870519904 = false := by decide +kernel
private theorem row4_mask1_state3 : safeSecondOn literal6 24 16 3269605129870519904 = false := by decide +kernel
private theorem row4_mask1_state4 : safeSecondOn literal6 24 32 3269605129870519904 = false := by decide +kernel
private theorem row4_mask1_state5_cover : rightFrontier literal6 24 1 0 3269605134165553012 = [(2,3269605129870519904), (4,3269605129870519904), (8,3269605129870519904), (16,3269605129870519904), (32,3269605129870519904)] := by decide +kernel
private theorem row4_mask1_state5 : safeSecondOn literal6 25 0 3269605134165553012 = false := by
  apply right_batch row4_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask1_state0
  · exact row4_mask1_state1
  · exact row4_mask1_state2
  · exact row4_mask1_state3
  · exact row4_mask1_state4
private theorem row4_mask1 : fastPass 25 15177138939543998603 = true := fastPass_from_false row4_mask1_state5
private theorem row4_exclude : ([15177146636125393035, 15177138939543998603] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row4_mask0, row4_mask1]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨63,769886236807790592,14987979560157499531,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,769886236807790592,6052837899454435467,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,769886236807790592,6052837899454435467,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,769886236807790592,5782621921812205707,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,769886236807790592,5782621921812205707,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,9866874909607854080,1369094286989119627,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,9866874909607854080,1369094286989119627,6⟩).all (safePass 25) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,9866874909607854080,1513209475064975499,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,9866874909607854080,1513209475064975499,6⟩).all (safePass 25) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,9866874909607854080,1225260573889974411,6⟩ = [1252896128878563467] := by decide +kernel
-- 552 proposed nodes.
private theorem row9_mask0_state0 : safeSecondOn literal6 24 2 17193847940535955040 = false := by decide +kernel
private theorem row9_mask0_state1 : safeSecondOn literal6 24 4 17193847940535955040 = false := by decide +kernel
private theorem row9_mask0_state2 : safeSecondOn literal6 24 8 17193847940535955040 = false := by decide +kernel
private theorem row9_mask0_state3 : safeSecondOn literal6 24 16 17193847940535955040 = false := by decide +kernel
private theorem row9_mask0_state4 : safeSecondOn literal6 24 32 17193847940535955040 = false := by decide +kernel
private theorem row9_mask0_state5_cover : rightFrontier literal6 24 1 0 17193847944830988148 = [(2,17193847940535955040), (4,17193847940535955040), (8,17193847940535955040), (16,17193847940535955040), (32,17193847940535955040)] := by decide +kernel
private theorem row9_mask0_state5 : safeSecondOn literal6 25 0 17193847944830988148 = false := by
  apply right_batch row9_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row9_mask0_state0
  · exact row9_mask0_state1
  · exact row9_mask0_state2
  · exact row9_mask0_state3
  · exact row9_mask0_state4
private theorem row9_mask0 : fastPass 25 1252896128878563467 = true := fastPass_from_false row9_mask0_state5
private theorem row9_exclude : ([1252896128878563467] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row9_mask0]
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,9866874909607854080,1225260573889974411,6⟩).all (safePass 25) = true := excluded_by_sheet row9_geometry (same_check _ _ row9_exclude)
private theorem row10_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨40,9866874909607854080,1224980198424891531,6⟩ = [] := by decide +kernel
private theorem row10_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row10 : (SnakePairPrunedFirst.candidates literal6 15 ⟨40,9866874909607854080,1224980198424891531,6⟩).all (safePass 25) = true := excluded_by_sheet row10_geometry (same_check _ _ row10_exclude)
private theorem row11_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,10272199906863349760,1166432303757447307,6⟩ = [] := by decide +kernel
private theorem row11_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row11 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,10272199906863349760,1166432303757447307,6⟩).all (safePass 25) = true := excluded_by_sheet row11_geometry (same_check _ _ row11_exclude)
private theorem row12_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,10272199906863349760,1175439503012188299,6⟩ = [] := by decide +kernel
private theorem row12_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row12 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,10272199906863349760,1175439503012188299,6⟩).all (safePass 25) = true := excluded_by_sheet row12_geometry (same_check _ _ row12_exclude)
private theorem row13_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,10272199906863349760,1157706579479416971,6⟩ = [] := by decide +kernel
private theorem row13_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row13 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,10272199906863349760,1157706579479416971,6⟩).all (safePass 25) = true := excluded_by_sheet row13_geometry (same_check _ _ row13_exclude)
private theorem row14_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨36,10272199906863349760,1157425173222183051,6⟩ = [] := by decide +kernel
private theorem row14_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row14 : (SnakePairPrunedFirst.candidates literal6 15 ⟨36,10272199906863349760,1157425173222183051,6⟩).all (safePass 25) = true := excluded_by_sheet row14_geometry (same_check _ _ row14_exclude)
private theorem localCover : frontier literal6 15 2 ⟨60,17293593269630140416,1152921504875335819,6⟩ = [⟨63,922973439766298624,12682136550943805579,6⟩, ⟨57,922973439766298624,3602879702164885643,6⟩, ⟨53,922973439766298624,3467771713343770763,6⟩, ⟨45,922973439766298624,3458799698461118603,6⟩, ⟨63,769886236807790592,14987979560157499531,6⟩, ⟨58,769886236807790592,6052837899454435467,6⟩, ⟨54,769886236807790592,5782621921812205707,6⟩, ⟨57,9866874909607854080,1369094286989119627,6⟩, ⟨58,9866874909607854080,1513209475064975499,6⟩, ⟨48,9866874909607854080,1225260573889974411,6⟩, ⟨40,9866874909607854080,1224980198424891531,6⟩, ⟨53,10272199906863349760,1166432303757447307,6⟩, ⟨54,10272199906863349760,1175439503012188299,6⟩, ⟨48,10272199906863349760,1157706579479416971,6⟩, ⟨36,10272199906863349760,1157425173222183051,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨60,17293593269630140416,1152921504875335819,6⟩).all (safePass 25) = true := by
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
end Unfolded25_27
