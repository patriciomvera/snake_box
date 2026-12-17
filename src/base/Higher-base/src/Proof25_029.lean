import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_29
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨29,17942124809876930560,654361739,5⟩ = [14422560464785425547, 14422526379924964491, 15575446785020183691] := by decide +kernel
-- 1334 proposed nodes.
private theorem row0_mask0_state0 : safeSecondOn literal6 23 6 4024183604628830752 = false := by decide +kernel
private theorem row0_mask0_state1 : safeSecondOn literal6 23 18 4024183604628830752 = false := by decide +kernel
private theorem row0_mask0_state2_cover : rightFrontier literal6 23 1 2 4024183604629092960 = [(6,4024183604628830752), (18,4024183604628830752)] := by decide +kernel
private theorem row0_mask0_state2 : safeSecondOn literal6 24 2 4024183604629092960 = false := by
  apply right_batch row0_mask0_state2_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact row0_mask0_state0
  · exact row0_mask0_state1
private theorem row0_mask0_state3 : safeSecondOn literal6 24 4 4024183604629092960 = false := by decide +kernel
private theorem row0_mask0_state4 : safeSecondOn literal6 24 8 4024183604629092960 = false := by decide +kernel
private theorem row0_mask0_state5 : safeSecondOn literal6 23 17 4024183604627651168 = false := by decide +kernel
private theorem row0_mask0_state6 : safeSecondOn literal6 23 18 4024183604627651168 = false := by decide +kernel
private theorem row0_mask0_state7 : safeSecondOn literal6 23 20 4024183604627651168 = false := by decide +kernel
private theorem row0_mask0_state8_cover : rightFrontier literal6 23 1 16 4024183604629092960 = [(17,4024183604627651168), (18,4024183604627651168), (20,4024183604627651168)] := by decide +kernel
private theorem row0_mask0_state8 : safeSecondOn literal6 24 16 4024183604629092960 = false := by
  apply right_batch row0_mask0_state8_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact row0_mask0_state5
  · exact row0_mask0_state6
  · exact row0_mask0_state7
private theorem row0_mask0_state9 : safeSecondOn literal6 24 32 4024183604629092960 = false := by decide +kernel
private theorem row0_mask0_state10_cover : rightFrontier literal6 24 1 0 4024183608924126068 = [(2,4024183604629092960), (4,4024183604629092960), (8,4024183604629092960), (16,4024183604629092960), (32,4024183604629092960)] := by decide +kernel
private theorem row0_mask0_state10 : safeSecondOn literal6 25 0 4024183608924126068 = false := by
  apply right_batch row0_mask0_state10_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask0_state2
  · exact row0_mask0_state3
  · exact row0_mask0_state4
  · exact row0_mask0_state8
  · exact row0_mask0_state9
private theorem row0_mask0 : fastPass 25 14422560464785425547 = true := fastPass_from_false row0_mask0_state10
-- 1409 proposed nodes.
private theorem row0_mask1_state0 : safeSecondOn literal6 23 6 4024217689489291808 = false := by decide +kernel
private theorem row0_mask1_state1 : safeSecondOn literal6 23 18 4024217689489291808 = false := by decide +kernel
private theorem row0_mask1_state2_cover : rightFrontier literal6 23 1 2 4024217689489554016 = [(6,4024217689489291808), (18,4024217689489291808)] := by decide +kernel
private theorem row0_mask1_state2 : safeSecondOn literal6 24 2 4024217689489554016 = false := by
  apply right_batch row0_mask1_state2_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact row0_mask1_state0
  · exact row0_mask1_state1
private theorem row0_mask1_state3 : safeSecondOn literal6 24 4 4024217689489554016 = false := by decide +kernel
private theorem row0_mask1_state4 : safeSecondOn literal6 24 8 4024217689489554016 = false := by decide +kernel
private theorem row0_mask1_state5 : safeSecondOn literal6 23 17 4024217689488112224 = false := by decide +kernel
private theorem row0_mask1_state6 : safeSecondOn literal6 23 18 4024217689488112224 = false := by decide +kernel
private theorem row0_mask1_state7 : safeSecondOn literal6 23 20 4024217689488112224 = false := by decide +kernel
private theorem row0_mask1_state8_cover : rightFrontier literal6 23 1 16 4024217689489554016 = [(17,4024217689488112224), (18,4024217689488112224), (20,4024217689488112224)] := by decide +kernel
private theorem row0_mask1_state8 : safeSecondOn literal6 24 16 4024217689489554016 = false := by
  apply right_batch row0_mask1_state8_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact row0_mask1_state5
  · exact row0_mask1_state6
  · exact row0_mask1_state7
private theorem row0_mask1_state9 : safeSecondOn literal6 24 32 4024217689489554016 = false := by decide +kernel
private theorem row0_mask1_state10_cover : rightFrontier literal6 24 1 0 4024217693784587124 = [(2,4024217689489554016), (4,4024217689489554016), (8,4024217689489554016), (16,4024217689489554016), (32,4024217689489554016)] := by decide +kernel
private theorem row0_mask1_state10 : safeSecondOn literal6 25 0 4024217693784587124 = false := by
  apply right_batch row0_mask1_state10_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask1_state2
  · exact row0_mask1_state3
  · exact row0_mask1_state4
  · exact row0_mask1_state8
  · exact row0_mask1_state9
private theorem row0_mask1 : fastPass 25 14422526379924964491 = true := fastPass_from_false row0_mask1_state10
-- 892 proposed nodes.
private theorem row0_mask2_state0 : safeSecondOn literal6 24 2 2871297284394334816 = false := by decide +kernel
private theorem row0_mask2_state1 : safeSecondOn literal6 24 4 2871297284394334816 = false := by decide +kernel
private theorem row0_mask2_state2 : safeSecondOn literal6 24 8 2871297284394334816 = false := by decide +kernel
private theorem row0_mask2_state3 : safeSecondOn literal6 24 16 2871297284394334816 = false := by decide +kernel
private theorem row0_mask2_state4 : safeSecondOn literal6 24 32 2871297284394334816 = false := by decide +kernel
private theorem row0_mask2_state5_cover : rightFrontier literal6 24 1 0 2871297288689367924 = [(2,2871297284394334816), (4,2871297284394334816), (8,2871297284394334816), (16,2871297284394334816), (32,2871297284394334816)] := by decide +kernel
private theorem row0_mask2_state5 : safeSecondOn literal6 25 0 2871297288689367924 = false := by
  apply right_batch row0_mask2_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask2_state0
  · exact row0_mask2_state1
  · exact row0_mask2_state2
  · exact row0_mask2_state3
  · exact row0_mask2_state4
private theorem row0_mask2 : fastPass 25 15575446785020183691 = true := fastPass_from_false row0_mask2_state5
private theorem row0_exclude : ([14422560464785425547, 14422526379924964491, 15575446785020183691] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row0_mask0, row0_mask1, row0_mask2]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨29,17942124809876930560,654361739,5⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,17942124809876930560,144115188193346699,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,17942124809876930560,144115188193346699,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨29,16933318493344890880,889242763,5⟩ = [14422560465020306571, 14422526380159845515] := by decide +kernel
-- 1289 proposed nodes.
private theorem row2_mask0_state0 : safeSecondOn literal6 24 2 4024183604394211936 = false := by decide +kernel
private theorem row2_mask0_state1 : safeSecondOn literal6 24 4 4024183604394211936 = false := by decide +kernel
private theorem row2_mask0_state2 : safeSecondOn literal6 24 8 4024183604394211936 = false := by decide +kernel
private theorem row2_mask0_state3 : safeSecondOn literal6 24 16 4024183604394211936 = false := by decide +kernel
private theorem row2_mask0_state4 : safeSecondOn literal6 24 32 4024183604394211936 = false := by decide +kernel
private theorem row2_mask0_state5_cover : rightFrontier literal6 24 1 0 4024183608689245044 = [(2,4024183604394211936), (4,4024183604394211936), (8,4024183604394211936), (16,4024183604394211936), (32,4024183604394211936)] := by decide +kernel
private theorem row2_mask0_state5 : safeSecondOn literal6 25 0 4024183608689245044 = false := by
  apply right_batch row2_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row2_mask0_state0
  · exact row2_mask0_state1
  · exact row2_mask0_state2
  · exact row2_mask0_state3
  · exact row2_mask0_state4
private theorem row2_mask0 : fastPass 25 14422560465020306571 = true := fastPass_from_false row2_mask0_state5
-- 1396 proposed nodes.
private theorem row2_mask1_state0 : safeSecondOn literal6 23 6 4024217689254410784 = false := by decide +kernel
private theorem row2_mask1_state1 : safeSecondOn literal6 23 18 4024217689254410784 = false := by decide +kernel
private theorem row2_mask1_state2_cover : rightFrontier literal6 23 1 2 4024217689254672992 = [(6,4024217689254410784), (18,4024217689254410784)] := by decide +kernel
private theorem row2_mask1_state2 : safeSecondOn literal6 24 2 4024217689254672992 = false := by
  apply right_batch row2_mask1_state2_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact row2_mask1_state0
  · exact row2_mask1_state1
private theorem row2_mask1_state3 : safeSecondOn literal6 23 5 4024217689253620224 = false := by decide +kernel
private theorem row2_mask1_state4 : safeSecondOn literal6 23 6 4024217689253620224 = false := by decide +kernel
private theorem row2_mask1_state5 : safeSecondOn literal6 23 12 4024217689253620224 = false := by decide +kernel
private theorem row2_mask1_state6 : safeSecondOn literal6 23 20 4024217689253620224 = false := by decide +kernel
private theorem row2_mask1_state7_cover : rightFrontier literal6 23 1 4 4024217689254672992 = [(5,4024217689253620224), (6,4024217689253620224), (12,4024217689253620224), (20,4024217689253620224)] := by decide +kernel
private theorem row2_mask1_state7 : safeSecondOn literal6 24 4 4024217689254672992 = false := by
  apply right_batch row2_mask1_state7_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact row2_mask1_state3
  · exact row2_mask1_state4
  · exact row2_mask1_state5
  · exact row2_mask1_state6
private theorem row2_mask1_state8 : safeSecondOn literal6 24 8 4024217689254672992 = false := by decide +kernel
private theorem row2_mask1_state9 : safeSecondOn literal6 24 16 4024217689254672992 = false := by decide +kernel
private theorem row2_mask1_state10 : safeSecondOn literal6 24 32 4024217689254672992 = false := by decide +kernel
private theorem row2_mask1_state11_cover : rightFrontier literal6 24 1 0 4024217693549706100 = [(2,4024217689254672992), (4,4024217689254672992), (8,4024217689254672992), (16,4024217689254672992), (32,4024217689254672992)] := by decide +kernel
private theorem row2_mask1_state11 : safeSecondOn literal6 25 0 4024217693549706100 = false := by
  apply right_batch row2_mask1_state11_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row2_mask1_state2
  · exact row2_mask1_state7
  · exact row2_mask1_state8
  · exact row2_mask1_state9
  · exact row2_mask1_state10
private theorem row2_mask1 : fastPass 25 14422526380159845515 = true := fastPass_from_false row2_mask1_state11
private theorem row2_exclude : ([14422560465020306571, 14422526380159845515] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row2_mask0, row2_mask1]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨29,16933318493344890880,889242763,5⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨20,16933318493344890880,353420427,5⟩ = [14422560464484484235, 14422526379624023179] := by decide +kernel
-- 1365 proposed nodes.
private theorem row3_mask0_state0 : safeSecondOn literal6 24 2 4024183604930034272 = false := by decide +kernel
private theorem row3_mask0_state1 : safeSecondOn literal6 23 5 4024183604930030080 = false := by decide +kernel
private theorem row3_mask0_state2 : safeSecondOn literal6 23 6 4024183604930030080 = false := by decide +kernel
private theorem row3_mask0_state3 : safeSecondOn literal6 23 12 4024183604930030080 = false := by decide +kernel
private theorem row3_mask0_state4_cover : rightFrontier literal6 23 1 4 4024183604930034272 = [(5,4024183604930030080), (6,4024183604930030080), (12,4024183604930030080)] := by decide +kernel
private theorem row3_mask0_state4 : safeSecondOn literal6 24 4 4024183604930034272 = false := by
  apply right_batch row3_mask0_state4_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact row3_mask0_state1
  · exact row3_mask0_state2
  · exact row3_mask0_state3
private theorem row3_mask0_state5 : safeSecondOn literal6 24 8 4024183604930034272 = false := by decide +kernel
private theorem row3_mask0_state6 : safeSecondOn literal6 24 16 4024183604930034272 = false := by decide +kernel
private theorem row3_mask0_state7 : safeSecondOn literal6 24 32 4024183604930034272 = false := by decide +kernel
private theorem row3_mask0_state8_cover : rightFrontier literal6 24 1 0 4024183609225067380 = [(2,4024183604930034272), (4,4024183604930034272), (8,4024183604930034272), (16,4024183604930034272), (32,4024183604930034272)] := by decide +kernel
private theorem row3_mask0_state8 : safeSecondOn literal6 25 0 4024183609225067380 = false := by
  apply right_batch row3_mask0_state8_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row3_mask0_state0
  · exact row3_mask0_state4
  · exact row3_mask0_state5
  · exact row3_mask0_state6
  · exact row3_mask0_state7
private theorem row3_mask0 : fastPass 25 14422560464484484235 = true := fastPass_from_false row3_mask0_state8
-- 1426 proposed nodes.
private theorem row3_mask1_state0 : safeSecondOn literal6 23 6 4024217689790233120 = false := by decide +kernel
private theorem row3_mask1_state1 : safeSecondOn literal6 23 18 4024217689790233120 = false := by decide +kernel
private theorem row3_mask1_state2_cover : rightFrontier literal6 23 1 2 4024217689790495328 = [(6,4024217689790233120), (18,4024217689790233120)] := by decide +kernel
private theorem row3_mask1_state2 : safeSecondOn literal6 24 2 4024217689790495328 = false := by
  apply right_batch row3_mask1_state2_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact row3_mask1_state0
  · exact row3_mask1_state1
private theorem row3_mask1_state3 : safeSecondOn literal6 23 5 4024217689790491136 = false := by decide +kernel
private theorem row3_mask1_state4 : safeSecondOn literal6 23 6 4024217689790491136 = false := by decide +kernel
private theorem row3_mask1_state5 : safeSecondOn literal6 23 12 4024217689790491136 = false := by decide +kernel
private theorem row3_mask1_state6_cover : rightFrontier literal6 23 1 4 4024217689790495328 = [(5,4024217689790491136), (6,4024217689790491136), (12,4024217689790491136)] := by decide +kernel
private theorem row3_mask1_state6 : safeSecondOn literal6 24 4 4024217689790495328 = false := by
  apply right_batch row3_mask1_state6_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact row3_mask1_state3
  · exact row3_mask1_state4
  · exact row3_mask1_state5
private theorem row3_mask1_state7 : safeSecondOn literal6 24 8 4024217689790495328 = false := by decide +kernel
private theorem row3_mask1_state8 : safeSecondOn literal6 24 16 4024217689790495328 = false := by decide +kernel
private theorem row3_mask1_state9 : safeSecondOn literal6 24 32 4024217689790495328 = false := by decide +kernel
private theorem row3_mask1_state10_cover : rightFrontier literal6 24 1 0 4024217694085528436 = [(2,4024217689790495328), (4,4024217689790495328), (8,4024217689790495328), (16,4024217689790495328), (32,4024217689790495328)] := by decide +kernel
private theorem row3_mask1_state10 : safeSecondOn literal6 25 0 4024217694085528436 = false := by
  apply right_batch row3_mask1_state10_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row3_mask1_state2
  · exact row3_mask1_state6
  · exact row3_mask1_state7
  · exact row3_mask1_state8
  · exact row3_mask1_state9
private theorem row3_mask1 : fastPass 25 14422526379624023179 = true := fastPass_from_false row3_mask1_state10
private theorem row3_exclude : ([14422560464484484235, 14422526379624023179] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row3_mask0, row3_mask1]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨20,16933318493344890880,353420427,5⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨60,16933318493344890880,1152921504959218827,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨60,16933318493344890880,1152921504959218827,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,16788920731318616064,216172782197720203,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,16788920731318616064,216172782197720203,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨60,16788920731318616064,1224979098728711307,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨60,16788920731318616064,1224979098728711307,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,16788920731318616064,72339069098574987,6⟩ = [9918397886896325771] := by decide +kernel
-- 1017 proposed nodes.
private theorem row7_mask0_state0 : safeSecondOn literal6 24 2 8528346182518192736 = false := by decide +kernel
private theorem row7_mask0_state1 : safeSecondOn literal6 24 4 8528346182518192736 = false := by decide +kernel
private theorem row7_mask0_state2 : safeSecondOn literal6 24 8 8528346182518192736 = false := by decide +kernel
private theorem row7_mask0_state3 : safeSecondOn literal6 24 16 8528346182518192736 = false := by decide +kernel
private theorem row7_mask0_state4 : safeSecondOn literal6 24 32 8528346182518192736 = false := by decide +kernel
private theorem row7_mask0_state5_cover : rightFrontier literal6 24 1 0 8528346186813225844 = [(2,8528346182518192736), (4,8528346182518192736), (8,8528346182518192736), (16,8528346182518192736), (32,8528346182518192736)] := by decide +kernel
private theorem row7_mask0_state5 : safeSecondOn literal6 25 0 8528346186813225844 = false := by
  apply right_batch row7_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row7_mask0_state0
  · exact row7_mask0_state1
  · exact row7_mask0_state2
  · exact row7_mask0_state3
  · exact row7_mask0_state4
private theorem row7_mask0 : fastPass 25 9918397886896325771 = true := fastPass_from_false row7_mask0_state5
private theorem row7_exclude : ([9918397886896325771] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row7_mask0]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,16788920731318616064,72339069098574987,6⟩).all (safePass 25) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨40,16788920731318616064,72058693633492107,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 15 ⟨40,16788920731318616064,72058693633492107,6⟩).all (safePass 25) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem localCover : frontier literal6 15 2 ⟨24,18158297592829575168,83936395,5⟩ = [⟨29,17942124809876930560,654361739,5⟩, ⟨57,17942124809876930560,144115188193346699,6⟩, ⟨29,16933318493344890880,889242763,5⟩, ⟨20,16933318493344890880,353420427,5⟩, ⟨60,16933318493344890880,1152921504959218827,6⟩, ⟨57,16788920731318616064,216172782197720203,6⟩, ⟨60,16788920731318616064,1224979098728711307,6⟩, ⟨48,16788920731318616064,72339069098574987,6⟩, ⟨40,16788920731318616064,72058693633492107,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨24,18158297592829575168,83936395,5⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
  · exact row8
#print axioms checked
end Unfolded25_29
