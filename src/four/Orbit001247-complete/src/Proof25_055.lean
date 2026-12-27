import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_55
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨30,15636321383079739392,1728094347,5⟩ = [9850598634315358347, 9841872910037328011] := by decide +kernel
-- 803 proposed nodes.
private theorem row0_mask0_state0 : safeSecondOn literal6 24 2 8596145435099160160 = false := by decide +kernel
private theorem row0_mask0_state1 : safeSecondOn literal6 24 4 8596145435099160160 = false := by decide +kernel
private theorem row0_mask0_state2 : safeSecondOn literal6 24 8 8596145435099160160 = false := by decide +kernel
private theorem row0_mask0_state3 : safeSecondOn literal6 24 16 8596145435099160160 = false := by decide +kernel
private theorem row0_mask0_state4 : safeSecondOn literal6 24 32 8596145435099160160 = false := by decide +kernel
private theorem row0_mask0_state5_cover : rightFrontier literal6 24 1 0 8596145439394193268 = [(2,8596145435099160160), (4,8596145435099160160), (8,8596145435099160160), (16,8596145435099160160), (32,8596145435099160160)] := by decide +kernel
private theorem row0_mask0_state5 : safeSecondOn literal6 25 0 8596145439394193268 = false := by
  apply right_batch row0_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask0_state0
  · exact row0_mask0_state1
  · exact row0_mask0_state2
  · exact row0_mask0_state3
  · exact row0_mask0_state4
private theorem row0_mask0 : fastPass 25 9850598634315358347 = true := fastPass_from_false row0_mask0_state5
-- 703 proposed nodes.
private theorem row0_mask1_state0 : safeSecondOn literal6 24 2 8604871159377190496 = false := by decide +kernel
private theorem row0_mask1_state1 : safeSecondOn literal6 24 4 8604871159377190496 = false := by decide +kernel
private theorem row0_mask1_state2 : safeSecondOn literal6 24 8 8604871159377190496 = false := by decide +kernel
private theorem row0_mask1_state3 : safeSecondOn literal6 24 16 8604871159377190496 = false := by decide +kernel
private theorem row0_mask1_state4 : safeSecondOn literal6 24 32 8604871159377190496 = false := by decide +kernel
private theorem row0_mask1_state5_cover : rightFrontier literal6 24 1 0 8604871163672223604 = [(2,8604871159377190496), (4,8604871159377190496), (8,8604871159377190496), (16,8604871159377190496), (32,8604871159377190496)] := by decide +kernel
private theorem row0_mask1_state5 : safeSecondOn literal6 25 0 8604871163672223604 = false := by
  apply right_batch row0_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask1_state0
  · exact row0_mask1_state1
  · exact row0_mask1_state2
  · exact row0_mask1_state3
  · exact row0_mask1_state4
private theorem row0_mask1 : fastPass 25 9841872910037328011 = true := fastPass_from_false row0_mask1_state5
private theorem row0_exclude : ([9850598634315358347, 9841872910037328011] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row0_mask0, row0_mask1]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨30,15636321383079739392,1728094347,5⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,15636321383079739392,654614667,5⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,15636321383079739392,654614667,5⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨10,15636321383079739392,654353547,5⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨10,15636321383079739392,654353547,5⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,15636321383079739392,288230376806064267,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,15636321383079739392,288230376806064267,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,14483117305058558976,360287970776883339,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,14483117305058558976,360287970776883339,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨60,14483117305058558976,1224979099232018571,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨60,14483117305058558976,1224979099232018571,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,14483117305058558976,72339069601882251,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,14483117305058558976,72339069601882251,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨40,14483117305058558976,72058694136799371,6⟩ = [14498858806388498571, 14498295993874030731, 14494285045248073867, 14498788507436490891, 5277175757906419851] := by decide +kernel
-- 464 proposed nodes.
private theorem row7_mask0_state0 : safeSecondOn literal6 24 2 3947885263026019936 = false := by decide +kernel
private theorem row7_mask0_state1 : safeSecondOn literal6 24 4 3947885263026019936 = false := by decide +kernel
private theorem row7_mask0_state2 : safeSecondOn literal6 24 8 3947885263026019936 = false := by decide +kernel
private theorem row7_mask0_state3 : safeSecondOn literal6 24 16 3947885263026019936 = false := by decide +kernel
private theorem row7_mask0_state4 : safeSecondOn literal6 24 32 3947885263026019936 = false := by decide +kernel
private theorem row7_mask0_state5_cover : rightFrontier literal6 24 1 0 3947885267321053044 = [(2,3947885263026019936), (4,3947885263026019936), (8,3947885263026019936), (16,3947885263026019936), (32,3947885263026019936)] := by decide +kernel
private theorem row7_mask0_state5 : safeSecondOn literal6 25 0 3947885267321053044 = false := by
  apply right_batch row7_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row7_mask0_state0
  · exact row7_mask0_state1
  · exact row7_mask0_state2
  · exact row7_mask0_state3
  · exact row7_mask0_state4
private theorem row7_mask0 : fastPass 25 14498858806388498571 = true := fastPass_from_false row7_mask0_state5
-- 874 proposed nodes.
private theorem row7_mask1_state0 : safeSecondOn literal6 24 2 3948448075540487776 = false := by decide +kernel
private theorem row7_mask1_state1 : safeSecondOn literal6 24 4 3948448075540487776 = false := by decide +kernel
private theorem row7_mask1_state2 : safeSecondOn literal6 24 8 3948448075540487776 = false := by decide +kernel
private theorem row7_mask1_state3 : safeSecondOn literal6 24 16 3948448075540487776 = false := by decide +kernel
private theorem row7_mask1_state4 : safeSecondOn literal6 24 32 3948448075540487776 = false := by decide +kernel
private theorem row7_mask1_state5_cover : rightFrontier literal6 24 1 0 3948448079835520884 = [(2,3948448075540487776), (4,3948448075540487776), (8,3948448075540487776), (16,3948448075540487776), (32,3948448075540487776)] := by decide +kernel
private theorem row7_mask1_state5 : safeSecondOn literal6 25 0 3948448079835520884 = false := by
  apply right_batch row7_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row7_mask1_state0
  · exact row7_mask1_state1
  · exact row7_mask1_state2
  · exact row7_mask1_state3
  · exact row7_mask1_state4
private theorem row7_mask1 : fastPass 25 14498295993874030731 = true := fastPass_from_false row7_mask1_state5
-- 719 proposed nodes.
private theorem row7_mask2_state0 : safeSecondOn literal6 24 2 3952459024166444640 = false := by decide +kernel
private theorem row7_mask2_state1 : safeSecondOn literal6 24 4 3952459024166444640 = false := by decide +kernel
private theorem row7_mask2_state2 : safeSecondOn literal6 24 8 3952459024166444640 = false := by decide +kernel
private theorem row7_mask2_state3 : safeSecondOn literal6 24 16 3952459024166444640 = false := by decide +kernel
private theorem row7_mask2_state4 : safeSecondOn literal6 24 32 3952459024166444640 = false := by decide +kernel
private theorem row7_mask2_state5_cover : rightFrontier literal6 24 1 0 3952459028461477748 = [(2,3952459024166444640), (4,3952459024166444640), (8,3952459024166444640), (16,3952459024166444640), (32,3952459024166444640)] := by decide +kernel
private theorem row7_mask2_state5 : safeSecondOn literal6 25 0 3952459028461477748 = false := by
  apply right_batch row7_mask2_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row7_mask2_state0
  · exact row7_mask2_state1
  · exact row7_mask2_state2
  · exact row7_mask2_state3
  · exact row7_mask2_state4
private theorem row7_mask2 : fastPass 25 14494285045248073867 = true := fastPass_from_false row7_mask2_state5
-- 549 proposed nodes.
private theorem row7_mask3_state0 : safeSecondOn literal6 24 2 3947955561978027616 = false := by decide +kernel
private theorem row7_mask3_state1 : safeSecondOn literal6 24 4 3947955561978027616 = false := by decide +kernel
private theorem row7_mask3_state2 : safeSecondOn literal6 24 8 3947955561978027616 = false := by decide +kernel
private theorem row7_mask3_state3 : safeSecondOn literal6 24 16 3947955561978027616 = false := by decide +kernel
private theorem row7_mask3_state4 : safeSecondOn literal6 24 32 3947955561978027616 = false := by decide +kernel
private theorem row7_mask3_state5_cover : rightFrontier literal6 24 1 0 3947955566273060724 = [(2,3947955561978027616), (4,3947955561978027616), (8,3947955561978027616), (16,3947955561978027616), (32,3947955561978027616)] := by decide +kernel
private theorem row7_mask3_state5 : safeSecondOn literal6 25 0 3947955566273060724 = false := by
  apply right_batch row7_mask3_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row7_mask3_state0
  · exact row7_mask3_state1
  · exact row7_mask3_state2
  · exact row7_mask3_state3
  · exact row7_mask3_state4
private theorem row7_mask3 : fastPass 25 14498788507436490891 = true := fastPass_from_false row7_mask3_state5
-- 809 proposed nodes.
private theorem row7_mask4_state0 : safeSecondOn literal6 24 2 13169568311508098656 = false := by decide +kernel
private theorem row7_mask4_state1 : safeSecondOn literal6 24 4 13169568311508098656 = false := by decide +kernel
private theorem row7_mask4_state2 : safeSecondOn literal6 24 8 13169568311508098656 = false := by decide +kernel
private theorem row7_mask4_state3 : safeSecondOn literal6 24 16 13169568311508098656 = false := by decide +kernel
private theorem row7_mask4_state4 : safeSecondOn literal6 24 32 13169568311508098656 = false := by decide +kernel
private theorem row7_mask4_state5_cover : rightFrontier literal6 24 1 0 13169568315803131764 = [(2,13169568311508098656), (4,13169568311508098656), (8,13169568311508098656), (16,13169568311508098656), (32,13169568311508098656)] := by decide +kernel
private theorem row7_mask4_state5 : safeSecondOn literal6 25 0 13169568315803131764 = false := by
  apply right_batch row7_mask4_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row7_mask4_state0
  · exact row7_mask4_state1
  · exact row7_mask4_state2
  · exact row7_mask4_state3
  · exact row7_mask4_state4
private theorem row7_mask4 : fastPass 25 5277175757906419851 = true := fastPass_from_false row7_mask4_state5
private theorem row7_exclude : ([14498858806388498571, 14498295993874030731, 14494285045248073867, 14498788507436490891, 5277175757906419851] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row7_mask0, row7_mask1, row7_mask2, row7_mask3, row7_mask4]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 15 ⟨40,14483117305058558976,72058694136799371,6⟩).all (safePass 25) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem localCover : frontier literal6 15 2 ⟨24,15996609354410492928,587243659,5⟩ = [⟨30,15636321383079739392,1728094347,5⟩, ⟨18,15636321383079739392,654614667,5⟩, ⟨10,15636321383079739392,654353547,5⟩, ⟨58,15636321383079739392,288230376806064267,6⟩, ⟨58,14483117305058558976,360287970776883339,6⟩, ⟨60,14483117305058558976,1224979099232018571,6⟩, ⟨48,14483117305058558976,72339069601882251,6⟩, ⟨40,14483117305058558976,72058694136799371,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨24,15996609354410492928,587243659,5⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
  · exact row6
  · exact row7
#print axioms checked
end Unfolded25_55
