import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_49
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,17280117655113827328,9007199526367371,6⟩ = [14494073920509227147, 14494065124550422667] := by decide +kernel
-- 949 proposed nodes.
private theorem row0_mask0_state0 : safeSecondOn literal6 24 2 3952670148905291360 = false := by decide +kernel
private theorem row0_mask0_state1 : safeSecondOn literal6 24 4 3952670148905291360 = false := by decide +kernel
private theorem row0_mask0_state2 : safeSecondOn literal6 24 8 3952670148905291360 = false := by decide +kernel
private theorem row0_mask0_state3 : safeSecondOn literal6 24 16 3952670148905291360 = false := by decide +kernel
private theorem row0_mask0_state4 : safeSecondOn literal6 24 32 3952670148905291360 = false := by decide +kernel
private theorem row0_mask0_state5_cover : rightFrontier literal6 24 1 0 3952670153200324468 = [(2,3952670148905291360), (4,3952670148905291360), (8,3952670148905291360), (16,3952670148905291360), (32,3952670148905291360)] := by decide +kernel
private theorem row0_mask0_state5 : safeSecondOn literal6 25 0 3952670153200324468 = false := by
  apply right_batch row0_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask0_state0
  · exact row0_mask0_state1
  · exact row0_mask0_state2
  · exact row0_mask0_state3
  · exact row0_mask0_state4
private theorem row0_mask0 : fastPass 25 14494073920509227147 = true := fastPass_from_false row0_mask0_state5
-- 1044 proposed nodes.
private theorem row0_mask1_state0 : safeSecondOn literal6 24 2 3952678944864095840 = false := by decide +kernel
private theorem row0_mask1_state1 : safeSecondOn literal6 24 4 3952678944864095840 = false := by decide +kernel
private theorem row0_mask1_state2 : safeSecondOn literal6 24 8 3952678944864095840 = false := by decide +kernel
private theorem row0_mask1_state3 : safeSecondOn literal6 24 16 3952678944864095840 = false := by decide +kernel
private theorem row0_mask1_state4 : safeSecondOn literal6 24 32 3952678944864095840 = false := by decide +kernel
private theorem row0_mask1_state5_cover : rightFrontier literal6 24 1 0 3952678949159128948 = [(2,3952678944864095840), (4,3952678944864095840), (8,3952678944864095840), (16,3952678944864095840), (32,3952678944864095840)] := by decide +kernel
private theorem row0_mask1_state5 : safeSecondOn literal6 25 0 3952678949159128948 = false := by
  apply right_batch row0_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask1_state0
  · exact row0_mask1_state1
  · exact row0_mask1_state2
  · exact row0_mask1_state3
  · exact row0_mask1_state4
private theorem row0_mask1 : fastPass 25 14494065124550422667 = true := fastPass_from_false row0_mask1_state5
private theorem row0_exclude : ([14494073920509227147, 14494065124550422667] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row0_mask0, row0_mask1]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,17280117655113827328,9007199526367371,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,17271110455858824192,273985675,5⟩ = [14096272829952864395, 14024217434938192011, 14024225131519586443, 14493502174599098507, 5270138933837344907, 9918410102133797003, 12188224314328526987] := by decide +kernel
-- 1045 proposed nodes.
private theorem row1_mask0_state0 : safeSecondOn literal6 24 2 4350471239461654112 = false := by decide +kernel
private theorem row1_mask0_state1 : safeSecondOn literal6 23 5 4350471239461654016 = false := by decide +kernel
private theorem row1_mask0_state2 : safeSecondOn literal6 23 6 4350471239461654016 = false := by decide +kernel
private theorem row1_mask0_state3_cover : rightFrontier literal6 23 1 4 4350471239461654112 = [(5,4350471239461654016), (6,4350471239461654016)] := by decide +kernel
private theorem row1_mask0_state3 : safeSecondOn literal6 24 4 4350471239461654112 = false := by
  apply right_batch row1_mask0_state3_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact row1_mask0_state1
  · exact row1_mask0_state2
private theorem row1_mask0_state4 : safeSecondOn literal6 24 8 4350471239461654112 = false := by decide +kernel
private theorem row1_mask0_state5 : safeSecondOn literal6 24 16 4350471239461654112 = false := by decide +kernel
private theorem row1_mask0_state6 : safeSecondOn literal6 24 32 4350471239461654112 = false := by decide +kernel
private theorem row1_mask0_state7_cover : rightFrontier literal6 24 1 0 4350471243756687220 = [(2,4350471239461654112), (4,4350471239461654112), (8,4350471239461654112), (16,4350471239461654112), (32,4350471239461654112)] := by decide +kernel
private theorem row1_mask0_state7 : safeSecondOn literal6 25 0 4350471243756687220 = false := by
  apply right_batch row1_mask0_state7_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask0_state0
  · exact row1_mask0_state3
  · exact row1_mask0_state4
  · exact row1_mask0_state5
  · exact row1_mask0_state6
private theorem row1_mask0 : fastPass 25 14096272829952864395 = true := fastPass_from_false row1_mask0_state7
-- 1042 proposed nodes.
private theorem row1_mask1_state0 : safeSecondOn literal6 24 2 4422526634476326496 = false := by decide +kernel
private theorem row1_mask1_state1 : safeSecondOn literal6 24 4 4422526634476326496 = false := by decide +kernel
private theorem row1_mask1_state2 : safeSecondOn literal6 24 8 4422526634476326496 = false := by decide +kernel
private theorem row1_mask1_state3 : safeSecondOn literal6 24 16 4422526634476326496 = false := by decide +kernel
private theorem row1_mask1_state4 : safeSecondOn literal6 24 32 4422526634476326496 = false := by decide +kernel
private theorem row1_mask1_state5_cover : rightFrontier literal6 24 1 0 4422526638771359604 = [(2,4422526634476326496), (4,4422526634476326496), (8,4422526634476326496), (16,4422526634476326496), (32,4422526634476326496)] := by decide +kernel
private theorem row1_mask1_state5 : safeSecondOn literal6 25 0 4422526638771359604 = false := by
  apply right_batch row1_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask1_state0
  · exact row1_mask1_state1
  · exact row1_mask1_state2
  · exact row1_mask1_state3
  · exact row1_mask1_state4
private theorem row1_mask1 : fastPass 25 14024217434938192011 = true := fastPass_from_false row1_mask1_state5
-- 880 proposed nodes.
private theorem row1_mask2_state0 : safeSecondOn literal6 24 2 4422518937894932064 = false := by decide +kernel
private theorem row1_mask2_state1 : safeSecondOn literal6 24 4 4422518937894932064 = false := by decide +kernel
private theorem row1_mask2_state2 : safeSecondOn literal6 24 8 4422518937894932064 = false := by decide +kernel
private theorem row1_mask2_state3 : safeSecondOn literal6 24 16 4422518937894932064 = false := by decide +kernel
private theorem row1_mask2_state4 : safeSecondOn literal6 24 32 4422518937894932064 = false := by decide +kernel
private theorem row1_mask2_state5_cover : rightFrontier literal6 24 1 0 4422518942189965172 = [(2,4422518937894932064), (4,4422518937894932064), (8,4422518937894932064), (16,4422518937894932064), (32,4422518937894932064)] := by decide +kernel
private theorem row1_mask2_state5 : safeSecondOn literal6 25 0 4422518942189965172 = false := by
  apply right_batch row1_mask2_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask2_state0
  · exact row1_mask2_state1
  · exact row1_mask2_state2
  · exact row1_mask2_state3
  · exact row1_mask2_state4
private theorem row1_mask2 : fastPass 25 14024225131519586443 = true := fastPass_from_false row1_mask2_state5
-- 1018 proposed nodes.
private theorem row1_mask3_state0 : safeSecondOn literal6 24 2 3953241894815420000 = false := by decide +kernel
private theorem row1_mask3_state1 : safeSecondOn literal6 24 4 3953241894815420000 = false := by decide +kernel
private theorem row1_mask3_state2 : safeSecondOn literal6 24 8 3953241894815420000 = false := by decide +kernel
private theorem row1_mask3_state3 : safeSecondOn literal6 24 16 3953241894815420000 = false := by decide +kernel
private theorem row1_mask3_state4 : safeSecondOn literal6 24 32 3953241894815420000 = false := by decide +kernel
private theorem row1_mask3_state5_cover : rightFrontier literal6 24 1 0 3953241899110453108 = [(2,3953241894815420000), (4,3953241894815420000), (8,3953241894815420000), (16,3953241894815420000), (32,3953241894815420000)] := by decide +kernel
private theorem row1_mask3_state5 : safeSecondOn literal6 25 0 3953241899110453108 = false := by
  apply right_batch row1_mask3_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask3_state0
  · exact row1_mask3_state1
  · exact row1_mask3_state2
  · exact row1_mask3_state3
  · exact row1_mask3_state4
private theorem row1_mask3 : fastPass 25 14493502174599098507 = true := fastPass_from_false row1_mask3_state5
-- 943 proposed nodes.
private theorem row1_mask4_state0 : safeSecondOn literal6 24 2 13176605135577173600 = false := by decide +kernel
private theorem row1_mask4_state1 : safeSecondOn literal6 24 4 13176605135577173600 = false := by decide +kernel
private theorem row1_mask4_state2 : safeSecondOn literal6 24 8 13176605135577173600 = false := by decide +kernel
private theorem row1_mask4_state3 : safeSecondOn literal6 24 16 13176605135577173600 = false := by decide +kernel
private theorem row1_mask4_state4 : safeSecondOn literal6 24 32 13176605135577173600 = false := by decide +kernel
private theorem row1_mask4_state5_cover : rightFrontier literal6 24 1 0 13176605139872206708 = [(2,13176605135577173600), (4,13176605135577173600), (8,13176605135577173600), (16,13176605135577173600), (32,13176605135577173600)] := by decide +kernel
private theorem row1_mask4_state5 : safeSecondOn literal6 25 0 13176605139872206708 = false := by
  apply right_batch row1_mask4_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask4_state0
  · exact row1_mask4_state1
  · exact row1_mask4_state2
  · exact row1_mask4_state3
  · exact row1_mask4_state4
private theorem row1_mask4 : fastPass 25 5270138933837344907 = true := fastPass_from_false row1_mask4_state5
-- 853 proposed nodes.
private theorem row1_mask5_state0 : safeSecondOn literal6 24 2 8528333967280721504 = false := by decide +kernel
private theorem row1_mask5_state1 : safeSecondOn literal6 24 4 8528333967280721504 = false := by decide +kernel
private theorem row1_mask5_state2 : safeSecondOn literal6 24 8 8528333967280721504 = false := by decide +kernel
private theorem row1_mask5_state3 : safeSecondOn literal6 24 16 8528333967280721504 = false := by decide +kernel
private theorem row1_mask5_state4 : safeSecondOn literal6 24 32 8528333967280721504 = false := by decide +kernel
private theorem row1_mask5_state5_cover : rightFrontier literal6 24 1 0 8528333971575754612 = [(2,8528333967280721504), (4,8528333967280721504), (8,8528333967280721504), (16,8528333967280721504), (32,8528333967280721504)] := by decide +kernel
private theorem row1_mask5_state5 : safeSecondOn literal6 25 0 8528333971575754612 = false := by
  apply right_batch row1_mask5_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask5_state0
  · exact row1_mask5_state1
  · exact row1_mask5_state2
  · exact row1_mask5_state3
  · exact row1_mask5_state4
private theorem row1_mask5 : fastPass 25 9918410102133797003 = true := fastPass_from_false row1_mask5_state5
-- 883 proposed nodes.
private theorem row1_mask6_state0 : safeSecondOn literal6 24 2 6258519755085991520 = false := by decide +kernel
private theorem row1_mask6_state1 : safeSecondOn literal6 24 4 6258519755085991520 = false := by decide +kernel
private theorem row1_mask6_state2 : safeSecondOn literal6 24 8 6258519755085991520 = false := by decide +kernel
private theorem row1_mask6_state3 : safeSecondOn literal6 24 16 6258519755085991520 = false := by decide +kernel
private theorem row1_mask6_state4 : safeSecondOn literal6 24 32 6258519755085991520 = false := by decide +kernel
private theorem row1_mask6_state5_cover : rightFrontier literal6 24 1 0 6258519759381024628 = [(2,6258519755085991520), (4,6258519755085991520), (8,6258519755085991520), (16,6258519755085991520), (32,6258519755085991520)] := by decide +kernel
private theorem row1_mask6_state5 : safeSecondOn literal6 25 0 6258519759381024628 = false := by
  apply right_batch row1_mask6_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask6_state0
  · exact row1_mask6_state1
  · exact row1_mask6_state2
  · exact row1_mask6_state3
  · exact row1_mask6_state4
private theorem row1_mask6 : fastPass 25 12188224314328526987 = true := fastPass_from_false row1_mask6_state5
private theorem row1_exclude : ([14096272829952864395, 14024217434938192011, 14024225131519586443, 14493502174599098507, 5270138933837344907, 9918410102133797003, 12188224314328526987] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row1_mask0, row1_mask1, row1_mask2, row1_mask3, row1_mask4, row1_mask5, row1_mask6]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,17271110455858824192,273985675,5⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,17271110455858824192,18014398783205515,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,17271110455858824192,18014398783205515,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,17261821712908157952,13510799151640715,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,17261821712908157952,13510799151640715,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,17261821712908157952,22517998406381707,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,17261821712908157952,22517998406381707,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,17261821712908157952,4785074873610379,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,17261821712908157952,4785074873610379,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨36,17261821712908157952,4503668616376459,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨36,17261821712908157952,4503668616376459,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem localCover : frontier literal6 15 2 ⟨20,17293628454002230272,269529227,5⟩ = [⟨53,17280117655113827328,9007199526367371,6⟩, ⟨18,17271110455858824192,273985675,5⟩, ⟨54,17271110455858824192,18014398783205515,6⟩, ⟨53,17261821712908157952,13510799151640715,6⟩, ⟨54,17261821712908157952,22517998406381707,6⟩, ⟨48,17261821712908157952,4785074873610379,6⟩, ⟨36,17261821712908157952,4503668616376459,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨20,17293628454002230272,269529227,5⟩).all (safePass 25) = true := by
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
end Unfolded25_49
