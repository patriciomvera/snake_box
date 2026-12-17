import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded26_49
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨53,17280117655113827328,9007199526367371,6⟩ = [14494073920509228171] := by decide +kernel
-- 1212 proposed nodes.
private theorem row0_mask0_state0 : safeSecondOn literal6 23 2 3952670148905290336 = false := by decide +kernel
private theorem row0_mask0_state1 : safeSecondOn literal6 23 4 3952670148905290336 = false := by decide +kernel
private theorem row0_mask0_state2 : safeSecondOn literal6 23 8 3952670148905290336 = false := by decide +kernel
private theorem row0_mask0_state3 : safeSecondOn literal6 23 16 3952670148905290336 = false := by decide +kernel
private theorem row0_mask0_state4 : safeSecondOn literal6 23 32 3952670148905290336 = false := by decide +kernel
private theorem row0_mask0_state5_cover : rightFrontier literal6 23 1 0 3952670153200323444 = [(2,3952670148905290336), (4,3952670148905290336), (8,3952670148905290336), (16,3952670148905290336), (32,3952670148905290336)] := by decide +kernel
private theorem row0_mask0_state5 : safeSecondOn literal6 24 0 3952670153200323444 = false := by
  apply right_batch row0_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask0_state0
  · exact row0_mask0_state1
  · exact row0_mask0_state2
  · exact row0_mask0_state3
  · exact row0_mask0_state4
private theorem row0_mask0 : fastPass 24 14494073920509228171 = true := fastPass_from_false row0_mask0_state5
private theorem row0_exclude : ([14494073920509228171] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row0_mask0]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 16 ⟨53,17280117655113827328,9007199526367371,6⟩).all (safePass 24) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨18,17271110455858824192,273985675,5⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 16 ⟨18,17271110455858824192,273985675,5⟩).all (safePass 24) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨54,17271110455858824192,18014398783205515,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 16 ⟨54,17271110455858824192,18014398783205515,6⟩).all (safePass 24) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨53,17261821712908157952,13510799151640715,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 16 ⟨53,17261821712908157952,13510799151640715,6⟩).all (safePass 24) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨54,17261821712908157952,22517998406381707,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 16 ⟨54,17261821712908157952,22517998406381707,6⟩).all (safePass 24) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨48,17261821712908157952,4785074873610379,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 16 ⟨48,17261821712908157952,4785074873610379,6⟩).all (safePass 24) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨36,17261821712908157952,4503668616376459,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 16 ⟨36,17261821712908157952,4503668616376459,6⟩).all (safePass 24) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem localCover : frontier literal6 16 2 ⟨20,17293628454002230272,269529227,5⟩ = [⟨53,17280117655113827328,9007199526367371,6⟩, ⟨18,17271110455858824192,273985675,5⟩, ⟨54,17271110455858824192,18014398783205515,6⟩, ⟨53,17261821712908157952,13510799151640715,6⟩, ⟨54,17261821712908157952,22517998406381707,6⟩, ⟨48,17261821712908157952,4785074873610379,6⟩, ⟨36,17261821712908157952,4503668616376459,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 18 ⟨20,17293628454002230272,269529227,5⟩).all (safePass 24) = true := by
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
end Unfolded26_49
