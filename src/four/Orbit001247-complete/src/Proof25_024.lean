import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_24
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨27,14843635072170721280,973131915,5⟩ = [99974624808587403] := by decide +kernel
-- 550 proposed nodes.
private theorem row0_mask0_state0 : safeSecondOn literal6 24 2 18346769444605931104 = false := by decide +kernel
private theorem row0_mask0_state1 : safeSecondOn literal6 24 4 18346769444605931104 = false := by decide +kernel
private theorem row0_mask0_state2 : safeSecondOn literal6 24 8 18346769444605931104 = false := by decide +kernel
private theorem row0_mask0_state3 : safeSecondOn literal6 24 16 18346769444605931104 = false := by decide +kernel
private theorem row0_mask0_state4 : safeSecondOn literal6 24 32 18346769444605931104 = false := by decide +kernel
private theorem row0_mask0_state5_cover : rightFrontier literal6 24 1 0 18346769448900964212 = [(2,18346769444605931104), (4,18346769444605931104), (8,18346769444605931104), (16,18346769444605931104), (32,18346769444605931104)] := by decide +kernel
private theorem row0_mask0_state5 : safeSecondOn literal6 25 0 18346769448900964212 = false := by
  apply right_batch row0_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask0_state0
  · exact row0_mask0_state1
  · exact row0_mask0_state2
  · exact row0_mask0_state3
  · exact row0_mask0_state4
private theorem row0_mask0 : fastPass 25 99974624808587403 = true := fastPass_from_false row0_mask0_state5
private theorem row0_exclude : ([99974624808587403] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row0_mask0]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨27,14843635072170721280,973131915,5⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,14843635072170721280,144115188914770059,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,14843635072170721280,144115188914770059,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,14978743061126053888,9007200062197899,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,14978743061126053888,9007200062197899,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨63,5611220651823333376,11529215046873829515,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨63,5611220651823333376,11529215046873829515,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,5611220651823333376,2449958198094909579,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,5611220651823333376,2449958198094909579,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,5611220651823333376,2314850209273794699,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,5611220651823333376,2314850209273794699,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨45,5611220651823333376,2305878194391142539,6⟩ = [2889946828630184075, 2957498761456439435, 2975513142786052235, 2973270139065389195] := by decide +kernel
-- 861 proposed nodes.
private theorem row6_mask0_state0 : safeSecondOn literal6 24 2 15556797240784334432 = false := by decide +kernel
private theorem row6_mask0_state1 : safeSecondOn literal6 24 4 15556797240784334432 = false := by decide +kernel
private theorem row6_mask0_state2 : safeSecondOn literal6 24 8 15556797240784334432 = false := by decide +kernel
private theorem row6_mask0_state3 : safeSecondOn literal6 24 16 15556797240784334432 = false := by decide +kernel
private theorem row6_mask0_state4 : safeSecondOn literal6 24 32 15556797240784334432 = false := by decide +kernel
private theorem row6_mask0_state5_cover : rightFrontier literal6 24 1 0 15556797245079367540 = [(2,15556797240784334432), (4,15556797240784334432), (8,15556797240784334432), (16,15556797240784334432), (32,15556797240784334432)] := by decide +kernel
private theorem row6_mask0_state5 : safeSecondOn literal6 25 0 15556797245079367540 = false := by
  apply right_batch row6_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row6_mask0_state0
  · exact row6_mask0_state1
  · exact row6_mask0_state2
  · exact row6_mask0_state3
  · exact row6_mask0_state4
private theorem row6_mask0 : fastPass 25 2889946828630184075 = true := fastPass_from_false row6_mask0_state5
-- 729 proposed nodes.
private theorem row6_mask1_state0 : safeSecondOn literal6 24 2 15489245307958079072 = false := by decide +kernel
private theorem row6_mask1_state1 : safeSecondOn literal6 24 4 15489245307958079072 = false := by decide +kernel
private theorem row6_mask1_state2 : safeSecondOn literal6 24 8 15489245307958079072 = false := by decide +kernel
private theorem row6_mask1_state3 : safeSecondOn literal6 24 16 15489245307958079072 = false := by decide +kernel
private theorem row6_mask1_state4 : safeSecondOn literal6 24 32 15489245307958079072 = false := by decide +kernel
private theorem row6_mask1_state5_cover : rightFrontier literal6 24 1 0 15489245312253112180 = [(2,15489245307958079072), (4,15489245307958079072), (8,15489245307958079072), (16,15489245307958079072), (32,15489245307958079072)] := by decide +kernel
private theorem row6_mask1_state5 : safeSecondOn literal6 25 0 15489245312253112180 = false := by
  apply right_batch row6_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row6_mask1_state0
  · exact row6_mask1_state1
  · exact row6_mask1_state2
  · exact row6_mask1_state3
  · exact row6_mask1_state4
private theorem row6_mask1 : fastPass 25 2957498761456439435 = true := fastPass_from_false row6_mask1_state5
-- 931 proposed nodes.
private theorem row6_mask2_state0 : safeSecondOn literal6 24 2 15471230926628466272 = false := by decide +kernel
private theorem row6_mask2_state1 : safeSecondOn literal6 24 4 15471230926628466272 = false := by decide +kernel
private theorem row6_mask2_state2 : safeSecondOn literal6 24 8 15471230926628466272 = false := by decide +kernel
private theorem row6_mask2_state3 : safeSecondOn literal6 24 16 15471230926628466272 = false := by decide +kernel
private theorem row6_mask2_state4 : safeSecondOn literal6 24 32 15471230926628466272 = false := by decide +kernel
private theorem row6_mask2_state5_cover : rightFrontier literal6 24 1 0 15471230930923499380 = [(2,15471230926628466272), (4,15471230926628466272), (8,15471230926628466272), (16,15471230926628466272), (32,15471230926628466272)] := by decide +kernel
private theorem row6_mask2_state5 : safeSecondOn literal6 25 0 15471230930923499380 = false := by
  apply right_batch row6_mask2_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row6_mask2_state0
  · exact row6_mask2_state1
  · exact row6_mask2_state2
  · exact row6_mask2_state3
  · exact row6_mask2_state4
private theorem row6_mask2 : fastPass 25 2975513142786052235 = true := fastPass_from_false row6_mask2_state5
-- 781 proposed nodes.
private theorem row6_mask3_state0 : safeSecondOn literal6 24 2 15473473930349129312 = false := by decide +kernel
private theorem row6_mask3_state1 : safeSecondOn literal6 24 4 15473473930349129312 = false := by decide +kernel
private theorem row6_mask3_state2 : safeSecondOn literal6 24 8 15473473930349129312 = false := by decide +kernel
private theorem row6_mask3_state3 : safeSecondOn literal6 24 16 15473473930349129312 = false := by decide +kernel
private theorem row6_mask3_state4 : safeSecondOn literal6 24 32 15473473930349129312 = false := by decide +kernel
private theorem row6_mask3_state5_cover : rightFrontier literal6 24 1 0 15473473934644162420 = [(2,15473473930349129312), (4,15473473930349129312), (8,15473473930349129312), (16,15473473930349129312), (32,15473473930349129312)] := by decide +kernel
private theorem row6_mask3_state5 : safeSecondOn literal6 25 0 15473473934644162420 = false := by
  apply right_batch row6_mask3_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row6_mask3_state0
  · exact row6_mask3_state1
  · exact row6_mask3_state2
  · exact row6_mask3_state3
  · exact row6_mask3_state4
private theorem row6_mask3 : fastPass 25 2973270139065389195 = true := fastPass_from_false row6_mask3_state5
private theorem row6_exclude : ([2889946828630184075, 2957498761456439435, 2975513142786052235, 2973270139065389195] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row6_mask0, row6_mask1, row6_mask2, row6_mask3]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨45,5611220651823333376,2305878194391142539,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem localCover : frontier literal6 15 2 ⟨29,17293593269630140416,805359755,5⟩ = [⟨27,14843635072170721280,973131915,5⟩, ⟨57,14843635072170721280,144115188914770059,6⟩, ⟨53,14978743061126053888,9007200062197899,6⟩, ⟨63,5611220651823333376,11529215046873829515,6⟩, ⟨57,5611220651823333376,2449958198094909579,6⟩, ⟨53,5611220651823333376,2314850209273794699,6⟩, ⟨45,5611220651823333376,2305878194391142539,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨29,17293593269630140416,805359755,5⟩).all (safePass 25) = true := by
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
end Unfolded25_24
