import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_1
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨27,5764518685998055424,3087028427,5⟩ = [224807456239538379, 240570054935335115] := by decide +kernel
-- 593 proposed nodes.
private theorem row0_mask0_state0 : safeSecondOn literal6 24 2 18221936613174980128 = false := by decide +kernel
private theorem row0_mask0_state1 : safeSecondOn literal6 24 4 18221936613174980128 = false := by decide +kernel
private theorem row0_mask0_state2 : safeSecondOn literal6 24 8 18221936613174980128 = false := by decide +kernel
private theorem row0_mask0_state3 : safeSecondOn literal6 24 16 18221936613174980128 = false := by decide +kernel
private theorem row0_mask0_state4 : safeSecondOn literal6 24 32 18221936613174980128 = false := by decide +kernel
private theorem row0_mask0_state5_cover : rightFrontier literal6 24 1 0 18221936617470013236 = [(2,18221936613174980128), (4,18221936613174980128), (8,18221936613174980128), (16,18221936613174980128), (32,18221936613174980128)] := by decide +kernel
private theorem row0_mask0_state5 : safeSecondOn literal6 25 0 18221936617470013236 = false := by
  apply right_batch row0_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask0_state0
  · exact row0_mask0_state1
  · exact row0_mask0_state2
  · exact row0_mask0_state3
  · exact row0_mask0_state4
private theorem row0_mask0 : fastPass 25 224807456239538379 = true := fastPass_from_false row0_mask0_state5
-- 782 proposed nodes.
private theorem row0_mask1_state0 : safeSecondOn literal6 24 2 18206174014479183392 = false := by decide +kernel
private theorem row0_mask1_state1 : safeSecondOn literal6 24 4 18206174014479183392 = false := by decide +kernel
private theorem row0_mask1_state2 : safeSecondOn literal6 24 8 18206174014479183392 = false := by decide +kernel
private theorem row0_mask1_state3 : safeSecondOn literal6 24 16 18206174014479183392 = false := by decide +kernel
private theorem row0_mask1_state4 : safeSecondOn literal6 24 32 18206174014479183392 = false := by decide +kernel
private theorem row0_mask1_state5_cover : rightFrontier literal6 24 1 0 18206174018774216500 = [(2,18206174014479183392), (4,18206174014479183392), (8,18206174014479183392), (16,18206174014479183392), (32,18206174014479183392)] := by decide +kernel
private theorem row0_mask1_state5 : safeSecondOn literal6 25 0 18206174018774216500 = false := by
  apply right_batch row0_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask1_state0
  · exact row0_mask1_state1
  · exact row0_mask1_state2
  · exact row0_mask1_state3
  · exact row0_mask1_state4
private theorem row0_mask1 : fastPass 25 240570054935335115 = true := fastPass_from_false row0_mask1_state5
private theorem row0_exclude : ([224807456239538379, 240570054935335115] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row0_mask0, row0_mask1]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨27,5764518685998055424,3087028427,5⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨63,5764518685998055424,9223372039807586507,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨63,5764518685998055424,9223372039807586507,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨27,14843775534776975360,973099211,5⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨27,14843775534776975360,973099211,5⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,14843775534776975360,144115188914737355,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,14843775534776975360,144115188914737355,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,14978883523732307968,9007200062165195,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,14978883523732307968,9007200062165195,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨63,5611361114429587456,11529215046873796811,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨63,5611361114429587456,11529215046873796811,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,5611361114429587456,2449958198094876875,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,5611361114429587456,2449958198094876875,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,5611361114429587456,2314850209273761995,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,5611361114429587456,2314850209273761995,6⟩).all (safePass 25) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨45,5611361114429587456,2305878194391109835,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 15 ⟨45,5611361114429587456,2305878194391109835,6⟩).all (safePass 25) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem localCover : frontier literal6 15 2 ⟨29,17293733734383878144,805327051,5⟩ = [⟨27,5764518685998055424,3087028427,5⟩, ⟨63,5764518685998055424,9223372039807586507,6⟩, ⟨27,14843775534776975360,973099211,5⟩, ⟨57,14843775534776975360,144115188914737355,6⟩, ⟨53,14978883523732307968,9007200062165195,6⟩, ⟨63,5611361114429587456,11529215046873796811,6⟩, ⟨57,5611361114429587456,2449958198094876875,6⟩, ⟨53,5611361114429587456,2314850209273761995,6⟩, ⟨45,5611361114429587456,2305878194391109835,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨29,17293733734383878144,805327051,5⟩).all (safePass 25) = true := by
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
end Unfolded25_1
