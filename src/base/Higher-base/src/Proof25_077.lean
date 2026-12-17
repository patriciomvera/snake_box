import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_77
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,3099390461185627136,4674736416431833227,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,3099390461185627136,4674736416431833227,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,3099390461185627136,4667981016990777483,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,3099390461185627136,4667981016990777483,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,3101360717302076416,4643211219040239755,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,3101360717302076416,4643211219040239755,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,3101360717302076416,4634485494762209419,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,3101360717302076416,4634485494762209419,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨36,3101360717302076416,4634204088504975499,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨36,3101360717302076416,4634204088504975499,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨20,3101360717302076416,4634204019786547339,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨20,3101360717302076416,4634204019786547339,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,3108116168283526144,4633078119878656139,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,3108116168283526144,4633078119878656139,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,3108116168283526144,4631107795041681547,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,3108116168283526144,4631107795041681547,6⟩).all (safePass 25) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨34,3108116168283526144,4630826337244840075,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 15 ⟨34,3108116168283526144,4630826337244840075,6⟩).all (safePass 25) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,3108116168283526144,4630826320065233035,6⟩ = [] := by decide +kernel
private theorem row9_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,3108116168283526144,4630826320065233035,6⟩).all (safePass 25) = true := excluded_by_sheet row9_geometry (same_check _ _ row9_exclude)
private theorem row10_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨36,3110649374354707456,4629700763755511947,6⟩ = [] := by decide +kernel
private theorem row10_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row10 : (SnakePairPrunedFirst.candidates literal6 15 ⟨36,3110649374354707456,4629700763755511947,6⟩).all (safePass 25) = true := excluded_by_sheet row10_geometry (same_check _ _ row10_exclude)
private theorem row11_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨34,3110649374354707456,4629700712215904395,6⟩ = [] := by decide +kernel
private theorem row11_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row11 : (SnakePairPrunedFirst.candidates literal6 15 ⟨34,3110649374354707456,4629700712215904395,6⟩).all (safePass 25) = true := excluded_by_sheet row11_geometry (same_check _ _ row11_exclude)
private theorem localCover : frontier literal6 15 2 ⟨54,3152308031685137408,4629700420158128267,6⟩ = [⟨53,3099390461185627136,4674736416431833227,6⟩, ⟨51,3099390461185627136,4667981016990777483,6⟩, ⟨53,3101360717302076416,4643211219040239755,6⟩, ⟨48,3101360717302076416,4634485494762209419,6⟩, ⟨36,3101360717302076416,4634204088504975499,6⟩, ⟨20,3101360717302076416,4634204019786547339,6⟩, ⟨51,3108116168283526144,4633078119878656139,6⟩, ⟨48,3108116168283526144,4631107795041681547,6⟩, ⟨34,3108116168283526144,4630826337244840075,6⟩, ⟨18,3108116168283526144,4630826320065233035,6⟩, ⟨36,3110649374354707456,4629700763755511947,6⟩, ⟨34,3110649374354707456,4629700712215904395,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨54,3152308031685137408,4629700420158128267,6⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
#print axioms checked
end Unfolded25_77
