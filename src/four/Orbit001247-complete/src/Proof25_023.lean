import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_23
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,3099531199345074176,4674736414284333259,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,3099531199345074176,4674736414284333259,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,3099531199345074176,4667981014843277515,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,3099531199345074176,4667981014843277515,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,3101501455461523456,4643211216892739787,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,3101501455461523456,4643211216892739787,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,3101501455461523456,4634485492614709451,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,3101501455461523456,4634485492614709451,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨36,3101501455461523456,4634204086357475531,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨36,3101501455461523456,4634204086357475531,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨20,3101501455461523456,4634204017639047371,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨20,3101501455461523456,4634204017639047371,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,3108256906442973184,4633078117731156171,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,3108256906442973184,4633078117731156171,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,3108256906442973184,4631107792894181579,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,3108256906442973184,4631107792894181579,6⟩).all (safePass 25) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨34,3108256906442973184,4630826335097340107,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 15 ⟨34,3108256906442973184,4630826335097340107,6⟩).all (safePass 25) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,3108256906442973184,4630826317917733067,6⟩ = [] := by decide +kernel
private theorem row9_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,3108256906442973184,4630826317917733067,6⟩).all (safePass 25) = true := excluded_by_sheet row9_geometry (same_check _ _ row9_exclude)
private theorem localCover : frontier literal6 15 2 ⟨54,3152448494966677504,4629700418010628299,6⟩ = [⟨53,3099531199345074176,4674736414284333259,6⟩, ⟨51,3099531199345074176,4667981014843277515,6⟩, ⟨53,3101501455461523456,4643211216892739787,6⟩, ⟨48,3101501455461523456,4634485492614709451,6⟩, ⟨36,3101501455461523456,4634204086357475531,6⟩, ⟨20,3101501455461523456,4634204017639047371,6⟩, ⟨51,3108256906442973184,4633078117731156171,6⟩, ⟨48,3108256906442973184,4631107792894181579,6⟩, ⟨34,3108256906442973184,4630826335097340107,6⟩, ⟨18,3108256906442973184,4630826317917733067,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨54,3152448494966677504,4629700418010628299,6⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
#print axioms checked
end Unfolded25_23
