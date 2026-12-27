import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded26_20
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨57,80817626702684160,16285016253645471947,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 16 ⟨57,80817626702684160,16285016253645471947,6⟩).all (safePass 24) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨53,80817626702684160,16149908264824357067,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 16 ⟨53,80817626702684160,16149908264824357067,6⟩).all (safePass 24) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨45,80817626702684160,16140936249941704907,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 16 ⟨45,80817626702684160,16140936249941704907,6⟩).all (safePass 24) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨29,80817626702684160,16140901066106486987,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 16 ⟨29,80817626702684160,16140901066106486987,6⟩).all (safePass 24) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨57,87599414825459712,14555633996735201483,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 16 ⟨57,87599414825459712,14555633996735201483,6⟩).all (safePass 24) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨51,87599414825459712,14413770608473030859,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 16 ⟨51,87599414825459712,14413770608473030859,6⟩).all (safePass 24) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨43,87599414825459712,14411527604752367819,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 16 ⟨43,87599414825459712,14411527604752367819,6⟩).all (safePass 24) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨27,87599414825459712,14411518808793563339,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 16 ⟨27,87599414825459712,14411518808793563339,6⟩).all (safePass 24) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨53,222716199873814528,13880094052629627083,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 16 ⟨53,222716199873814528,13880094052629627083,6⟩).all (safePass 24) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨51,222716199873814528,13873338653188571339,6⟩ = [] := by decide +kernel
private theorem row9_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 16 ⟨51,222716199873814528,13873338653188571339,6⟩).all (safePass 24) = true := excluded_by_sheet row9_geometry (same_check _ _ row9_exclude)
private theorem row10_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨45,233931218477129728,13835233978216366283,6⟩ = [] := by decide +kernel
private theorem row10_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row10 : (SnakePairPrunedFirst.candidates literal6 16 ⟨45,233931218477129728,13835233978216366283,6⟩).all (safePass 24) = true := excluded_by_sheet row10_geometry (same_check _ _ row10_exclude)
private theorem row11_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨43,233931218477129728,13835207589937299659,6⟩ = [] := by decide +kernel
private theorem row11_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row11 : (SnakePairPrunedFirst.candidates literal6 16 ⟨43,233931218477129728,13835207589937299659,6⟩).all (safePass 24) = true := excluded_by_sheet row11_geometry (same_check _ _ row11_exclude)
private theorem localCover : frontier literal6 16 2 ⟨63,3152448494966677504,13835058056355922123,6⟩ = [⟨57,80817626702684160,16285016253645471947,6⟩, ⟨53,80817626702684160,16149908264824357067,6⟩, ⟨45,80817626702684160,16140936249941704907,6⟩, ⟨29,80817626702684160,16140901066106486987,6⟩, ⟨57,87599414825459712,14555633996735201483,6⟩, ⟨51,87599414825459712,14413770608473030859,6⟩, ⟨43,87599414825459712,14411527604752367819,6⟩, ⟨27,87599414825459712,14411518808793563339,6⟩, ⟨53,222716199873814528,13880094052629627083,6⟩, ⟨51,222716199873814528,13873338653188571339,6⟩, ⟨45,233931218477129728,13835233978216366283,6⟩, ⟨43,233931218477129728,13835207589937299659,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 18 ⟨63,3152448494966677504,13835058056355922123,6⟩).all (safePass 24) = true := by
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
end Unfolded26_20
