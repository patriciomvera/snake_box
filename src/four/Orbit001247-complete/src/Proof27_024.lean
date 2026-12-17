import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded27_24
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 17 ⟨27,14843635072170721280,973131915,5⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 0) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 17 ⟨27,14843635072170721280,973131915,5⟩).all (safePass 0) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 17 ⟨57,14843635072170721280,144115188914770059,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 0) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 17 ⟨57,14843635072170721280,144115188914770059,6⟩).all (safePass 0) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 17 ⟨53,14978743061126053888,9007200062197899,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 0) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 17 ⟨53,14978743061126053888,9007200062197899,6⟩).all (safePass 0) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 17 ⟨63,5611220651823333376,11529215046873829515,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 0) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 17 ⟨63,5611220651823333376,11529215046873829515,6⟩).all (safePass 0) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 17 ⟨57,5611220651823333376,2449958198094909579,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 0) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 17 ⟨57,5611220651823333376,2449958198094909579,6⟩).all (safePass 0) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 17 ⟨53,5611220651823333376,2314850209273794699,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 0) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 17 ⟨53,5611220651823333376,2314850209273794699,6⟩).all (safePass 0) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 17 ⟨45,5611220651823333376,2305878194391142539,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 0) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 17 ⟨45,5611220651823333376,2305878194391142539,6⟩).all (safePass 0) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem localCover : frontier literal6 17 2 ⟨29,17293593269630140416,805359755,5⟩ = [⟨27,14843635072170721280,973131915,5⟩, ⟨57,14843635072170721280,144115188914770059,6⟩, ⟨53,14978743061126053888,9007200062197899,6⟩, ⟨63,5611220651823333376,11529215046873829515,6⟩, ⟨57,5611220651823333376,2449958198094909579,6⟩, ⟨53,5611220651823333376,2314850209273794699,6⟩, ⟨45,5611220651823333376,2305878194391142539,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 19 ⟨29,17293593269630140416,805359755,5⟩).all (safePass 0) = true := by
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
end Unfolded27_24
