import PairUnfolded
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink
set_option maxRecDepth 7000
set_option maxHeartbeats 15000000
set_option maxMem 1700
namespace Unfolded25_30
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨20,18139157294408007680,72664203,5⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨20,18139157294408007680,72664203,5⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry row0_exclude
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,18139157294408007680,18014398581097611,6⟩ = [1822597135636677771, 1822597135605220491, 1831288775054247051] := by decide +kernel
private theorem row1_exclude : ([1822597135636677771, 1822597135605220491, 1831288775054247051] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,18139157294408007680,18014398581097611,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry row1_exclude
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,18136624002438791168,3377699787949195,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,18136624002438791168,3377699787949195,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry row2_exclude
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,18136624002438791168,1407374950974603,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,18136624002438791168,1407374950974603,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry row3_exclude
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,18136624002438791168,19140298483745931,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,18136624002438791168,19140298483745931,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry row4_exclude
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨34,18136624002438791168,1125917154133131,6⟩ = [11070986377733915787] := by decide +kernel
private theorem row5_exclude : ([11070986377733915787] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨34,18136624002438791168,1125917154133131,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry row5_exclude
private theorem localCover : frontier literal6 15 2 ⟨18,18158297592829575168,67421323,5⟩ = [⟨20,18139157294408007680,72664203,5⟩, ⟨54,18139157294408007680,18014398581097611,6⟩, ⟨51,18136624002438791168,3377699787949195,6⟩, ⟨48,18136624002438791168,1407374950974603,6⟩, ⟨54,18136624002438791168,19140298483745931,6⟩, ⟨34,18136624002438791168,1125917154133131,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨18,18158297592829575168,67421323,5⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
  · exact row5
#print axioms checked
end
