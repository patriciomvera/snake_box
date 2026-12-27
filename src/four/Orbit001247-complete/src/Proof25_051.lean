import PairUnfolded
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink
set_option maxRecDepth 7000
set_option maxHeartbeats 15000000
namespace Unfolded25_51
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨27,10087886642154045440,2080415883,5⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨27,10087886642154045440,2080415883,5⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry row0_exclude
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,10087886642154045440,1946460299,5⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,10087886642154045440,1946460299,5⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry row1_exclude
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨10,10087886642154045440,1946199179,5⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨10,10087886642154045440,1946199179,5⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry row2_exclude
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,10087886642154045440,288230378097909899,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,10087886642154045440,288230378097909899,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry row3_exclude
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,10358102619930493952,1883545739,5⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,10358102619930493952,1883545739,5⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry row4_exclude
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,10358102619930493952,18014400392765579,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,10358102619930493952,18014400392765579,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry row5_exclude
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨63,846429838180090880,13835058057161253003,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨63,846429838180090880,13835058057161253003,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry row6_exclude
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨58,846429838180090880,4899916396458188939,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 15 ⟨58,846429838180090880,4899916396458188939,6⟩).all (safePass 25) = true := excluded_by_sheet row7_geometry row7_exclude
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,846429838180090880,4629700418815959179,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,846429838180090880,4629700418815959179,6⟩).all (safePass 25) = true := excluded_by_sheet row8_geometry row8_exclude
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨46,846429838180090880,4611756389050654859,6⟩ = [] := by decide +kernel
private theorem row9_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 15 ⟨46,846429838180090880,4611756389050654859,6⟩).all (safePass 25) = true := excluded_by_sheet row9_geometry row9_exclude
private theorem localCover : frontier literal6 15 2 ⟨30,14987803036938929152,1879089291,5⟩ = [⟨27,10087886642154045440,2080415883,5⟩, ⟨18,10087886642154045440,1946460299,5⟩, ⟨10,10087886642154045440,1946199179,5⟩, ⟨58,10087886642154045440,288230378097909899,6⟩, ⟨18,10358102619930493952,1883545739,5⟩, ⟨54,10358102619930493952,18014400392765579,6⟩, ⟨63,846429838180090880,13835058057161253003,6⟩, ⟨58,846429838180090880,4899916396458188939,6⟩, ⟨54,846429838180090880,4629700418815959179,6⟩, ⟨46,846429838180090880,4611756389050654859,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨30,14987803036938929152,1879089291,5⟩).all (safePass 25) = true := by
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
end Unfolded25_51
