import PairUnfolded
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink
set_option maxRecDepth 7000
set_option maxHeartbeats 15000000
namespace Unfolded25_18
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,13525082844399935488,3377700861657291,6⟩ = [9483636542627135691, 9483610154348069067] := by decide +kernel
private theorem row0_exclude : ([9483636542627135691, 9483610154348069067] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,13525082844399935488,3377700861657291,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry row0_exclude
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,13525082844399935488,1407376024682699,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,13525082844399935488,1407376024682699,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry row1_exclude
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,13525082844399935488,19140299557454027,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,13525082844399935488,19140299557454027,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry row2_exclude
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨34,13525082844399935488,1125918227841227,6⟩ = [10638799968619749579, 9481384759993319627] := by decide +kernel
private theorem row3_exclude : ([10638799968619749579, 9481384759993319627] : List Nat).all (safePass 25) = true := by decide +kernel
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨34,13525082844399935488,1125918227841227,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry row3_exclude
private theorem localCover : frontier literal6 15 2 ⟨18,13546756434786525184,1141129419,5⟩ = [⟨51,13525082844399935488,3377700861657291,6⟩, ⟨48,13525082844399935488,1407376024682699,6⟩, ⟨54,13525082844399935488,19140299557454027,6⟩, ⟨34,13525082844399935488,1125918227841227,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨18,13546756434786525184,1141129419,5⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
#print axioms checked
end Unfolded25_18
