import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded26_67
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨57,923043808304956416,3602879705386090635,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 16 ⟨57,923043808304956416,3602879705386090635,6⟩).all (safePass 24) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨53,923043808304956416,3467771716564975755,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 16 ⟨53,923043808304956416,3467771716564975755,6⟩).all (safePass 24) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨45,923043808304956416,3458799701682323595,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 16 ⟨45,923043808304956416,3458799701682323595,6⟩).all (safePass 24) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨57,643573241291736064,1369094290210324619,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 16 ⟨57,643573241291736064,1369094290210324619,6⟩).all (safePass 24) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨58,643573241291736064,1513209478286180491,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 16 ⟨58,643573241291736064,1513209478286180491,6⟩).all (safePass 24) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨48,643573241291736064,1225260577111179403,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 16 ⟨48,643573241291736064,1225260577111179403,6⟩).all (safePass 24) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨40,643573241291736064,1224980201646096523,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 16 ⟨40,643573241291736064,1224980201646096523,6⟩).all (safePass 24) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨53,1048898238547231744,1166432306978652299,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 16 ⟨53,1048898238547231744,1166432306978652299,6⟩).all (safePass 24) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨54,1048898238547231744,1175439506233393291,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 16 ⟨54,1048898238547231744,1175439506233393291,6⟩).all (safePass 24) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨48,1048898238547231744,1157706582700621963,6⟩ = [] := by decide +kernel
private theorem row9_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 16 ⟨48,1048898238547231744,1157706582700621963,6⟩).all (safePass 24) = true := excluded_by_sheet row9_geometry (same_check _ _ row9_exclude)
private theorem row10_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨36,1048898238547231744,1157425176443388043,6⟩ = [] := by decide +kernel
private theorem row10_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row10 : (SnakePairPrunedFirst.candidates literal6 16 ⟨36,1048898238547231744,1157425176443388043,6⟩).all (safePass 24) = true := excluded_by_sheet row10_geometry (same_check _ _ row10_exclude)
private theorem row11_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨45,1076094658660271104,1152974284654674059,6⟩ = [] := by decide +kernel
private theorem row11_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row11 : (SnakePairPrunedFirst.candidates literal6 16 ⟨45,1076094658660271104,1152974284654674059,6⟩).all (safePass 24) = true := excluded_by_sheet row11_geometry (same_check _ _ row11_exclude)
private theorem row12_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨46,1076094658660271104,1153009469026762891,6⟩ = [] := by decide +kernel
private theorem row12_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row12 : (SnakePairPrunedFirst.candidates literal6 16 ⟨46,1076094658660271104,1153009469026762891,6⟩).all (safePass 24) = true := excluded_by_sheet row12_geometry (same_check _ _ row12_exclude)
private theorem row13_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨40,1076094658660271104,1152940199794213003,6⟩ = [] := by decide +kernel
private theorem row13_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row13 : (SnakePairPrunedFirst.candidates literal6 16 ⟨40,1076094658660271104,1152940199794213003,6⟩).all (safePass 24) = true := excluded_by_sheet row13_geometry (same_check _ _ row13_exclude)
private theorem row14_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨36,1076094658660271104,1152939169002061963,6⟩ = [] := by decide +kernel
private theorem row14_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row14 : (SnakePairPrunedFirst.candidates literal6 16 ⟨36,1076094658660271104,1152939169002061963,6⟩).all (safePass 24) = true := excluded_by_sheet row14_geometry (same_check _ _ row14_exclude)
private theorem localCover : frontier literal6 16 2 ⟨60,3458623175072678912,1152921508096540811,6⟩ = [⟨57,923043808304956416,3602879705386090635,6⟩, ⟨53,923043808304956416,3467771716564975755,6⟩, ⟨45,923043808304956416,3458799701682323595,6⟩, ⟨57,643573241291736064,1369094290210324619,6⟩, ⟨58,643573241291736064,1513209478286180491,6⟩, ⟨48,643573241291736064,1225260577111179403,6⟩, ⟨40,643573241291736064,1224980201646096523,6⟩, ⟨53,1048898238547231744,1166432306978652299,6⟩, ⟨54,1048898238547231744,1175439506233393291,6⟩, ⟨48,1048898238547231744,1157706582700621963,6⟩, ⟨36,1048898238547231744,1157425176443388043,6⟩, ⟨45,1076094658660271104,1152974284654674059,6⟩, ⟨46,1076094658660271104,1153009469026762891,6⟩, ⟨40,1076094658660271104,1152940199794213003,6⟩, ⟨36,1076094658660271104,1152939169002061963,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 18 ⟨60,3458623175072678912,1152921508096540811,6⟩).all (safePass 24) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact row12
  · exact row13
  · exact row14
#print axioms checked
end Unfolded26_67
