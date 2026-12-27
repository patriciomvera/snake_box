import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded26_44
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨57,616728665051627520,8214565721397575819,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 16 ⟨57,616728665051627520,8214565721397575819,6⟩).all (safePass 24) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨53,616728665051627520,8079457732576460939,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 16 ⟨53,616728665051627520,8079457732576460939,6⟩).all (safePass 24) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨45,616728665051627520,8070485717693808779,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 16 ⟨45,616728665051627520,8070485717693808779,6⟩).all (safePass 24) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨29,616728665051627520,8070450533858590859,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 16 ⟨29,616728665051627520,8070450533858590859,6⟩).all (safePass 24) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨57,625488474710212608,5980780306221809803,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 16 ⟨57,625488474710212608,5980780306221809803,6⟩).all (safePass 24) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨48,625488474710212608,5836946593122664587,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 16 ⟨48,625488474710212608,5836946593122664587,6⟩).all (safePass 24) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨40,625488474710212608,5836666217657581707,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 16 ⟨40,625488474710212608,5836666217657581707,6⟩).all (safePass 24) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨24,625488474710212608,5836665118162731147,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 16 ⟨24,625488474710212608,5836665118162731147,6⟩).all (safePass 24) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨53,760597494339207168,5778118322990137483,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 16 ⟨53,760597494339207168,5778118322990137483,6⟩).all (safePass 24) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨48,760597494339207168,5769392598712107147,6⟩ = [] := by decide +kernel
private theorem row9_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 16 ⟨48,760597494339207168,5769392598712107147,6⟩).all (safePass 24) = true := excluded_by_sheet row9_geometry (same_check _ _ row9_exclude)
private theorem row10_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨36,760597494339207168,5769111192454873227,6⟩ = [] := by decide +kernel
private theorem row10_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row10 : (SnakePairPrunedFirst.candidates literal6 16 ⟨36,760597494339207168,5769111192454873227,6⟩).all (safePass 24) = true := excluded_by_sheet row10_geometry (same_check _ _ row10_exclude)
private theorem row11_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨20,760597494339207168,5769111123736445067,6⟩ = [] := by decide +kernel
private theorem row11_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row11 : (SnakePairPrunedFirst.candidates literal6 16 ⟨20,760597494339207168,5769111123736445067,6⟩).all (safePass 24) = true := excluded_by_sheet row11_geometry (same_check _ _ row11_exclude)
private theorem row12_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨45,769849884687990784,5764660300666159243,6⟩ = [] := by decide +kernel
private theorem row12_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row12 : (SnakePairPrunedFirst.candidates literal6 16 ⟨45,769849884687990784,5764660300666159243,6⟩).all (safePass 24) = true := excluded_by_sheet row12_geometry (same_check _ _ row12_exclude)
private theorem row13_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨40,769849884687990784,5764626215805698187,6⟩ = [] := by decide +kernel
private theorem row13_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row13 : (SnakePairPrunedFirst.candidates literal6 16 ⟨40,769849884687990784,5764626215805698187,6⟩).all (safePass 24) = true := excluded_by_sheet row13_geometry (same_check _ _ row13_exclude)
private theorem row14_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨36,769849884687990784,5764625185013547147,6⟩ = [] := by decide +kernel
private theorem row14_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row14 : (SnakePairPrunedFirst.candidates literal6 16 ⟨36,769849884687990784,5764625185013547147,6⟩).all (safePass 24) = true := excluded_by_sheet row14_geometry (same_check _ _ row14_exclude)
private theorem localCover : frontier literal6 16 2 ⟨60,3152308032356220928,5764607524108025995,6⟩ = [⟨57,616728665051627520,8214565721397575819,6⟩, ⟨53,616728665051627520,8079457732576460939,6⟩, ⟨45,616728665051627520,8070485717693808779,6⟩, ⟨29,616728665051627520,8070450533858590859,6⟩, ⟨57,625488474710212608,5980780306221809803,6⟩, ⟨48,625488474710212608,5836946593122664587,6⟩, ⟨40,625488474710212608,5836666217657581707,6⟩, ⟨24,625488474710212608,5836665118162731147,6⟩, ⟨53,760597494339207168,5778118322990137483,6⟩, ⟨48,760597494339207168,5769392598712107147,6⟩, ⟨36,760597494339207168,5769111192454873227,6⟩, ⟨20,760597494339207168,5769111123736445067,6⟩, ⟨45,769849884687990784,5764660300666159243,6⟩, ⟨40,769849884687990784,5764626215805698187,6⟩, ⟨36,769849884687990784,5764625185013547147,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 18 ⟨60,3152308032356220928,5764607524108025995,6⟩).all (safePass 24) = true := by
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
end Unfolded26_44
