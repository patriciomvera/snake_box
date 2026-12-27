import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_109
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨60,32213990196384768,11313042266102202507,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨60,32213990196384768,11313042266102202507,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,32213990196384768,10160402236472066187,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,32213990196384768,10160402236472066187,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨40,32213990196384768,10160121861006983307,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨40,32213990196384768,10160121861006983307,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨24,32213990196384768,10160120761512132747,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨24,32213990196384768,10160120761512132747,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,1167122178642023424,10089470542340980875,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,1167122178642023424,10089470542340980875,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,1167122178642023424,10107203465873752203,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,1167122178642023424,10107203465873752203,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨34,1167122178642023424,10089189084544139403,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 15 ⟨34,1167122178642023424,10089189084544139403,6⟩).all (safePass 25) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,1167122178642023424,10089189067364532363,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,1167122178642023424,10089189067364532363,6⟩).all (safePass 25) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨40,1185346583872671744,10088068665015566475,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 15 ⟨40,1185346583872671744,10088068665015566475,6⟩).all (safePass 25) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨46,1185346583872671744,10088137934248116363,6⟩ = [] := by decide +kernel
private theorem row9_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 15 ⟨46,1185346583872671744,10088137934248116363,6⟩).all (safePass 25) = true := excluded_by_sheet row9_geometry (same_check _ _ row9_exclude)
private theorem row10_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨34,1185346583872671744,10088067582683807883,6⟩ = [] := by decide +kernel
private theorem row10_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row10 : (SnakePairPrunedFirst.candidates literal6 15 ⟨34,1185346583872671744,10088067582683807883,6⟩).all (safePass 25) = true := excluded_by_sheet row10_geometry (same_check _ _ row10_exclude)
private theorem row11_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨10,1185346583872671744,10088067565503939723,6⟩ = [] := by decide +kernel
private theorem row11_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row11 : (SnakePairPrunedFirst.candidates literal6 15 ⟨10,1185346583872671744,10088067565503939723,6⟩).all (safePass 25) = true := excluded_by_sheet row11_geometry (same_check _ _ row11_exclude)
private theorem row12_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨24,1185418069291307008,10088063167541313675,6⟩ = [] := by decide +kernel
private theorem row12_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row12 : (SnakePairPrunedFirst.candidates literal6 15 ⟨24,1185418069291307008,10088063167541313675,6⟩).all (safePass 25) = true := excluded_by_sheet row12_geometry (same_check _ _ row12_exclude)
private theorem row13_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,1185418069291307008,10088063167524798603,6⟩ = [] := by decide +kernel
private theorem row13_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row13 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,1185418069291307008,10088063167524798603,6⟩).all (safePass 25) = true := excluded_by_sheet row13_geometry (same_check _ _ row13_exclude)
private theorem row14_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨10,1185418069291307008,10088063167524537483,6⟩ = [] := by decide +kernel
private theorem row14_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row14 : (SnakePairPrunedFirst.candidates literal6 15 ⟨10,1185418069291307008,10088063167524537483,6⟩).all (safePass 25) = true := excluded_by_sheet row14_geometry (same_check _ _ row14_exclude)
private theorem localCover : frontier literal6 15 2 ⟨58,1258605961366737920,10088063167457427595,6⟩ = [⟨60,32213990196384768,11313042266102202507,6⟩, ⟨48,32213990196384768,10160402236472066187,6⟩, ⟨40,32213990196384768,10160121861006983307,6⟩, ⟨24,32213990196384768,10160120761512132747,6⟩, ⟨48,1167122178642023424,10089470542340980875,6⟩, ⟨54,1167122178642023424,10107203465873752203,6⟩, ⟨34,1167122178642023424,10089189084544139403,6⟩, ⟨18,1167122178642023424,10089189067364532363,6⟩, ⟨40,1185346583872671744,10088068665015566475,6⟩, ⟨46,1185346583872671744,10088137934248116363,6⟩, ⟨34,1185346583872671744,10088067582683807883,6⟩, ⟨10,1185346583872671744,10088067565503939723,6⟩, ⟨24,1185418069291307008,10088063167541313675,6⟩, ⟨18,1185418069291307008,10088063167524798603,6⟩, ⟨10,1185418069291307008,10088063167524537483,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨58,1258605961366737920,10088063167457427595,6⟩).all (safePass 25) = true := by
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
end Unfolded25_109
