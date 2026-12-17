import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded26_88
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨58,4673712166662312960,2810246170163576971,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 16 ⟨58,4673712166662312960,2810246170163576971,6⟩).all (safePass 24) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨48,4673712166662312960,2522297268988575883,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 16 ⟨48,4673712166662312960,2522297268988575883,6⟩).all (safePass 24) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨40,4673712166662312960,2522016893523493003,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 16 ⟨40,4673712166662312960,2522016893523493003,6⟩).all (safePass 24) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨24,4673712166662312960,2522015794028642443,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 16 ⟨24,4673712166662312960,2522015794028642443,6⟩).all (safePass 24) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨58,4671734145260721152,3314649328429072523,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 16 ⟨58,4671734145260721152,3314649328429072523,6⟩).all (safePass 24) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨51,4671734145260721152,3028670752091046027,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 16 ⟨51,4671734145260721152,3028670752091046027,6⟩).all (safePass 24) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨43,4671734145260721152,3026427748370382987,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 16 ⟨43,4671734145260721152,3026427748370382987,6⟩).all (safePass 24) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨48,4959691842528744448,2450802624904069259,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 16 ⟨48,4959691842528744448,2450802624904069259,6⟩).all (safePass 24) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨51,4959691842528744448,2452772949741043851,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 16 ⟨51,4959691842528744448,2452772949741043851,6⟩).all (safePass 24) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨40,4962215221714490368,2449961498508820619,6⟩ = [] := by decide +kernel
private theorem row9_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 16 ⟨40,4962215221714490368,2449961498508820619,6⟩).all (safePass 24) = true := excluded_by_sheet row9_geometry (same_check _ _ row9_exclude)
private theorem row10_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨43,4962215221714490368,2449969195090215051,6⟩ = [] := by decide +kernel
private theorem row10_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row10 : (SnakePairPrunedFirst.candidates literal6 16 ⟨43,4962215221714490368,2449969195090215051,6⟩).all (safePass 24) = true := excluded_by_sheet row10_geometry (same_check _ _ row10_exclude)
private theorem localCover : frontier literal6 16 2 ⟨57,5611308612637168640,2449958199973937291,6⟩ = [⟨58,4673712166662312960,2810246170163576971,6⟩, ⟨48,4673712166662312960,2522297268988575883,6⟩, ⟨40,4673712166662312960,2522016893523493003,6⟩, ⟨24,4673712166662312960,2522015794028642443,6⟩, ⟨58,4671734145260721152,3314649328429072523,6⟩, ⟨51,4671734145260721152,3028670752091046027,6⟩, ⟨43,4671734145260721152,3026427748370382987,6⟩, ⟨48,4959691842528744448,2450802624904069259,6⟩, ⟨51,4959691842528744448,2452772949741043851,6⟩, ⟨40,4962215221714490368,2449961498508820619,6⟩, ⟨43,4962215221714490368,2449969195090215051,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 18 ⟨57,5611308612637168640,2449958199973937291,6⟩).all (safePass 24) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
#print axioms checked
end Unfolded26_88
