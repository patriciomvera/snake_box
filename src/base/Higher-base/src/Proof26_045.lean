import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded26_45
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨57,2356283603944734720,5620492336032170123,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 16 ⟨57,2356283603944734720,5620492336032170123,6⟩).all (safePass 24) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨51,2356283603944734720,5478628947769999499,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 16 ⟨51,2356283603944734720,5478628947769999499,6⟩).all (safePass 24) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨43,2356283603944734720,5476385944049336459,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 16 ⟨43,2356283603944734720,5476385944049336459,6⟩).all (safePass 24) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨27,2356283603944734720,5476377148090531979,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 16 ⟨27,2356283603944734720,5476377148090531979,6⟩).all (safePass 24) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨57,2358261625480544256,5116089177766674571,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 16 ⟨57,2358261625480544256,5116089177766674571,6⟩).all (safePass 24) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨48,2358261625480544256,4972255464667529355,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 16 ⟨48,2358261625480544256,4972255464667529355,6⟩).all (safePass 24) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem row6_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨40,2358261625480544256,4971975089202446475,6⟩ = [] := by decide +kernel
private theorem row6_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row6 : (SnakePairPrunedFirst.candidates literal6 16 ⟨40,2358261625480544256,4971975089202446475,6⟩).all (safePass 24) = true := excluded_by_sheet row6_geometry (same_check _ _ row6_exclude)
private theorem row7_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨24,2358261625480544256,4971973989707595915,6⟩ = [] := by decide +kernel
private theorem row7_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row7 : (SnakePairPrunedFirst.candidates literal6 16 ⟨24,2358261625480544256,4971973989707595915,6⟩).all (safePass 24) = true := excluded_by_sheet row7_geometry (same_check _ _ row7_exclude)
private theorem row8_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨51,2500126096090988544,4903294095373418635,6⟩ = [] := by decide +kernel
private theorem row8_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row8 : (SnakePairPrunedFirst.candidates literal6 16 ⟨51,2500126096090988544,4903294095373418635,6⟩).all (safePass 24) = true := excluded_by_sheet row8_geometry (same_check _ _ row8_exclude)
private theorem row9_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨48,2500126096090988544,4901323770536444043,6⟩ = [] := by decide +kernel
private theorem row9_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row9 : (SnakePairPrunedFirst.candidates literal6 16 ⟨48,2500126096090988544,4901323770536444043,6⟩).all (safePass 24) = true := excluded_by_sheet row9_geometry (same_check _ _ row9_exclude)
private theorem row10_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨34,2500126096090988544,4901042312739602571,6⟩ = [] := by decide +kernel
private theorem row10_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row10 : (SnakePairPrunedFirst.candidates literal6 16 ⟨34,2500126096090988544,4901042312739602571,6⟩).all (safePass 24) = true := excluded_by_sheet row10_geometry (same_check _ _ row10_exclude)
private theorem row11_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨18,2500126096090988544,4901042295559995531,6⟩ = [] := by decide +kernel
private theorem row11_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row11 : (SnakePairPrunedFirst.candidates literal6 16 ⟨18,2500126096090988544,4901042295559995531,6⟩).all (safePass 24) = true := excluded_by_sheet row11_geometry (same_check _ _ row11_exclude)
private theorem row12_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨43,2502649475276996608,4899929589792424075,6⟩ = [] := by decide +kernel
private theorem row12_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row12 : (SnakePairPrunedFirst.candidates literal6 16 ⟨43,2502649475276996608,4899929589792424075,6⟩).all (safePass 24) = true := excluded_by_sheet row12_geometry (same_check _ _ row12_exclude)
private theorem row13_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨40,2502649475276996608,4899921893211029643,6⟩ = [] := by decide +kernel
private theorem row13_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row13 : (SnakePairPrunedFirst.candidates literal6 16 ⟨40,2502649475276996608,4899921893211029643,6⟩).all (safePass 24) = true := excluded_by_sheet row13_geometry (same_check _ _ row13_exclude)
private theorem row14_geometry : SnakePairPrunedFirst.candidates literal6 16 ⟨34,2502649475276996608,4899920810879271051,6⟩ = [] := by decide +kernel
private theorem row14_exclude : ([] : List Nat).all (fastPass 24) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row14 : (SnakePairPrunedFirst.candidates literal6 16 ⟨34,2502649475276996608,4899920810879271051,6⟩).all (safePass 24) = true := excluded_by_sheet row14_geometry (same_check _ _ row14_exclude)
private theorem localCover : frontier literal6 16 2 ⟨58,3152308032356220928,4899916395652890763,6⟩ = [⟨57,2356283603944734720,5620492336032170123,6⟩, ⟨51,2356283603944734720,5478628947769999499,6⟩, ⟨43,2356283603944734720,5476385944049336459,6⟩, ⟨27,2356283603944734720,5476377148090531979,6⟩, ⟨57,2358261625480544256,5116089177766674571,6⟩, ⟨48,2358261625480544256,4972255464667529355,6⟩, ⟨40,2358261625480544256,4971975089202446475,6⟩, ⟨24,2358261625480544256,4971973989707595915,6⟩, ⟨51,2500126096090988544,4903294095373418635,6⟩, ⟨48,2500126096090988544,4901323770536444043,6⟩, ⟨34,2500126096090988544,4901042312739602571,6⟩, ⟨18,2500126096090988544,4901042295559995531,6⟩, ⟨43,2502649475276996608,4899929589792424075,6⟩, ⟨40,2502649475276996608,4899921893211029643,6⟩, ⟨34,2502649475276996608,4899920810879271051,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 18 ⟨58,3152308032356220928,4899916395652890763,6⟩).all (safePass 24) = true := by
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
end Unfolded26_45
