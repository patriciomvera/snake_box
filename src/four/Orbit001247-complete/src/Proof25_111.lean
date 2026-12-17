import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_111
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,1238621220840150016,9803491966002954379,6⟩ = [] := by decide +kernel
private theorem row0_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,1238621220840150016,9803491966002954379,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,1238621220840150016,9821224889535725707,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,1238621220840150016,9821224889535725707,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨34,1238621220840150016,9803210508206112907,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨34,1238621220840150016,9803210508206112907,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨18,1238621220840150016,9803210491026505867,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨18,1238621220840150016,9803210491026505867,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,1247628437275022336,9802929016049533067,6⟩ = [11028020746257728651, 11027950394693420171] := by decide +kernel
-- 767 proposed nodes.
private theorem row4_mask0_state0 : safeSecondOn literal6 24 2 7418723323156789856 = false := by decide +kernel
private theorem row4_mask0_state1 : safeSecondOn literal6 24 4 7418723323156789856 = false := by decide +kernel
private theorem row4_mask0_state2 : safeSecondOn literal6 24 8 7418723323156789856 = false := by decide +kernel
private theorem row4_mask0_state3 : safeSecondOn literal6 24 16 7418723323156789856 = false := by decide +kernel
private theorem row4_mask0_state4 : safeSecondOn literal6 24 32 7418723323156789856 = false := by decide +kernel
private theorem row4_mask0_state5_cover : rightFrontier literal6 24 1 0 7418723327451822964 = [(2,7418723323156789856), (4,7418723323156789856), (8,7418723323156789856), (16,7418723323156789856), (32,7418723323156789856)] := by decide +kernel
private theorem row4_mask0_state5 : safeSecondOn literal6 25 0 7418723327451822964 = false := by
  apply right_batch row4_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask0_state0
  · exact row4_mask0_state1
  · exact row4_mask0_state2
  · exact row4_mask0_state3
  · exact row4_mask0_state4
private theorem row4_mask0 : fastPass 25 11028020746257728651 = true := fastPass_from_false row4_mask0_state5
-- 839 proposed nodes.
private theorem row4_mask1_state0 : safeSecondOn literal6 24 2 7418793674721098336 = false := by decide +kernel
private theorem row4_mask1_state1 : safeSecondOn literal6 24 4 7418793674721098336 = false := by decide +kernel
private theorem row4_mask1_state2 : safeSecondOn literal6 24 8 7418793674721098336 = false := by decide +kernel
private theorem row4_mask1_state3 : safeSecondOn literal6 24 16 7418793674721098336 = false := by decide +kernel
private theorem row4_mask1_state4 : safeSecondOn literal6 24 32 7418793674721098336 = false := by decide +kernel
private theorem row4_mask1_state5_cover : rightFrontier literal6 24 1 0 7418793679016131444 = [(2,7418793674721098336), (4,7418793674721098336), (8,7418793674721098336), (16,7418793674721098336), (32,7418793674721098336)] := by decide +kernel
private theorem row4_mask1_state5 : safeSecondOn literal6 25 0 7418793679016131444 = false := by
  apply right_batch row4_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask1_state0
  · exact row4_mask1_state1
  · exact row4_mask1_state2
  · exact row4_mask1_state3
  · exact row4_mask1_state4
private theorem row4_mask1 : fastPass 25 11027950394693420171 = true := fastPass_from_false row4_mask1_state5
private theorem row4_exclude : ([11028020746257728651, 11027950394693420171] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row4_mask0, row4_mask1]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,1247628437275022336,9802929016049533067,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,1247628437275022336,9811654740327563403,6⟩ = [11054707903258723467] := by decide +kernel
-- 1147 proposed nodes.
private theorem row5_mask0_state0 : safeSecondOn literal6 24 2 7392036166155795040 = false := by decide +kernel
private theorem row5_mask0_state1 : safeSecondOn literal6 24 4 7392036166155795040 = false := by decide +kernel
private theorem row5_mask0_state2 : safeSecondOn literal6 24 8 7392036166155795040 = false := by decide +kernel
private theorem row5_mask0_state3 : safeSecondOn literal6 24 16 7392036166155795040 = false := by decide +kernel
private theorem row5_mask0_state4 : safeSecondOn literal6 24 32 7392036166155795040 = false := by decide +kernel
private theorem row5_mask0_state5_cover : rightFrontier literal6 24 1 0 7392036170450828148 = [(2,7392036166155795040), (4,7392036166155795040), (8,7392036166155795040), (16,7392036166155795040), (32,7392036166155795040)] := by decide +kernel
private theorem row5_mask0_state5 : safeSecondOn literal6 25 0 7392036170450828148 = false := by
  apply right_batch row5_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row5_mask0_state0
  · exact row5_mask0_state1
  · exact row5_mask0_state2
  · exact row5_mask0_state3
  · exact row5_mask0_state4
private theorem row5_mask0 : fastPass 25 11054707903258723467 = true := fastPass_from_false row5_mask0_state5
private theorem row5_exclude : ([11054707903258723467] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row5_mask0]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,1247628437275022336,9811654740327563403,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem localCover : frontier literal6 15 2 ⟨51,1258605961366737920,9802084591119401099,6⟩ = [⟨48,1238621220840150016,9803491966002954379,6⟩, ⟨54,1238621220840150016,9821224889535725707,6⟩, ⟨34,1238621220840150016,9803210508206112907,6⟩, ⟨18,1238621220840150016,9803210491026505867,6⟩, ⟨48,1247628437275022336,9802929016049533067,6⟩, ⟨53,1247628437275022336,9811654740327563403,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨51,1258605961366737920,9802084591119401099,6⟩).all (safePass 25) = true := by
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
end Unfolded25_111
