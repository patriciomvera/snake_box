import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_16
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨29,12826180493836820480,1845510347,5⟩ = [10492442807752474827, 9339521371865104587] := by decide +kernel
-- 900 proposed nodes.
private theorem row0_mask0_state0 : safeSecondOn literal6 24 2 7954301261662043680 = false := by decide +kernel
private theorem row0_mask0_state1 : safeSecondOn literal6 24 4 7954301261662043680 = false := by decide +kernel
private theorem row0_mask0_state2 : safeSecondOn literal6 24 8 7954301261662043680 = false := by decide +kernel
private theorem row0_mask0_state3 : safeSecondOn literal6 24 16 7954301261662043680 = false := by decide +kernel
private theorem row0_mask0_state4 : safeSecondOn literal6 24 32 7954301261662043680 = false := by decide +kernel
private theorem row0_mask0_state5_cover : rightFrontier literal6 24 1 0 7954301265957076788 = [(2,7954301261662043680), (4,7954301261662043680), (8,7954301261662043680), (16,7954301261662043680), (32,7954301261662043680)] := by decide +kernel
private theorem row0_mask0_state5 : safeSecondOn literal6 25 0 7954301265957076788 = false := by
  apply right_batch row0_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask0_state0
  · exact row0_mask0_state1
  · exact row0_mask0_state2
  · exact row0_mask0_state3
  · exact row0_mask0_state4
private theorem row0_mask0 : fastPass 25 10492442807752474827 = true := fastPass_from_false row0_mask0_state5
-- 1198 proposed nodes.
private theorem row0_mask1_state0 : safeSecondOn literal6 24 2 9107222697549413920 = false := by decide +kernel
private theorem row0_mask1_state1 : safeSecondOn literal6 24 4 9107222697549413920 = false := by decide +kernel
private theorem row0_mask1_state2 : safeSecondOn literal6 24 8 9107222697549413920 = false := by decide +kernel
private theorem row0_mask1_state3 : safeSecondOn literal6 23 17 9106941222555532832 = false := by decide +kernel
private theorem row0_mask1_state4 : safeSecondOn literal6 23 18 9106941222555532832 = false := by decide +kernel
private theorem row0_mask1_state5 : safeSecondOn literal6 23 24 9106941222555532832 = false := by decide +kernel
private theorem row0_mask1_state6 : safeSecondOn literal6 23 48 9106941222555532832 = false := by decide +kernel
private theorem row0_mask1_state7_cover : rightFrontier literal6 23 1 16 9107222697549413920 = [(17,9106941222555532832), (18,9106941222555532832), (24,9106941222555532832), (48,9106941222555532832)] := by decide +kernel
private theorem row0_mask1_state7 : safeSecondOn literal6 24 16 9107222697549413920 = false := by
  apply right_batch row0_mask1_state7_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact row0_mask1_state3
  · exact row0_mask1_state4
  · exact row0_mask1_state5
  · exact row0_mask1_state6
private theorem row0_mask1_state8 : safeSecondOn literal6 24 32 9107222697549413920 = false := by decide +kernel
private theorem row0_mask1_state9_cover : rightFrontier literal6 24 1 0 9107222701844447028 = [(2,9107222697549413920), (4,9107222697549413920), (8,9107222697549413920), (16,9107222697549413920), (32,9107222697549413920)] := by decide +kernel
private theorem row0_mask1_state9 : safeSecondOn literal6 25 0 9107222701844447028 = false := by
  apply right_batch row0_mask1_state9_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask1_state0
  · exact row0_mask1_state1
  · exact row0_mask1_state2
  · exact row0_mask1_state7
  · exact row0_mask1_state8
private theorem row0_mask1 : fastPass 25 9339521371865104587 = true := fastPass_from_false row0_mask1_state9
private theorem row0_exclude : ([10492442807752474827, 9339521371865104587] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row0_mask0, row0_mask1]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨29,12826180493836820480,1845510347,5⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,12826180493836820480,144115189384495307,6⟩ = [9483636559404089547] := by decide +kernel
-- 1423 proposed nodes.
private theorem row1_mask0_state0 : safeSecondOn literal6 24 2 8963107510010428960 = false := by decide +kernel
private theorem row1_mask0_state1 : safeSecondOn literal6 24 4 8963107510010428960 = false := by decide +kernel
private theorem row1_mask0_state2 : safeSecondOn literal6 24 8 8963107510010428960 = false := by decide +kernel
private theorem row1_mask0_state3 : safeSecondOn literal6 23 17 8962826035016547872 = false := by decide +kernel
private theorem row1_mask0_state4 : safeSecondOn literal6 23 18 8962826035016547872 = false := by decide +kernel
private theorem row1_mask0_state5 : safeSecondOn literal6 23 24 8962826035016547872 = false := by decide +kernel
private theorem row1_mask0_state6 : safeSecondOn literal6 23 48 8962826035016547872 = false := by decide +kernel
private theorem row1_mask0_state7_cover : rightFrontier literal6 23 1 16 8963107510010428960 = [(17,8962826035016547872), (18,8962826035016547872), (24,8962826035016547872), (48,8962826035016547872)] := by decide +kernel
private theorem row1_mask0_state7 : safeSecondOn literal6 24 16 8963107510010428960 = false := by
  apply right_batch row1_mask0_state7_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact row1_mask0_state3
  · exact row1_mask0_state4
  · exact row1_mask0_state5
  · exact row1_mask0_state6
private theorem row1_mask0_state8 : safeSecondOn literal6 24 32 8963107510010428960 = false := by decide +kernel
private theorem row1_mask0_state9_cover : rightFrontier literal6 24 1 0 8963107514305462068 = [(2,8963107510010428960), (4,8963107510010428960), (8,8963107510010428960), (16,8963107510010428960), (32,8963107510010428960)] := by decide +kernel
private theorem row1_mask0_state9 : safeSecondOn literal6 25 0 8963107514305462068 = false := by
  apply right_batch row1_mask0_state9_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask0_state0
  · exact row1_mask0_state1
  · exact row1_mask0_state2
  · exact row1_mask0_state7
  · exact row1_mask0_state8
private theorem row1_mask0 : fastPass 25 9483636559404089547 = true := fastPass_from_false row1_mask0_state9
private theorem row1_exclude : ([9483636559404089547] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row1_mask0]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,12826180493836820480,144115189384495307,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨57,3600547861612208128,720575941654364363,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨57,3600547861612208128,720575941654364363,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨63,3600547861612208128,9799832790433284299,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨63,3600547861612208128,9799832790433284299,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨51,3600547861612208128,578712553392193739,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨51,3600547861612208128,578712553392193739,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨43,3600547861612208128,576469549671530699,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨43,3600547861612208128,576469549671530699,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem localCover : frontier literal6 15 2 ⟨27,13546756434786525184,1275085003,5⟩ = [⟨29,12826180493836820480,1845510347,5⟩, ⟨57,12826180493836820480,144115189384495307,6⟩, ⟨57,3600547861612208128,720575941654364363,6⟩, ⟨63,3600547861612208128,9799832790433284299,6⟩, ⟨51,3600547861612208128,578712553392193739,6⟩, ⟨43,3600547861612208128,576469549671530699,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨27,13546756434786525184,1275085003,5⟩).all (safePass 25) = true := by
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
end Unfolded25_16
