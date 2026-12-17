import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_40
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨29,13803321150547165184,1618002059,5⟩ = [9909373234471551115, 9909390689218642059] := by decide +kernel
-- 610 proposed nodes.
private theorem row0_mask0_state0 : safeSecondOn literal6 24 2 8537370834942967392 = false := by decide +kernel
private theorem row0_mask0_state1 : safeSecondOn literal6 24 4 8537370834942967392 = false := by decide +kernel
private theorem row0_mask0_state2 : safeSecondOn literal6 24 8 8537370834942967392 = false := by decide +kernel
private theorem row0_mask0_state3 : safeSecondOn literal6 24 16 8537370834942967392 = false := by decide +kernel
private theorem row0_mask0_state4 : safeSecondOn literal6 24 32 8537370834942967392 = false := by decide +kernel
private theorem row0_mask0_state5_cover : rightFrontier literal6 24 1 0 8537370839238000500 = [(2,8537370834942967392), (4,8537370834942967392), (8,8537370834942967392), (16,8537370834942967392), (32,8537370834942967392)] := by decide +kernel
private theorem row0_mask0_state5 : safeSecondOn literal6 25 0 8537370839238000500 = false := by
  apply right_batch row0_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask0_state0
  · exact row0_mask0_state1
  · exact row0_mask0_state2
  · exact row0_mask0_state3
  · exact row0_mask0_state4
private theorem row0_mask0 : fastPass 25 9909373234471551115 = true := fastPass_from_false row0_mask0_state5
-- 900 proposed nodes.
private theorem row0_mask1_state0 : safeSecondOn literal6 24 2 8537353380195876448 = false := by decide +kernel
private theorem row0_mask1_state1 : safeSecondOn literal6 24 4 8537353380195876448 = false := by decide +kernel
private theorem row0_mask1_state2 : safeSecondOn literal6 24 8 8537353380195876448 = false := by decide +kernel
private theorem row0_mask1_state3 : safeSecondOn literal6 24 16 8537353380195876448 = false := by decide +kernel
private theorem row0_mask1_state4 : safeSecondOn literal6 24 32 8537353380195876448 = false := by decide +kernel
private theorem row0_mask1_state5_cover : rightFrontier literal6 24 1 0 8537353384490909556 = [(2,8537353380195876448), (4,8537353380195876448), (8,8537353380195876448), (16,8537353380195876448), (32,8537353380195876448)] := by decide +kernel
private theorem row0_mask1_state5 : safeSecondOn literal6 25 0 8537353384490909556 = false := by
  apply right_batch row0_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask1_state0
  · exact row0_mask1_state1
  · exact row0_mask1_state2
  · exact row0_mask1_state3
  · exact row0_mask1_state4
private theorem row0_mask1 : fastPass 25 9909390689218642059 = true := fastPass_from_false row0_mask1_state5
private theorem row0_exclude : ([9909373234471551115, 9909390689218642059] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row0_mask0, row0_mask1]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨29,13803321150547165184,1618002059,5⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,13803321150547165184,9007200335872139,6⟩ = [9918397887936512139, 9918389091977707659] := by decide +kernel
-- 1300 proposed nodes.
private theorem row1_mask0_state0 : safeSecondOn literal6 24 2 8528346181478006368 = false := by decide +kernel
private theorem row1_mask0_state1 : safeSecondOn literal6 24 4 8528346181478006368 = false := by decide +kernel
private theorem row1_mask0_state2 : safeSecondOn literal6 24 8 8528346181478006368 = false := by decide +kernel
private theorem row1_mask0_state3 : safeSecondOn literal6 24 16 8528346181478006368 = false := by decide +kernel
private theorem row1_mask0_state4 : safeSecondOn literal6 24 32 8528346181478006368 = false := by decide +kernel
private theorem row1_mask0_state5_cover : rightFrontier literal6 24 1 0 8528346185773039476 = [(2,8528346181478006368), (4,8528346181478006368), (8,8528346181478006368), (16,8528346181478006368), (32,8528346181478006368)] := by decide +kernel
private theorem row1_mask0_state5 : safeSecondOn literal6 25 0 8528346185773039476 = false := by
  apply right_batch row1_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask0_state0
  · exact row1_mask0_state1
  · exact row1_mask0_state2
  · exact row1_mask0_state3
  · exact row1_mask0_state4
private theorem row1_mask0 : fastPass 25 9918397887936512139 = true := fastPass_from_false row1_mask0_state5
-- 1251 proposed nodes.
private theorem row1_mask1_state0 : safeSecondOn literal6 24 2 8528354977436810848 = false := by decide +kernel
private theorem row1_mask1_state1 : safeSecondOn literal6 24 4 8528354977436810848 = false := by decide +kernel
private theorem row1_mask1_state2 : safeSecondOn literal6 24 8 8528354977436810848 = false := by decide +kernel
private theorem row1_mask1_state3 : safeSecondOn literal6 24 16 8528354977436810848 = false := by decide +kernel
private theorem row1_mask1_state4 : safeSecondOn literal6 24 32 8528354977436810848 = false := by decide +kernel
private theorem row1_mask1_state5_cover : rightFrontier literal6 24 1 0 8528354981731843956 = [(2,8528354977436810848), (4,8528354977436810848), (8,8528354977436810848), (16,8528354977436810848), (32,8528354977436810848)] := by decide +kernel
private theorem row1_mask1_state5 : safeSecondOn literal6 25 0 8528354981731843956 = false := by
  apply right_batch row1_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row1_mask1_state0
  · exact row1_mask1_state1
  · exact row1_mask1_state2
  · exact row1_mask1_state3
  · exact row1_mask1_state4
private theorem row1_mask1 : fastPass 25 9918389091977707659 = true := fastPass_from_false row1_mask1_state5
private theorem row1_exclude : ([9918397887936512139, 9918389091977707659] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row1_mask0, row1_mask1]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,13803321150547165184,9007200335872139,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,12650118102781001728,13510799961145483,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,12650118102781001728,13510799961145483,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,12650118102781001728,4785075683115147,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,12650118102781001728,4785075683115147,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨60,12650118102781001728,1157425105313251467,6⟩ = [] := by decide +kernel
private theorem row4_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨60,12650118102781001728,1157425105313251467,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem row5_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨36,12650118102781001728,4503669425881227,6⟩ = [] := by decide +kernel
private theorem row5_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row5 : (SnakePairPrunedFirst.candidates literal6 15 ⟨36,12650118102781001728,4503669425881227,6⟩).all (safePass 25) = true := excluded_by_sheet row5_geometry (same_check _ _ row5_exclude)
private theorem localCover : frontier literal6 15 2 ⟨20,13816831949968244736,1079033995,5⟩ = [⟨29,13803321150547165184,1618002059,5⟩, ⟨53,13803321150547165184,9007200335872139,6⟩, ⟨53,12650118102781001728,13510799961145483,6⟩, ⟨48,12650118102781001728,4785075683115147,6⟩, ⟨60,12650118102781001728,1157425105313251467,6⟩, ⟨36,12650118102781001728,4503669425881227,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨20,13816831949968244736,1079033995,5⟩).all (safePass 25) = true := by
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
end Unfolded25_40
