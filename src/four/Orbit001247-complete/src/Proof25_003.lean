import PairUnfoldedRight
open SnakePairProgram SnakePairLiteral SnakePairPrunedFirst SnakePairUnfolded SnakePairLink SnakePairFastSecond SnakePairUnfoldedRight
set_option maxRecDepth 7000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 15000000
namespace Unfolded25_3
private theorem row0_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,17280222935499669504,9007199526342859,6⟩ = [4856196651669541067, 14079559909610901707, 14079559892431294667] := by decide +kernel
-- 779 proposed nodes.
private theorem row0_mask0_state0 : safeSecondOn literal6 24 2 13590547417744977440 = false := by decide +kernel
private theorem row0_mask0_state1 : safeSecondOn literal6 24 4 13590547417744977440 = false := by decide +kernel
private theorem row0_mask0_state2 : safeSecondOn literal6 24 8 13590547417744977440 = false := by decide +kernel
private theorem row0_mask0_state3 : safeSecondOn literal6 24 16 13590547417744977440 = false := by decide +kernel
private theorem row0_mask0_state4 : safeSecondOn literal6 24 32 13590547417744977440 = false := by decide +kernel
private theorem row0_mask0_state5_cover : rightFrontier literal6 24 1 0 13590547422040010548 = [(2,13590547417744977440), (4,13590547417744977440), (8,13590547417744977440), (16,13590547417744977440), (32,13590547417744977440)] := by decide +kernel
private theorem row0_mask0_state5 : safeSecondOn literal6 25 0 13590547422040010548 = false := by
  apply right_batch row0_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask0_state0
  · exact row0_mask0_state1
  · exact row0_mask0_state2
  · exact row0_mask0_state3
  · exact row0_mask0_state4
private theorem row0_mask0 : fastPass 25 4856196651669541067 = true := fastPass_from_false row0_mask0_state5
-- 903 proposed nodes.
private theorem row0_mask1_state0 : safeSecondOn literal6 24 2 4367184159803616800 = false := by decide +kernel
private theorem row0_mask1_state1 : safeSecondOn literal6 24 4 4367184159803616800 = false := by decide +kernel
private theorem row0_mask1_state2 : safeSecondOn literal6 24 8 4367184159803616800 = false := by decide +kernel
private theorem row0_mask1_state3 : safeSecondOn literal6 24 16 4367184159803616800 = false := by decide +kernel
private theorem row0_mask1_state4 : safeSecondOn literal6 24 32 4367184159803616800 = false := by decide +kernel
private theorem row0_mask1_state5_cover : rightFrontier literal6 24 1 0 4367184164098649908 = [(2,4367184159803616800), (4,4367184159803616800), (8,4367184159803616800), (16,4367184159803616800), (32,4367184159803616800)] := by decide +kernel
private theorem row0_mask1_state5 : safeSecondOn literal6 25 0 4367184164098649908 = false := by
  apply right_batch row0_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask1_state0
  · exact row0_mask1_state1
  · exact row0_mask1_state2
  · exact row0_mask1_state3
  · exact row0_mask1_state4
private theorem row0_mask1 : fastPass 25 14079559909610901707 = true := fastPass_from_false row0_mask1_state5
-- 777 proposed nodes.
private theorem row0_mask2_state0 : safeSecondOn literal6 24 2 4367184176983223840 = false := by decide +kernel
private theorem row0_mask2_state1 : safeSecondOn literal6 24 4 4367184176983223840 = false := by decide +kernel
private theorem row0_mask2_state2 : safeSecondOn literal6 24 8 4367184176983223840 = false := by decide +kernel
private theorem row0_mask2_state3 : safeSecondOn literal6 24 16 4367184176983223840 = false := by decide +kernel
private theorem row0_mask2_state4 : safeSecondOn literal6 24 32 4367184176983223840 = false := by decide +kernel
private theorem row0_mask2_state5_cover : rightFrontier literal6 24 1 0 4367184181278256948 = [(2,4367184176983223840), (4,4367184176983223840), (8,4367184176983223840), (16,4367184176983223840), (32,4367184176983223840)] := by decide +kernel
private theorem row0_mask2_state5 : safeSecondOn literal6 25 0 4367184181278256948 = false := by
  apply right_batch row0_mask2_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0_mask2_state0
  · exact row0_mask2_state1
  · exact row0_mask2_state2
  · exact row0_mask2_state3
  · exact row0_mask2_state4
private theorem row0_mask2 : fastPass 25 14079559892431294667 = true := fastPass_from_false row0_mask2_state5
private theorem row0_exclude : ([4856196651669541067, 14079559909610901707, 14079559892431294667] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row0_mask0, row0_mask1, row0_mask2]
private theorem row0 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,17280222935499669504,9007199526342859,6⟩).all (safePass 25) = true := excluded_by_sheet row0_geometry (same_check _ _ row0_exclude)
private theorem row1_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨53,17261926993294000128,13510799151616203,6⟩ = [] := by decide +kernel
private theorem row1_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row1 : (SnakePairPrunedFirst.candidates literal6 15 ⟨53,17261926993294000128,13510799151616203,6⟩).all (safePass 25) = true := excluded_by_sheet row1_geometry (same_check _ _ row1_exclude)
private theorem row2_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨54,17261926993294000128,22517998406357195,6⟩ = [] := by decide +kernel
private theorem row2_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row2 : (SnakePairPrunedFirst.candidates literal6 15 ⟨54,17261926993294000128,22517998406357195,6⟩).all (safePass 25) = true := excluded_by_sheet row2_geometry (same_check _ _ row2_exclude)
private theorem row3_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨48,17261926993294000128,4785074873585867,6⟩ = [] := by decide +kernel
private theorem row3_exclude : ([] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and]
private theorem row3 : (SnakePairPrunedFirst.candidates literal6 15 ⟨48,17261926993294000128,4785074873585867,6⟩).all (safePass 25) = true := excluded_by_sheet row3_geometry (same_check _ _ row3_exclude)
private theorem row4_geometry : SnakePairPrunedFirst.candidates literal6 15 ⟨36,17261926993294000128,4503668616351947,6⟩ = [224807455703716043, 260273300655329483, 9483636558596690123, 9483636541417083083, 9448170696465469643, 9445918913831653579] := by decide +kernel
-- 528 proposed nodes.
private theorem row4_mask0_state0 : safeSecondOn literal6 24 2 18221936613710802464 = false := by decide +kernel
private theorem row4_mask0_state1 : safeSecondOn literal6 24 4 18221936613710802464 = false := by decide +kernel
private theorem row4_mask0_state2 : safeSecondOn literal6 24 8 18221936613710802464 = false := by decide +kernel
private theorem row4_mask0_state3 : safeSecondOn literal6 24 16 18221936613710802464 = false := by decide +kernel
private theorem row4_mask0_state4 : safeSecondOn literal6 24 32 18221936613710802464 = false := by decide +kernel
private theorem row4_mask0_state5_cover : rightFrontier literal6 24 1 0 18221936618005835572 = [(2,18221936613710802464), (4,18221936613710802464), (8,18221936613710802464), (16,18221936613710802464), (32,18221936613710802464)] := by decide +kernel
private theorem row4_mask0_state5 : safeSecondOn literal6 25 0 18221936618005835572 = false := by
  apply right_batch row4_mask0_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask0_state0
  · exact row4_mask0_state1
  · exact row4_mask0_state2
  · exact row4_mask0_state3
  · exact row4_mask0_state4
private theorem row4_mask0 : fastPass 25 224807455703716043 = true := fastPass_from_false row4_mask0_state5
-- 847 proposed nodes.
private theorem row4_mask1_state0 : safeSecondOn literal6 24 2 18186470768759189024 = false := by decide +kernel
private theorem row4_mask1_state1 : safeSecondOn literal6 24 4 18186470768759189024 = false := by decide +kernel
private theorem row4_mask1_state2 : safeSecondOn literal6 24 8 18186470768759189024 = false := by decide +kernel
private theorem row4_mask1_state3 : safeSecondOn literal6 24 16 18186470768759189024 = false := by decide +kernel
private theorem row4_mask1_state4 : safeSecondOn literal6 24 32 18186470768759189024 = false := by decide +kernel
private theorem row4_mask1_state5_cover : rightFrontier literal6 24 1 0 18186470773054222132 = [(2,18186470768759189024), (4,18186470768759189024), (8,18186470768759189024), (16,18186470768759189024), (32,18186470768759189024)] := by decide +kernel
private theorem row4_mask1_state5 : safeSecondOn literal6 25 0 18186470773054222132 = false := by
  apply right_batch row4_mask1_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask1_state0
  · exact row4_mask1_state1
  · exact row4_mask1_state2
  · exact row4_mask1_state3
  · exact row4_mask1_state4
private theorem row4_mask1 : fastPass 25 260273300655329483 = true := fastPass_from_false row4_mask1_state5
-- 1207 proposed nodes.
private theorem row4_mask2_state0 : safeSecondOn literal6 24 2 8963107510817828384 = false := by decide +kernel
private theorem row4_mask2_state1 : safeSecondOn literal6 24 4 8963107510817828384 = false := by decide +kernel
private theorem row4_mask2_state2 : safeSecondOn literal6 24 8 8963107510817828384 = false := by decide +kernel
private theorem row4_mask2_state3 : safeSecondOn literal6 24 16 8963107510817828384 = false := by decide +kernel
private theorem row4_mask2_state4 : safeSecondOn literal6 24 32 8963107510817828384 = false := by decide +kernel
private theorem row4_mask2_state5_cover : rightFrontier literal6 24 1 0 8963107515112861492 = [(2,8963107510817828384), (4,8963107510817828384), (8,8963107510817828384), (16,8963107510817828384), (32,8963107510817828384)] := by decide +kernel
private theorem row4_mask2_state5 : safeSecondOn literal6 25 0 8963107515112861492 = false := by
  apply right_batch row4_mask2_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask2_state0
  · exact row4_mask2_state1
  · exact row4_mask2_state2
  · exact row4_mask2_state3
  · exact row4_mask2_state4
private theorem row4_mask2 : fastPass 25 9483636558596690123 = true := fastPass_from_false row4_mask2_state5
-- 1011 proposed nodes.
private theorem row4_mask3_state0 : safeSecondOn literal6 24 2 8963107527997435424 = false := by decide +kernel
private theorem row4_mask3_state1 : safeSecondOn literal6 24 4 8963107527997435424 = false := by decide +kernel
private theorem row4_mask3_state2 : safeSecondOn literal6 24 8 8963107527997435424 = false := by decide +kernel
private theorem row4_mask3_state3 : safeSecondOn literal6 24 16 8963107527997435424 = false := by decide +kernel
private theorem row4_mask3_state4 : safeSecondOn literal6 24 32 8963107527997435424 = false := by decide +kernel
private theorem row4_mask3_state5_cover : rightFrontier literal6 24 1 0 8963107532292468532 = [(2,8963107527997435424), (4,8963107527997435424), (8,8963107527997435424), (16,8963107527997435424), (32,8963107527997435424)] := by decide +kernel
private theorem row4_mask3_state5 : safeSecondOn literal6 25 0 8963107532292468532 = false := by
  apply right_batch row4_mask3_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask3_state0
  · exact row4_mask3_state1
  · exact row4_mask3_state2
  · exact row4_mask3_state3
  · exact row4_mask3_state4
private theorem row4_mask3 : fastPass 25 9483636541417083083 = true := fastPass_from_false row4_mask3_state5
-- 770 proposed nodes.
private theorem row4_mask4_state0 : safeSecondOn literal6 24 2 8998573372949048864 = false := by decide +kernel
private theorem row4_mask4_state1 : safeSecondOn literal6 24 4 8998573372949048864 = false := by decide +kernel
private theorem row4_mask4_state2 : safeSecondOn literal6 24 8 8998573372949048864 = false := by decide +kernel
private theorem row4_mask4_state3 : safeSecondOn literal6 24 16 8998573372949048864 = false := by decide +kernel
private theorem row4_mask4_state4 : safeSecondOn literal6 24 32 8998573372949048864 = false := by decide +kernel
private theorem row4_mask4_state5_cover : rightFrontier literal6 24 1 0 8998573377244081972 = [(2,8998573372949048864), (4,8998573372949048864), (8,8998573372949048864), (16,8998573372949048864), (32,8998573372949048864)] := by decide +kernel
private theorem row4_mask4_state5 : safeSecondOn literal6 25 0 8998573377244081972 = false := by
  apply right_batch row4_mask4_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask4_state0
  · exact row4_mask4_state1
  · exact row4_mask4_state2
  · exact row4_mask4_state3
  · exact row4_mask4_state4
private theorem row4_mask4 : fastPass 25 9448170696465469643 = true := fastPass_from_false row4_mask4_state5
-- 719 proposed nodes.
private theorem row4_mask5_state0 : safeSecondOn literal6 24 2 9000825155582864928 = false := by decide +kernel
private theorem row4_mask5_state1 : safeSecondOn literal6 24 4 9000825155582864928 = false := by decide +kernel
private theorem row4_mask5_state2 : safeSecondOn literal6 24 8 9000825155582864928 = false := by decide +kernel
private theorem row4_mask5_state3 : safeSecondOn literal6 24 16 9000825155582864928 = false := by decide +kernel
private theorem row4_mask5_state4 : safeSecondOn literal6 24 32 9000825155582864928 = false := by decide +kernel
private theorem row4_mask5_state5_cover : rightFrontier literal6 24 1 0 9000825159877898036 = [(2,9000825155582864928), (4,9000825155582864928), (8,9000825155582864928), (16,9000825155582864928), (32,9000825155582864928)] := by decide +kernel
private theorem row4_mask5_state5 : safeSecondOn literal6 25 0 9000825159877898036 = false := by
  apply right_batch row4_mask5_state5_cover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row4_mask5_state0
  · exact row4_mask5_state1
  · exact row4_mask5_state2
  · exact row4_mask5_state3
  · exact row4_mask5_state4
private theorem row4_mask5 : fastPass 25 9445918913831653579 = true := fastPass_from_false row4_mask5_state5
private theorem row4_exclude : ([224807455703716043, 260273300655329483, 9483636558596690123, 9483636541417083083, 9448170696465469643, 9445918913831653579] : List Nat).all (fastPass 25) = true := by simp only [List.all_cons, List.all_nil, Bool.true_and, row4_mask0, row4_mask1, row4_mask2, row4_mask3, row4_mask4, row4_mask5]
private theorem row4 : (SnakePairPrunedFirst.candidates literal6 15 ⟨36,17261926993294000128,4503668616351947,6⟩).all (safePass 25) = true := excluded_by_sheet row4_geometry (same_check _ _ row4_exclude)
private theorem localCover : frontier literal6 15 2 ⟨20,17293733734383878144,269504715,5⟩ = [⟨53,17280222935499669504,9007199526342859,6⟩, ⟨53,17261926993294000128,13510799151616203,6⟩, ⟨54,17261926993294000128,22517998406357195,6⟩, ⟨48,17261926993294000128,4785074873585867,6⟩, ⟨36,17261926993294000128,4503668616351947,6⟩] := by decide +kernel
theorem checked : (SnakePairPrunedFirst.candidates literal6 17 ⟨20,17293733734383878144,269504715,5⟩).all (safePass 25) = true := by
  apply unfolded localCover
  intro t h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact row0
  · exact row1
  · exact row2
  · exact row3
  · exact row4
#print axioms checked
end Unfolded25_3
