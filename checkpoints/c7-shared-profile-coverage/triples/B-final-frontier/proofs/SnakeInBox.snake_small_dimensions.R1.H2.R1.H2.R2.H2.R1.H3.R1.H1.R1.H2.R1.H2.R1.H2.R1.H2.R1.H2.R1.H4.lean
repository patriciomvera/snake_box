import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/- Exact short dependency cone of archived LRAT row 33891: rows 26181, 29319, 8643, 27220; nine CNF input clauses 5973,5976,5971,1624,1626,1629,4600,4602,4605. -/
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H4 := by
  intro f hs hBoth
  rcases hs with ⟨_,hd,_,_,hf,_⟩
  have d0 := (hd ⟨34,by decide⟩ hBoth.1).1
  have d1 := (hd ⟨98,by decide⟩ hBoth.2).1
  change ([36,33,39,43,51,3,99] : List Nat).countP f ≤ 2 at d0
  change ([100,97,103,107,115,67,35] : List Nat).countP f ≤ 2 at d1
  have h39 : f 39 ∨ f 103 := (hf ⟨38,by decide⟩ (by decide)).1 (by decide)
  have h43 : f 43 ∨ f 107 := (hf ⟨42,by decide⟩ (by decide)).1 (by decide)
  have h51 : f 51 ∨ f 115 := (hf ⟨50,by decide⟩ (by decide)).1 (by decide)
  have n0a (a : f 39) (b : f 43) : False := by
    simp only [List.countP_cons,List.countP_nil,a,b,hBoth.2,if_true] at d0
    omega
  have n0b (a : f 39) (b : f 51) : False := by
    simp only [List.countP_cons,List.countP_nil,a,b,hBoth.2,if_true] at d0
    omega
  have n0c (a : f 43) (b : f 51) : False := by
    simp only [List.countP_cons,List.countP_nil,a,b,hBoth.2,if_true] at d0
    omega
  have n1a (a : f 103) (b : f 107) : False := by
    simp only [List.countP_cons,List.countP_nil,a,b,hBoth.1,if_true] at d1
    omega
  have n1b (a : f 103) (b : f 115) : False := by
    simp only [List.countP_cons,List.countP_nil,a,b,hBoth.1,if_true] at d1
    omega
  have n1c (a : f 107) (b : f 115) : False := by
    simp only [List.countP_cons,List.countP_nil,a,b,hBoth.1,if_true] at d1
    omega
  rcases h39 with a | a <;> rcases h43 with b | b <;> rcases h51 with c | c
  all_goals first | exact n0a a b | exact n0b a c | exact n0c b c | exact n1a a b | exact n1b a c | exact n1c b c
